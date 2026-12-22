"""Fingerprint the code in a .NET assembly without running or loading it.

Metadata tokens, method order and the module id change whenever a member is added.
Every token is therefore replaced by the name it stands for before hashing. Two
builds share a fingerprint for a method only if its instructions, locals, handlers,
flags, attributes and referenced members agree. Reads ECMA-335 metadata directly.
"""

import hashlib
import re
import struct

# Operand widths by opcode. Everything else has no operand.
ONE = {}
for _codes, _size in (((0x0E, 0x0F, 0x10, 0x11, 0x12, 0x13, 0x1F, *range(0x2B, 0x38), 0xDE), 1),
                      ((0x20, 0x22, *range(0x38, 0x45), 0xDD), 4), ((0x21, 0x23), 8)):
    ONE.update(dict.fromkeys(_codes, _size))
TOKENS = {0x27, 0x28, 0x29, *range(0x6F, 0x76), 0x79, *range(0x7B, 0x82), 0x8C, 0x8D, 0x8F,
          0xA3, 0xA4, 0xA5, 0xC2, 0xC6, 0xD0}
TWO = {**dict.fromkeys(range(0x09, 0x0F), 2), 0x12: 1, 0x19: 1}
TWO_TOKENS = {0x06, 0x07, 0x15, 0x16, 0x1C}
VALID = {*range(0x00, 0x15), *range(0x15, 0x23), 0x23, *range(0x25, 0x77), 0x79, 0x7A, *range(0x7B, 0x84),
         *range(0x84, 0xA6), *range(0xB3, 0xBB), 0xC2, 0xC3, 0xC6, *range(0xD0, 0xE1)}
VALID_TWO = {*range(0x00, 0x08), *range(0x09, 0x10), *range(0x11, 0x1B), 0x1C, 0x1D, 0x1E}

SIMPLE = {1: "void", 2: "bool", 3: "char", 4: "i1", 5: "u1", 6: "i2", 7: "u2", 8: "i4", 9: "u4",
          10: "i8", 11: "u8", 12: "r4", 13: "r8", 14: "string", 22: "typedref", 24: "nint",
          25: "nuint", 28: "object", 65: "...", 69: "pinned"}

# Column kinds: 2 and 4 are fixed widths, S G B are heaps, an integer list is a coded index.
CODED = {"TypeDefOrRef": (2, [2, 1, 27]), "HasConstant": (2, [4, 8, 23]),
         "HasCustomAttribute": (5, [6, 4, 1, 2, 8, 9, 10, 0, 14, 23, 20, 17, 26, 27, 32, 35, 38, 39, 40, 42, 44, 43]),
         "HasFieldMarshal": (1, [4, 8]), "HasDeclSecurity": (2, [2, 6, 32]),
         "MemberRefParent": (3, [2, 1, 26, 6, 27]), "HasSemantics": (1, [20, 23]),
         "MethodDefOrRef": (1, [6, 10]), "MemberForwarded": (1, [4, 6]),
         "Implementation": (2, [38, 35, 39]), "CustomAttributeType": (3, [-1, -1, 6, 10, -1]),
         "ResolutionScope": (2, [0, 26, 35, 1]), "TypeOrMethodDef": (1, [2, 6])}
SCHEMA = {0: "2 S G G G", 1: "ResolutionScope S S", 2: "4 S S TypeDefOrRef #4 #6", 3: "#4", 4: "2 S B",
          5: "#6", 6: "4 2 2 S B #8", 7: "#8", 8: "2 2 S", 9: "#2 TypeDefOrRef", 10: "MemberRefParent S B",
          11: "2 HasConstant B", 12: "HasCustomAttribute CustomAttributeType B", 13: "HasFieldMarshal B",
          14: "2 HasDeclSecurity B", 15: "2 4 #2", 16: "4 #4", 17: "B", 18: "#2 #20", 19: "#20",
          20: "2 S TypeDefOrRef", 21: "#2 #23", 22: "#23", 23: "2 S B", 24: "2 #6 HasSemantics",
          25: "#2 MethodDefOrRef MethodDefOrRef", 26: "S", 27: "B", 28: "2 MemberForwarded S #26",
          29: "4 #4", 30: "4 4", 31: "4", 32: "4 2 2 2 2 4 B S S", 33: "4", 34: "4 4 4",
          35: "2 2 2 2 4 B S S B", 36: "4 #35", 37: "4 4 4 #35", 38: "4 S B", 39: "4 4 S S Implementation",
          40: "4 4 S Implementation", 41: "#2 #2", 42: "2 2 TypeOrMethodDef S", 43: "MethodDefOrRef B",
          44: "#42 TypeDefOrRef"}
ORDINAL = re.compile(r"(?<=__)\d+(?=_|$)|(?<=\|)\d+(?=_)|(?<=DisplayClass)\d+(?=_)")


def compressed(data, at):
    first = data[at]
    if first < 0x80:
        return first, at + 1
    if first < 0xC0:
        return (first & 0x3F) << 8 | data[at + 1], at + 2
    if first < 0xE0:
        return int.from_bytes(data[at:at + 4], "big") & 0x1FFFFFFF, at + 4
    raise ValueError("Invalid compressed integer")


# The compiler picks a default nullability per type by majority. One new member can
# re-annotate every other one. Neither attribute affects the generated code.
ANNOTATIONS = ("System.Runtime.CompilerServices.NullableContextAttribute",
               "System.Runtime.CompilerServices.NullableAttribute")
REVISION = 2


class Assembly:
    def __init__(self, data):
        self.data = data
        if data[:2] != b"MZ":
            raise ValueError("Not a PE file")
        pe = struct.unpack_from("<I", data, 0x3C)[0]
        if data[pe:pe + 4] != b"PE\0\0":
            raise ValueError("Not a PE file")
        sections, optional = struct.unpack_from("<H12xH", data, pe + 6)
        magic = struct.unpack_from("<H", data, pe + 24)[0]
        directory = pe + 24 + {0x10B: 96, 0x20B: 112}[magic]
        table = pe + 24 + optional
        # Virtual size, address, raw size, raw offset.
        self.sections = [struct.unpack_from("<IIII", data, table + 40 * i + 8) for i in range(sections)]
        cli = struct.unpack_from("<I", data, directory + 14 * 8)[0]
        if not cli:
            raise ValueError("No managed code")
        header = self.offset(cli)
        root = self.offset(struct.unpack_from("<I", data, header + 8)[0])
        self.native = struct.unpack_from("<I", data, header + 64)[0]
        self.streams(root)
        self.tables()
        self.link()

    def offset(self, rva):
        for size, start, raw, at in self.sections:
            if start <= rva < start + max(size, raw):
                return rva - start + at
        raise ValueError("Address outside the file")

    def streams(self, root):
        if self.data[root:root + 4] != b"BSJB":
            raise ValueError("No metadata")
        at = root + 16 + struct.unpack_from("<I", self.data, root + 12)[0]
        count = struct.unpack_from("<H", self.data, at + 2)[0]
        at += 4
        self.heap = {}
        for _ in range(count):
            start, size = struct.unpack_from("<II", self.data, at)
            end = self.data.index(b"\0", at + 8)
            name = self.data[at + 8:end].decode()
            self.heap[name] = self.data[root + start:root + start + size]
            at = at + 8 + ((end - at - 8) // 4 + 1) * 4

    def tables(self):
        data = self.heap["#~"]
        wide, present = data[6], struct.unpack_from("<Q", data, 8)[0]
        ids = [i for i in range(64) if present >> i & 1]
        counts = dict(zip(ids, struct.unpack_from(f"<{len(ids)}I", data, 24)))
        at = 24 + 4 * len(ids)
        self.rows = {i: [] for i in SCHEMA}
        for table in ids:
            columns, coded = "", []
            for i, kind in enumerate(SCHEMA[table].split()):
                if kind in "24":
                    columns += "HI"[kind == "4"]
                elif kind in "SGB":
                    columns += "HI"[wide >> "SGB".index(kind) & 1]
                elif kind[0] == "#":
                    columns += "HI"[counts.get(int(kind[1:]), 0) > 0xFFFF]
                else:
                    bits, targets = CODED[kind]
                    columns += "HI"[max(counts.get(t, 0) for t in targets) >= 1 << 16 - bits]
                    coded.append((i, bits, targets))
            row = struct.Struct("<" + columns)
            rows = [list(r) for r in row.iter_unpack(data[at:at + row.size * counts[table]])]
            for r in rows:
                for i, bits, targets in coded:
                    r[i] = targets[r[i] & (1 << bits) - 1], r[i] >> bits
            self.rows[table] = rows
            at += row.size * counts[table]

    def text(self, at):
        heap = self.heap["#Strings"]
        return heap[at:heap.index(b"\0", at)].decode()

    def blob(self, at):
        size, at = compressed(self.heap["#Blob"], at)
        return self.heap["#Blob"][at:at + size]

    def link(self):
        types, self.outer = self.rows[2], {inner: outer for inner, outer in self.rows[41]}
        self.owner = {}
        for table, column in ((4, 4), (6, 5)):
            for i, row in enumerate(types):
                end = types[i + 1][column] if i + 1 < len(types) else len(self.rows[table]) + 1
                self.owner.update(((table, n), i + 1) for n in range(row[column], end))
        # Lambda and closure names embed the position of the enclosing member.
        # Number the positions actually used, so an unrelated new member keeps them.
        used = {}
        for table, column in ((2, 1), (4, 1), (6, 3)):
            for i, row in enumerate(self.rows[table], 1):
                top = self.top(i if table == 2 else self.owner[table, i])
                used.setdefault(top, set()).update(int(n) for n in ORDINAL.findall(self.text(row[column])))
        self.ordinals = {top: {n: str(i) for i, n in enumerate(sorted(ns))} for top, ns in used.items()}
        self.names = {}

    def top(self, index):
        depth = 0
        while index in self.outer:
            depth += 1
            if depth > len(self.outer):
                raise ValueError("Cycle in nested types")
            index = self.outer[index]
        return index

    def plain(self, index, text):
        ranks = self.ordinals[self.top(index)]
        return ORDINAL.sub(lambda m: ranks[int(m[0])], text) if "<" in text else text

    def token(self, table, index):
        key = table, index
        if key not in self.names:
            self.names[key] = self.resolve(table, index)
        return self.names[key]

    def resolve(self, table, index):
        if not index:
            return "nil"
        row = self.rows[table][index - 1]
        if table == 2:
            name = self.plain(index, self.text(row[1]))
            return self.token(2, self.outer[index]) + "+" + name if index in self.outer else \
                (self.text(row[2]) + "." + name).lstrip(".")
        if table == 1:
            scope, at = row[0]
            prefix = self.token(1, at) + "+" if scope == 1 else ""
            if scope == 35:
                prefix = "[" + self.text(self.rows[35][at - 1][6]) + "]"
            return prefix + (self.text(row[2]) + "." + self.text(row[1])).lstrip(".")
        if table == 4:
            owner = self.owner[4, index]
            return self.token(2, owner) + "::" + self.plain(owner, self.text(row[1])) + ":" + self.signature(row[2])
        if table == 6:
            owner = self.owner[6, index]
            return self.token(2, owner) + "::" + self.plain(owner, self.text(row[3])) + self.signature(row[4])
        if table == 10:
            return self.token(*row[0]) + "::" + self.text(row[1]) + self.signature(row[2])
        if table == 17 or table == 27:
            return self.signature(row[0], table == 27)
        if table == 43:
            return self.token(*row[0]) + self.signature(row[1])
        if table == 26:
            return self.text(row[0])
        raise ValueError(f"Unexpected metadata token {table:02x}")

    def signature(self, at, bare=False):
        data = self.blob(at)
        text, end = self.kind(data, 0) if bare else self.shape(data, 0)
        if end != len(data):
            raise ValueError("Trailing signature bytes")
        return text

    def shape(self, data, at):
        head = data[at]
        form = head & 0x0F
        at += 1
        if form == 6:
            return self.kind(data, at)
        generic = 0
        if head & 0x10 and form != 10:
            generic, at = compressed(data, at)
        count, at = compressed(data, at)
        parts = []
        # Locals and generic instantiations have no return type.
        for _ in range(count + (form not in (7, 10))):
            text, at = self.kind(data, at)
            parts.append(text)
        if form not in (7, 10):
            parts.append(parts.pop(0))
            return f"`{generic}" * bool(generic) + f"({','.join(parts[:-1])})->{parts[-1]}|{head:x}", at
        return ("<" if form == 10 else "[") + ",".join(parts) + (">" if form == 10 else "]"), at

    def kind(self, data, at):
        code = data[at]
        at += 1
        if code in (65, 69):
            text, at = self.kind(data, at)
            return SIMPLE[code] + " " + text, at
        if code in SIMPLE:
            return SIMPLE[code], at
        if code in (15, 16, 29):
            text, at = self.kind(data, at)
            return text + {15: "*", 16: "&", 29: "[]"}[code], at
        if code in (17, 18, 31, 32):
            value, at = compressed(data, at)
            name = self.token(CODED["TypeDefOrRef"][1][value & 3], value >> 2)
            if code in (31, 32):
                text, at = self.kind(data, at)
                return text + f" mod{code}({name})", at
            return ("struct " if code == 17 else "") + name, at
        if code in (19, 30):
            value, at = compressed(data, at)
            return "!" * (1 + (code == 30)) + str(value), at
        if code == 21:
            base, at = self.kind(data, at)
            count, at = compressed(data, at)
            parts = []
            for _ in range(count):
                text, at = self.kind(data, at)
                parts.append(text)
            return f"{base}<{','.join(parts)}>", at
        if code == 27:
            text, at = self.shape(data, at)
            return "fn" + text, at
        if code == 20:
            text, at = self.kind(data, at)
            values = []
            for _ in range(2):
                count, at = compressed(data, at)
                values.append(count)
                for _ in range(count):
                    value, at = compressed(data, at)
                    values.append(value)
                if len(values) == 1:
                    raise ValueError("Invalid array shape")
            return f"{text}{values}", at
        raise ValueError(f"Unexpected signature element {code:02x}")

    def body(self, rva, out):
        """Append the resolved body. Branch offsets stay relative to the code."""
        data, at = self.data, self.offset(rva)
        if data[at] & 3 == 2:
            size, at, sections = data[at] >> 2, at + 1, False
            out.append(b"tiny")
        else:
            flags, stack, size, local = struct.unpack_from("<HHII", data, at)
            sections = flags & 8
            at += (flags >> 12) * 4
            out.append(f"{flags & 0x10}/{stack}/{self.token(17, local & 0xFFFFFF) if local else ''}".encode())
        start, end, mark = at, at + size, at
        while at < end:
            op = data[at]
            at += 1
            if op == 0xFE:
                op = data[at]
                at += 1
                if op not in VALID_TWO:
                    raise ValueError(f"Unknown opcode fe{op:02x}")
                token, width = op in TWO_TOKENS, TWO.get(op, 0)
            else:
                if op not in VALID:
                    raise ValueError(f"Unknown opcode {op:02x}")
                if op == 0x45:
                    at += 4 + 4 * struct.unpack_from("<I", data, at)[0]
                    continue
                token, width = op in TOKENS or op == 0x72, ONE.get(op, 0)
            if token:
                value = struct.unpack_from("<I", data, at)[0]
                out.append(data[mark:at])
                if value >> 24 == 0x70:
                    size, text = compressed(self.heap["#US"], value & 0xFFFFFF)
                    out.append(self.heap["#US"][text:text + size])
                else:
                    out.append(self.token(value >> 24, value & 0xFFFFFF).encode())
                at += 4
                mark = at
            else:
                at += width
        if at != end:
            raise ValueError("Instruction crosses the end of a method")
        out.append(data[mark:end])
        at = start + (end - start)
        while sections:
            at = at + 3 & ~3
            kind, size = data[at], struct.unpack_from("<I", data, at)[0] >> 8
            if kind & 0x3F != 1:
                raise ValueError("Unknown method section")
            entry = struct.Struct("<IIIIII" if kind & 0x40 else "<HHBHBI")
            size = size if kind & 0x40 else size & 0xFF
            if size < 4 or (size - 4) % entry.size or at + size > len(data):
                raise ValueError("Malformed exception section")
            for i in range((size - 4) // entry.size):
                clause = list(entry.unpack_from(data, at + 4 + i * entry.size))
                if clause[0] == 0:
                    clause[5] = self.token(clause[5] >> 24, clause[5] & 0xFFFFFF)
                out.append(repr(clause).encode())
            at += size
            sections = kind & 0x80

    def members(self, revision=REVISION):
        """Yield (name, digest) for each type layout, method body and embedded resource."""
        notes, forwarded = {}, {}
        for parent, ctor, value in self.rows[12]:
            if parent[0] in (2, 4, 6):
                name = self.token(*ctor)
                if revision < 2 or not name.split("::")[0].endswith(ANNOTATIONS):
                    notes.setdefault(parent, []).append(name.encode() + b"=" + self.blob(value))
        for flags, member, name, module in self.rows[28]:
            forwarded[member] = f"{flags} {self.text(name)} {self.text(self.rows[26][module - 1][0])}"
        faces, generic, rules = {}, {}, {}
        for index, face in self.rows[9]:
            faces.setdefault(index, []).append(self.token(*face))
        for i, (number, flags, parent, _) in enumerate(self.rows[42], 1):
            generic.setdefault(parent, []).append((number, flags, i))
        for index, rule in self.rows[44]:
            rules.setdefault(index, []).append(self.token(*rule))
        size = {index: (pack, total) for pack, total, index in self.rows[15]}
        place = {index: at for at, index in self.rows[16]}
        fields = {}
        for (table, index), owner in self.owner.items():
            if table == 4:
                fields.setdefault(owner, []).append(index)
        data = {index: rva for rva, index in self.rows[29]}
        explicit = {}
        for index, body, declared in self.rows[25]:
            explicit.setdefault(index, []).append((self.token(*body), self.token(*declared)))

        def constraints(key):
            return [(n, flags, sorted(rules.get(i, []))) for n, flags, i in sorted(generic.get(key, []))]

        def digest(parts):
            sha = hashlib.sha256()
            for part in parts:
                sha.update(len(part).to_bytes(4, "little") + part)
            return sha.hexdigest()[:20]

        for i, row in enumerate(self.rows[2], 1):
            name = self.token(2, i)
            layout = [(self.token(4, f), self.rows[4][f - 1][0], place.get(f), f in data,
                       [n.hex() for n in sorted(notes.get((4, f), []))]) for f in fields.get(i, [])]
            parts = [repr((row[0], self.token(*row[3]), layout, size.get(i), sorted(faces.get(i, [])),
                           sorted(explicit.get(i, [])), constraints((2, i)))).encode()]
            yield "type " + name, digest(parts + sorted(notes.get((2, i), [])))
        for i, row in enumerate(self.rows[6], 1):
            parts = [repr((row[1], row[2], forwarded.get((6, i)), constraints((6, i)))).encode()]
            if row[0]:
                self.body(row[0], parts)
            yield self.token(6, i), digest(parts + sorted(notes.get((6, i), [])))
        for at, flags, name, where in self.rows[40]:
            if where[1]:
                raise ValueError("Resource in another file")
            header = self.offset(struct.unpack_from("<I", self.data, self.header_resources())[0]) + at
            length = struct.unpack_from("<I", self.data, header)[0]
            yield "resource " + self.text(name), digest([self.data[header + 4:header + 4 + length]])

    def header_resources(self):
        pe = struct.unpack_from("<I", self.data, 0x3C)[0]
        magic = struct.unpack_from("<H", self.data, pe + 24)[0]
        directory = pe + 24 + {0x10B: 96, 0x20B: 112}[magic]
        return self.offset(struct.unpack_from("<I", self.data, directory + 14 * 8)[0]) + 24


def fingerprint(data, revision=REVISION):
    """Map every member to the digests of its definitions. Reject precompiled code."""
    try:
        assembly = Assembly(data)
        if assembly.native:
            raise ValueError("Precompiled native code cannot be compared from metadata")
        found = {}
        for name, digest in assembly.members(revision):
            found.setdefault(name, []).append(digest)
    except (struct.error, IndexError, KeyError, RecursionError) as exc:
        raise ValueError("Malformed or unsupported assembly") from exc
    return {name: "+".join(sorted(digests)) for name, digests in found.items()}
