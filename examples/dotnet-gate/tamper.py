#!/usr/bin/env python3
"""Writes a tampered copy of a lean4export NDJSON file, for the gate demonstration.

Each operation stands for a certificate altered after Lean checked it. Only the standard
library is used, and the input is never changed.

  tamper.py IN OUT axiomize NAME
      NAME's theorem record becomes an axiom record with the same name and statement.
  tamper.py IN OUT swap-proof NAME OTHER
      NAME's proof is replaced by OTHER's, which must come earlier in the file.
  tamper.py IN OUT natlit OLD NEW
      Every natural-number literal OLD becomes NEW (decimal), wherever it occurs.
"""
import json
import sys


DECLARATIONS = {"axiom", "def", "thm", "opaque", "quot"}


def names_of(lines):
    """Maps name indices to dotted names, as Lean prints them without escapes."""
    parts = {0: None}
    for line in lines:
        if not line.startswith('{"in":'):
            continue
        record = json.loads(line)
        if "str" in record:
            parts[record["in"]] = (record["str"]["pre"], record["str"]["str"])
        else:
            parts[record["in"]] = (record["num"]["pre"], str(record["num"]["i"]))

    cache = {0: ""}

    def text(index):
        if index not in cache:
            pre, last = parts[index]
            head = text(pre)
            cache[index] = f"{head}.{last}" if head else last
        return cache[index]

    return {text(index): index for index in parts if index != 0}


def declaration(lines, names, dotted, kind=None):
    index = names[dotted]
    for at, line in enumerate(lines):
        key = line[2:line.find('"', 2)] if line.startswith('{"') else ""
        if key not in DECLARATIONS:
            continue
        body = json.loads(line)[key]
        if body.get("name") == index and (kind is None or key == kind):
            return at, key, body
    sys.exit(f"tamper.py: no {kind or 'declaration'} named {dotted}")


def write(path, lines):
    with open(path, "w", encoding="utf-8", newline="\n") as out:
        out.write("\n".join(lines) + "\n")


def main(argv):
    if len(argv) < 4:
        sys.exit(__doc__)
    source, target, operation, *args = argv[1:]
    with open(source, encoding="utf-8") as f:
        lines = f.read().splitlines()

    if operation == "axiomize" and len(args) == 1:
        names = names_of(lines)
        at, _, body = declaration(lines, names, args[0], "thm")
        lines[at] = json.dumps({"axiom": {"isUnsafe": False, "levelParams": body["levelParams"],
                                          "name": body["name"], "type": body["type"]}},
                               separators=(",", ":"))
    elif operation == "swap-proof" and len(args) == 2:
        names = names_of(lines)
        at, key, body = declaration(lines, names, args[0])
        other_at, _, other = declaration(lines, names, args[1])
        if other_at > at:
            sys.exit(f"tamper.py: {args[1]} comes after {args[0]}; its proof is not defined yet")
        body["value"] = other["value"]
        lines[at] = json.dumps({key: body}, separators=(",", ":"))
    elif operation == "natlit" and len(args) == 2:
        old, new = f'"natVal":"{args[0]}"', f'"natVal":"{args[1]}"'
        count = sum(line.count(old) for line in lines)
        if count == 0:
            sys.exit(f"tamper.py: no literal {args[0]}")
        lines = [line.replace(old, new) for line in lines]
    else:
        sys.exit(__doc__)

    write(target, lines)


if __name__ == "__main__":
    main(sys.argv)
