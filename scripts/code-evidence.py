#!/usr/bin/env python3
"""Answer optimization questions from the compiled code of builds already measured.

Each archived trial keeps its DLLs and a verified instruction count. This tool names
every method body, type and runtime option in those DLLs, so two trials can be compared
by what actually ran instead of by patch text. An edit measured on one background can
then price the same edit on another. No compiler, checker or Valgrind is started.
"""

import argparse
from collections import defaultdict
import concurrent.futures as futures
import contextlib
import fnmatch
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import runpy
import statistics
import sys
import zlib

FORMAT = 1
MIN_CHECKS = 20
HARNESS = "Meter.dll"
HERE = Path(__file__).resolve().parent
code = runpy.run_path(str(HERE / "assembly-code.py"))


def sha(data):
    return hashlib.sha256(data).hexdigest()


def quantile(values, share):
    """Smallest observed value covering at least this share."""
    ranked = sorted(values)
    return ranked[max(0, -int(-share * len(ranked) // 1) - 1)]


# Reading the archive

def options(raw):
    config = json.loads(raw)["runtimeOptions"].get("configProperties", {})
    return {f"option {k}": json.dumps(v) for k, v in config.items()}


def parse(item):
    digest, path, revision = item
    try:
        data = Path(path).read_bytes()
        if f"{Path(path).name}:{sha(data)}" != digest:
            raise ValueError("File changed while reading")
        return digest, code["fingerprint"](data, revision)
    except (ValueError, OSError, KeyError, IndexError) as exc:
        return digest, f"{type(exc).__name__}: {exc}"


def parts(folder, settings=None):
    """Digest the checker's assemblies. The meter driver is part of the environment."""
    files = {p.name: f"{p.name}:{sha(p.read_bytes())}" for p in sorted(folder.glob("*.dll")) if p.name != HARNESS}
    config = [p for p in (folder / "Meter.runtimeconfig.json", folder / "diesis.runtimeconfig.json") if p.exists()]
    if "Diesis.Core.dll" not in files or not config:
        raise ValueError(f"No published checker in {folder}")
    extra = options(config[0].read_text())
    extra.update({f"setting {k}": json.dumps(v) for k, v in (settings or {}).items()})
    return files, extra


def inspect(folder, row, meter):
    """Verify one trial's own evidence. A summary alone never supplies a count."""
    if not row.get("probe"):
        raise ValueError("no probe digest, recorded before the meter saved one")
    if not (folder / HARNESS).exists():
        raise ValueError("saved binaries were removed")
    if meter["runner_hash"](folder) != row["runner"] or meter["probe_hash"](folder) != row["probe"]:
        raise ValueError("runner or probe differs from its digest")
    if meter["count"](folder) != row["instructions"]:
        raise ValueError("raw count differs from summary")
    text = (folder / "stdout").read_text()
    counts = []
    for key in ("Checked", "Assumed", "Failed", "Budget"):
        line = next((x for x in text.splitlines() if x.startswith(key + " ")), None)
        if line is None:
            raise ValueError("incomplete report")
        counts.append(int(line.split()[1].replace(",", "")))
    if counts[2] or counts[3]:
        raise ValueError("failed or declined declarations")
    meter["check_report"](text, dict(counts=counts, fuel=row["fuel"]))
    files, extra = parts(folder, row["settings"])
    return dict(files=files, extra=extra, counts=counts, harness=f"{HARNESS}:{sha((folder / HARNESS).read_bytes())}",
                evidence=sha((folder / "stderr").read_bytes() + (folder / "count").read_bytes()),
                when=(folder / "count").stat().st_mtime)


def summaries(roots, skip):
    for root in roots:
        if not root.is_dir():
            raise ValueError(f"No archive at {root}")
        for folder, names, files in os.walk(root):
            names[:] = sorted(n for n in names if n not in {".git", "bin", "obj", "sdk"}
                              and not any(fnmatch.fnmatch(str(Path(folder) / n), s) for s in skip))
            if "summary.json" in files:
                yield Path(folder)


def empty():
    return dict(format=FORMAT, revision=code["REVISION"], variants=[], assemblies={}, readings=[], rejected=[])


def update(index, roots, skip=(), jobs=4, meter=None, copies=False):
    meter = meter or runpy.run_path(str(HERE / "measure-batch.py"))
    previous = len(index["readings"])
    known = {r["path"] for r in index["readings"]}
    seen = {r["evidence"]: r for r in index["readings"]}
    rejected, found = {}, []
    for root in summaries(roots, skip):
        try:
            report = json.loads((root / "summary.json").read_text())
            control, rows = report["control"], report["results"]
            base = control["input"], control["lean"], report["version"]
        except (ValueError, KeyError, TypeError):
            continue  # Not a measurement summary.
        for row in rows:
            if "instructions" not in row or "error" in row or "reused" in row and not copies:
                continue
            folder = root / row["id"]
            path = str(folder.resolve())
            if path in known:
                continue
            known.add(path)
            try:
                item = inspect(folder, row, meter)
            except (ValueError, OSError, KeyError) as exc:
                rejected[path] = str(exc)
                continue
            item.update(path=path, input=base[0], lean=base[1], version=base[2], source=row["source"],
                        runner=row["runner"], probe=row["probe"], fuel=row["fuel"], instructions=row["instructions"])
            if "reused" in row:
                item["copy_of"] = str(row["reused"])
            found.append(item)
    # A copied folder is the same observation, not a repeat. Keep the oldest, since
    # a copy's later date would let the backtest see measurements from its future.
    # An original always replaces a declared copy of itself.
    found.sort(key=lambda r: ("copy_of" in r, r["when"], r["path"]))
    unique = []
    for item in found:
        old = seen.get(item["evidence"])
        if old and "copy_of" in old and "copy_of" not in item:
            index["readings"].remove(old)
            old = None
        if not old:
            seen[item["evidence"]] = item
            unique.append(item)
        elif "copy_of" not in item:
            rejected[item["path"]] = "copy of an indexed run"
    found = unique
    where = {d: Path(r["path"]) / n for r in found for n, d in [*r["files"].items(), (HARNESS, r["harness"])]
             if d not in index["assemblies"]}
    ids = {tuple(v): i for i, v in enumerate(index["variants"])}
    bad = {}

    def number(key):
        if key not in ids:
            ids[key] = len(ids)
            index["variants"].append(list(key))
        return ids[key]

    pool = futures.ProcessPoolExecutor(jobs) if where and jobs > 1 else None
    with pool or contextlib.nullcontext():
        work = [(digest, path, index["revision"]) for digest, path in where.items()]
        for digest, members in (pool.map(parse, work, chunksize=4) if pool else map(parse, work)):
            if isinstance(members, str):
                bad[digest] = members
                continue
            name = where[digest].name
            index["assemblies"][digest] = f"{mask(number((name, k, v)) for k, v in members.items()):x}"
    for item in found:
        failed = [bad[d] for d in [*item["files"].values(), item["harness"]] if d in bad]
        if failed:
            rejected[item["path"]] = failed[0]
            continue
        bits = mask(number(("", k, v)) for k, v in item.pop("extra").items())
        for digest in item.pop("files").values():
            bits |= int(index["assemblies"][digest], 16)
        item["code"] = f"{bits:x}"
        # Every build of the driver gets a new module id. Its code decides comparability.
        item["harness"] = sha(index["assemblies"][item["harness"]].encode())[:20]
        index["readings"].append(item)
    index["readings"].sort(key=lambda r: (r["when"], r["path"]))
    merged = {r["path"]: r["reason"] for r in index["rejected"]} | rejected
    accepted = {r["path"] for r in index["readings"]}
    index["rejected"] = [dict(path=p, reason=r) for p, r in sorted(merged.items()) if p not in accepted]
    return len(index["readings"]), len(index["readings"]) - previous


def mask(ids):
    ids = list(ids)
    raw = bytearray(max(ids, default=0) // 8 + 1)
    for i in ids:
        raw[i >> 3] |= 1 << (i & 7)
    return int.from_bytes(raw, "little")


def load(path):
    index = json.loads(path.read_text())
    if index.get("format") != FORMAT:
        raise ValueError("Unsupported evidence index")
    # Digests from different rules never match. An index keeps the rule it started with.
    if index.setdefault("revision", 1) not in range(1, code["REVISION"] + 1):
        raise ValueError("This index needs a newer version of the tool")
    return index


# Comparing programs

class Cohort:
    """Readings from one input, profile, meter and Valgrind version."""

    def __init__(self, key, readings):
        self.key, self.programs, self.conflicts = key, defaultdict(list), []
        for r in readings:
            self.programs[int(r["code"], 16)].append(r)
        # Fuel is deterministic. Equal code with different fuel means something
        # outside the fingerprint changed, so no reading of it can be trusted.
        for state in [s for s, rs in self.programs.items()
                      if len({(r["fuel"], tuple(r["counts"])) for r in rs}) > 1]:
            self.conflicts.append([r["path"] for r in self.programs.pop(state)])
        self.value = {s: statistics.median(r["instructions"] for r in rs) for s, rs in self.programs.items()}
        self.first = {s: min(r["when"] for r in rs) for s, rs in self.programs.items()}

    def name(self):
        checked = {r["counts"][0] for rs in self.programs.values() for r in rs}
        return f"{'/'.join(f'{n:,}' for n in sorted(checked))} declarations · input {self.key[0][:8]} · Lean {self.key[1]}"

    def noise(self):
        """First two readings of each repeated program, as absolute percent."""
        pairs = [rs[:2] for rs in self.programs.values() if len(rs) > 1]
        return [100 * abs(b["instructions"] / a["instructions"] - 1) for a, b in pairs]

    def size(self):
        return max((r["counts"][0] for rs in self.programs.values() for r in rs), default=0)

    def swing(self, change):
        """Count repeated programs whose own runs were at least this far apart.

        Uses every reading. A few identical programs jump far more than their first two
        runs suggest, so a percentile of early pairs would call such a jump a result.
        """
        spreads = self.spreads()
        return [sum(s >= abs(change) for s in spreads), len(spreads)]

    def spreads(self):
        return [percent(max(counts), min(counts)) for rs in self.programs.values()
                if len(counts := [r["instructions"] for r in rs]) > 1]

    def contexts(self, rem, add, near):
        """Every measured pair that differs by exactly this edit, nearest background first."""
        found = []
        for before, count in self.value.items():
            if before & rem == rem and not before & add:
                after = before ^ rem ^ add
                if after in self.value:
                    found.append(((before ^ near).bit_count(), 100 * (self.value[after] / count - 1), before, after))
        return sorted(found, key=lambda c: (c[0], self.first[c[2]]))

    def backtest(self):
        """Predict each program from readings that existed before it was first measured."""
        order = sorted(self.programs, key=lambda s: (self.first[s], self.programs[s][0]["path"]))
        # XOR of two fixed-width CRCs depends only on the changed bits. Use it
        # to find possible pairs cheaply, then check every bit and its direction.
        # Storing both full edit masks per pair takes gigabytes on large archives.
        size = (max(order, default=0).bit_length() + 7) // 8
        tags = [zlib.crc32(s.to_bytes(size, 'little')) for s in order]
        pairs, results = defaultdict(list), []
        for j, target in enumerate(order):
            best = None
            # A copy keeps its count but not the date it was measured.
            dated = "copy_of" not in self.programs[target][0]
            for i, parent in enumerate(order[:j] if dated else ()):
                if self.first[parent] == self.first[target]:
                    continue
                for left, right in pairs.get(tags[i] ^ tags[j], ()):
                    if self.first[right] >= self.first[target]:
                        continue
                    diff = target ^ parent
                    if left ^ right != diff:
                        continue
                    if left & diff == parent & diff:
                        before, after = left, right
                    elif right & diff == parent & diff:
                        before, after = right, left
                    else:
                        continue
                    key = diff.bit_count(), (before ^ parent).bit_count()
                    if best is None or key < best[0]:
                        best = key, parent, before, after
            if best:
                old = [statistics.median(r["instructions"] for r in self.programs[s] if r["when"] < self.first[target])
                       for s in best[1:]]
                actual = self.programs[target][0]["instructions"]
                results.append(dict(path=self.programs[target][0]["path"], predicted=100 * (old[2] / old[1] - 1),
                                    actual=100 * (actual / old[0] - 1),
                                    error=100 * (old[0] * old[2] / old[1] / actual - 1)))
            for i, parent in enumerate(order[:j]):
                pairs[tags[i] ^ tags[j]].append((parent, target))
        return results


def cohorts(index, exclude=()):
    groups = defaultdict(list)
    for r in index["readings"]:
        if not any(text in r["path"] or text in r.get("copy_of", "") for text in exclude):
            groups[r["input"], r["lean"], r["version"], r["probe"], r["harness"]].append(r)
    found = [Cohort(k, rs) for k, rs in groups.items()]
    return sorted(found, key=lambda c: -len(c.programs))


def predictions(index, cohort, exclude):
    # A hidden measurement might also have supplied a previous forecast's
    # control or either side of its edit. Recompute using only eligible rows.
    if exclude:
        return cohort.backtest()
    return index.get("checks", {}).get("|".join(cohort.key), ())


def band(index, cohort, exclude=()):
    """90th percentile absolute relative error in total instructions, as a percent."""
    errors = [abs(e["error"]) for e in predictions(index, cohort, exclude)]
    return (quantile(errors, 0.9) if len(errors) >= MIN_CHECKS else None), len(errors)


def calibrate(index):
    index["checks"] = {"|".join(c.key): c.backtest() for c in cohorts(index)}


def members(index, bits):
    return [tuple(index["variants"][i]) for i in range(bits.bit_length()) if bits >> i & 1]


def collisions(index, state, rem, add):
    """An edit fits only if it replaces the versions present and adds nothing twice."""
    if state & rem != rem or state & add:
        return ["the background lacks the code this edit replaces" if state & rem != rem
                else "the background already contains part of this edit"]
    added = {(a, m) for a, m, _ in members(index, add)}
    return [m for a, m, _ in members(index, state ^ rem) if (a, m) in added]


def resolve(index, path):
    """Find a folder in the index, or read its DLLs now. Unindexed counts are never used."""
    path = path.resolve()
    saved = next((r for r in index["readings"] if r["path"] == str(path)), None)
    if saved and not path.exists():
        return int(saved["code"], 16)
    settings = {}
    summary = path.parent / "summary.json"
    if summary.exists():
        rows = [r for r in json.loads(summary.read_text()).get("results", []) if r.get("id") == path.name]
        settings = rows[0].get("settings", {}) if rows else {}
    if saved:
        # A path identifies an archived observation only until a new build reuses it.
        meter = runpy.run_path(str(HERE / "measure-batch.py"))
        state = int(saved["code"], 16)
        expected = {k: v for a, k, v in members(index, state) if not a and k.startswith("setting ")}
        actual = {f"setting {k}": json.dumps(v) for k, v in settings.items()}
        if (meter["runner_hash"](path) != saved["runner"] or meter["probe_hash"](path) != saved["probe"]
                or expected != actual):
            raise ValueError(f"{path} changed since indexing. Use a fresh slot or build a new index.")
        return state
    files, extra = parts(path, settings)
    ids = {tuple(v): i for i, v in enumerate(index["variants"])}
    keys = [("", k, v) for k, v in extra.items()]
    for name, digest in files.items():
        if digest in index["assemblies"]:
            keys += members(index, int(index["assemblies"][digest], 16))
        else:
            _, found = parse((digest, path / name, index["revision"]))
            if isinstance(found, str):
                raise ValueError(f"{path / name}: {found}")
            keys += [(name, k, v) for k, v in found.items()]
    for key in keys:
        if key not in ids:
            ids[key] = len(ids)
            index["variants"].append(list(key))  # In memory only.
    return mask(ids[k] for k in keys)


def changed(index, rem, add):
    old = {(a, m) for a, m, _ in members(index, rem)}
    new = {(a, m) for a, m, _ in members(index, add)}
    return [("~" if k in old and k in new else "-" if k in old else "+", k[1]) for k in sorted(old | new)]


def verdict(change, limit):
    if limit is None:
        return "too few past predictions to judge"
    return "likely saving" if change < -limit else "likely regression" if change > limit else "too small to call"


def folder_of(cohort, state):
    return cohort.programs[state][0]["path"]


def report(cohort, state):
    counts = [r["instructions"] for r in cohort.programs[state]]
    return dict(readings=len(counts), median=statistics.median(counts), low=min(counts), high=max(counts),
                fuel=cohort.programs[state][0]["fuel"], paths=[r["path"] for r in cohort.programs[state]])


def forecast(index, cohort, start, edits, exclude=()):
    """Apply edits in order and price each from its nearest measured background."""
    state, factor, steps = start, 1.0, []
    for rem, add in edits:
        found = cohort.contexts(rem, add, state)
        clash = collisions(index, state, rem, add)
        steps.append(dict(clash=clash, contexts=[dict(change=c, distance=d, before=folder_of(cohort, a),
                                                      after=folder_of(cohort, b)) for d, c, a, b in found]))
        if clash or not found:
            return dict(steps=steps, change=None)
        factor *= 1 + found[0][1] / 100
        state ^= rem ^ add
    limit, checks = band(index, cohort, exclude) if len(edits) == 1 else (None, 0)
    return dict(steps=steps, change=100 * (factor - 1), limit=limit, checks=checks, state=state,
                predicted=round(cohort.value[start] * factor) if start in cohort.value else None)


def show(index, slot, reference, adds, exclude):
    state = resolve(index, slot)
    ref = resolve(index, reference) if reference else None
    edits = []
    for new, old in adds:
        a, b = resolve(index, Path(old)), resolve(index, Path(new))
        edits.append((a & ~b, b & ~a))
        if a == b:
            raise ValueError(f"{new} and {old} contain the same code")
    answers = []
    for cohort in cohorts(index, exclude):
        if not cohort.programs:
            continue
        item = dict(cohort=cohort.name())
        if edits:
            item["forecast"] = result = forecast(index, cohort, state, edits, exclude)
            final = result.pop("state", None)
            if final in cohort.programs:
                item["measured"] = report(cohort, final)
            if state not in cohort.value and not any(s["contexts"] for s in result["steps"]):
                continue
        elif state in cohort.programs:
            item["measured"] = report(cohort, state)
        else:
            nearest = sorted(cohort.programs, key=lambda s: ((s ^ state).bit_count(), cohort.first[s]))
            guesses = []
            for parent in nearest:
                rem, add = parent & ~state, state & ~parent
                found = cohort.contexts(rem, add, parent)
                if found:
                    guesses.append((parent, forecast(index, cohort, parent, [(rem, add)], exclude)))
                    break
            item["nearest"] = dict(path=folder_of(cohort, nearest[0]),
                                   members=changed(index, nearest[0] & ~state, state & ~nearest[0]))
            if guesses:
                guesses[0][1].pop("state")
                item["forecast"] = guesses[0][1] | dict(background=folder_of(cohort, guesses[0][0]))
        if ref is not None and ref not in cohort.value:
            item["unmeasured_reference"] = True
        elif ref is not None and ref != state:
            item["reference"] = report(cohort, ref)
            value = item.get("measured", {}).get("median") or item.get("forecast", {}).get("predicted")
            if value:
                noise = cohort.noise()
                item["change"] = 100 * (value / cohort.value[ref] - 1)
                item["repeat_p95"] = quantile(noise, 0.95) if len(noise) >= MIN_CHECKS else None
                item["swings"] = cohort.swing(item["change"])
        answers.append(item)
    # Other inputs with no evidence would only bury the answer. Keep one if nothing else.
    answers = [a for a in answers if "measured" in a or "forecast" in a] or answers[:1]
    return dict(slot=str(slot), members=changed(index, ref & ~state, state & ~ref) if ref is not None else None,
                answers=answers)


def suggest(index, slot, limit, exclude):
    """List edits measured elsewhere whose result on this background is unmeasured."""
    state, answers = resolve(index, slot), []
    groups = cohorts(index, exclude)
    for cohort in groups:
        width, checks = band(index, cohort, exclude)
        if state not in cohort.value or width is None:
            continue
        found = defaultdict(list)
        for before, old in cohort.value.items():
            if before == state:
                continue
            distance = (before ^ state).bit_count()
            for after, new in cohort.value.items():
                diff = before ^ after
                rem, add = diff & before, diff & after
                if diff and state & rem == rem and not state & add and state ^ diff not in cohort.value:
                    found[rem, add].append((distance, 100 * (new / old - 1), before, after))
        rows = []
        for (rem, add), pairs in found.items():
            pairs.sort(key=lambda c: (c[0], cohort.first[c[2]]))
            change = pairs[0][1]
            if change < -width and not collisions(index, state, rem, add):
                rows.append(dict(change=change, worst=max(c[1] for c in pairs), contexts=len(pairs), distance=pairs[0][0],
                                 predicted=round(cohort.value[state] * (1 + change / 100)), edit=rem | add,
                                 before=folder_of(cohort, pairs[0][2]), after=folder_of(cohort, pairs[0][3]),
                                 members=changed(index, rem, add)))
        for row in rows:
            # A saving that turned into a cost on another input is not a lead.
            rem, add = row["edit"] & state, row["edit"] & ~state
            row["elsewhere"] = [dict(cohort=c.name(), changes=[x[1] for x in seen]) for c in groups
                                if c.key[0] != cohort.key[0] and (seen := c.contexts(rem, add, state))]
            row["reverses"] = any(x > 0 for e in row["elsewhere"] for x in e["changes"])
        rows.sort(key=lambda r: (r["reverses"], r["change"], r["before"]))
        for i, row in enumerate(rows, 1):
            row["rank"] = i
            # A shared member means the two edits cannot both be new information.
            row["overlaps"] = next((r["rank"] for r in rows[:i - 1] if r["edit"] & row["edit"]), None)
        for row in rows:
            del row["edit"]
        answers.append(dict(cohort=cohort.name(), current=report(cohort, state), limit=width, checks=checks,
                            total=len(rows), reversing=sum(r["reverses"] for r in rows), rows=rows[:limit]))
    return answers


# Comparing inputs

def saved_runner(groups, state):
    """A folder that still holds this program's runner, so a replay needs no build."""
    paths = [r["path"] for c in groups for r in c.programs.get(state, ())]
    return next((p for p in paths if (Path(p) / HARNESS).exists()), None)


def percent(new, old):
    return 100 * (new / old - 1)


def pick_inputs(groups, chosen=None):
    """Choose the short and long input. Only the same meter and profile compare."""
    options = []
    for a, b in itertools.permutations(groups, 2):
        if a.key[1:] != b.key[1:] or a.key[0] == b.key[0] or a.size() >= b.size():
            continue
        if chosen and not (a.key[0].startswith(chosen[0]) and b.key[0].startswith(chosen[1])):
            continue
        options.append((len(a.value.keys() & b.value.keys()), a, b))
    if not options:
        raise ValueError("No short and long input measured with the same profile and meter")
    return max(options, key=lambda o: o[0])[1:]


def record(short, long):
    """Pair each program measured on both inputs with the closest earlier one.

    The rule fixes every pair without looking at a count, and uses each program once
    as the newer side. Pairs are then turned so the short input always shows a saving.
    """
    both = short.value.keys() & long.value.keys()
    first = {s: max(short.first[s], long.first[s]) for s in both}
    order, rows = sorted(both, key=lambda s: (first[s], folder_of(long, s))), []
    for j, new in enumerate(order[1:], 1):
        old = min(order[:j], key=lambda s: ((s ^ new).bit_count(), first[s]))
        if short.value[new] > short.value[old]:
            new, old = old, new
        a, b = percent(short.value[new], short.value[old]), percent(long.value[new], long.value[old])
        if a:
            rows.append(dict(short=a, long=b, before=folder_of(long, old), after=folder_of(long, new)))
    return rows


def similar(rows, change):
    """How the past short savings closest in size to this one turned out."""
    if len(rows) < MIN_CHECKS:
        return dict(pairs=len(rows), held=None, long=None)
    near = sorted(rows, key=lambda r: abs(math.log(r["short"] / change)))[:MIN_CHECKS]
    return dict(pairs=len(near), held=sum(r["long"] < 0 for r in near),
                smallest=max(r["short"] for r in near), largest=min(r["short"] for r in near),
                retained=[quantile([r["long"] / r["short"] for r in near], q) for q in (0.25, 0.5, 0.75)])


def transfer(index, slots, reference, exclude=(), limit=10, chosen=None):
    """Compare short and long results of exact programs, and list what lacks a long run."""
    if slots and not reference:
        raise ValueError("Comparing slots needs --ref")
    groups = cohorts(index, exclude)
    short, long = pick_inputs(groups, chosen)
    rows = record(short, long)
    held = [r for r in rows if r["long"] < 0]
    result = dict(short=short.name(), long=long.name(), pairs=len(rows), held=len(held),
                  reversals=sorted((r | dict(short_swings=short.swing(r["short"]), long_swings=long.swing(r["long"]))
                                    for r in rows if r["long"] > 0), key=lambda r: r["short"])[:3],
                  history=[similar(rows, -size) | dict(size=size) for size in (0.1, 0.3, 1, 3)])
    if not reference:
        return result
    ref = resolve(index, reference)
    result["reference"] = dict(path=str(reference), short=short.value.get(ref), long=long.value.get(ref))
    if slots:
        wanted = {resolve(index, s): str(s) for s in slots}
    else:
        wanted = {s: folder_of(c, s) for c in (long, short) for s in c.value
                  if ref in c.value and c.value[s] < c.value[ref]}
    answers = []
    for state, path in wanted.items():
        if state == ref:
            continue
        item = dict(path=path)
        for name, cohort in (("short", short), ("long", long)):
            if state in cohort.value and ref in cohort.value:
                change = percent(cohort.value[state], cohort.value[ref])
                item[name] = dict(change=change, difference=cohort.value[state] - cohort.value[ref],
                                  swings=cohort.swing(change), readings=len(cohort.programs[state]),
                                  fuel=cohort.programs[state][0]["fuel"] - cohort.programs[ref][0]["fuel"],
                                  path=folder_of(cohort, state))
        a, b = item.get("short"), item.get("long")
        if a and b:
            item["status"] = ("held" if b["change"] < 0 else "reversed") if a["change"] < 0 else (
                "late saving" if b["change"] < 0 else "cost on both")
            item["retained"] = b["change"] / a["change"] if a["change"] < 0 else None
        else:
            absent = [n for n, c in (("short", short), ("long", long)) if state not in c.value]
            item["status"] = f"no {' or '.join(absent)} result" if absent else "reference missing"
            item["runner"] = saved_runner(groups, state)
            if a and a["change"] < 0:
                item["similar"] = similar(rows, a["change"])
            # A part of something already replayed answers a different question.
            edit = state ^ ref
            item["inside"] = [folder_of(long, s) for s in long.value
                              if s != state and (s ^ ref) & edit == edit and s & edit == state & edit] if edit else []
        answers.append(item)
    ready = [a for a in answers if "long" in a]
    waiting = [a for a in answers if "long" not in a]
    ready.sort(key=lambda a: (a["long"]["change"], a["path"]))
    waiting.sort(key=lambda a: (bool(a.get("inside")), a.get("short", {}).get("change", 0), a["path"]))
    keep = None if slots else limit
    return result | dict(measured=ready[:keep], waiting=waiting[:keep], totals=[len(ready), len(waiting)])


# Comparing a combination with its parts

def versions(index, bits):
    return {(a, m): v for a, m, v in members(index, bits)}


def touched(old, new):
    return {k for k in old.keys() | new.keys() if old.get(k) != new.get(k)}


def composition(index, ref, combo, parts):
    """Say which of the combination's code comes from which part, method by method."""
    base, final = versions(index, ref), versions(index, combo)
    owners, news, rows = defaultdict(list), [], []
    for i, (new, old) in enumerate(parts):
        before, after = versions(index, old), versions(index, new)
        news.append(after)
        mine = touched(before, after)
        for k in mine:
            owners[k].append(i)
        rows.append(dict(members=len(mine), background=len(touched(base, before)),
                         stale=sorted(k[1] for k in mine if base.get(k) != before.get(k))))
    target = touched(base, final)
    fits = {k for k, who in owners.items() if any(final.get(k) == news[i].get(k) for i in who)}
    return dict(changed=len(target), exact=len(fits & target), parts=rows,
                shared=[dict(member=k[1], parts=who, version="one part's version" if k in fits
                             else "merged" if k in target else "reference's version")
                        for k, who in sorted(owners.items()) if len(who) > 1],
                altered=sorted(k[1] for k, who in owners.items() if len(who) == 1 and k in target - fits),
                # The combination kept the reference's code here, so these are not changed members.
                dropped=sorted(k[1] for k in owners.keys() - target - fits),
                unexplained=sorted(k[1] for k in target - owners.keys()))


def find_parts(groups, ref, combo):
    """Pick disjoint measured builds of REF whose edits are contained in the combination."""
    whole, found = ref ^ combo, {}
    for c in groups:
        for s in c.value:
            edit = s ^ ref
            if edit and edit != whole and edit & whole == edit and s & edit == combo & edit:
                found[edit] = found.get(edit, 0) + 1
    # Cover as much code as possible, then prefer builds measured on more inputs,
    # then smaller pieces. No instruction count takes part in the choice.
    ranked = sorted(found, key=lambda e: (-found[e], e.bit_count(), e))
    best = (0, 0, 0), []
    # Try including each candidate first. Even taking the union of every remaining
    # edit cannot rescue a branch that falls short of the best coverage so far.
    pending = [(ranked, 0, 0, [])]
    while pending:
        remaining, used, support, picked = pending.pop()
        score = used.bit_count(), support, len(picked)
        if score > best[0]:
            best = score, picked
        possible = used
        for edit in remaining:
            possible |= edit
        if not remaining or possible.bit_count() < best[0][0]:
            continue
        edit, *rest = remaining
        if any(edit & e for e in rest):
            pending.append((rest, used, support, picked))
        pending.append(([e for e in rest if not edit & e], used | edit,
                        support + found[edit], picked + [edit]))
    return [(ref ^ e, ref) for e in best[1]]


def stack(index, ref, edits):
    """Apply edits to REF if each finds the code it replaces and no method collides."""
    state = ref
    for rem, add in edits:
        if collisions(index, state, rem, add):
            return None
        state ^= rem ^ add
    return state


def part_name(i):
    return chr(ord("A") + i) if i < 26 else f"P{i + 1}"


def interact(index, slot, reference, parts, exclude=()):
    """Compare a combination with the sum of its parts on every input."""
    groups = cohorts(index, exclude)
    combo, ref = resolve(index, slot), resolve(index, reference)
    if combo == ref:
        raise ValueError("The combination and the reference contain the same code")
    given = bool(parts)
    pairs, names = [], []
    for part in parts:
        if len(part) > 2:
            raise ValueError("--part takes a slot and optionally the slot it was measured against")
        new, old = resolve(index, Path(part[0])), resolve(index, Path(part[1])) if len(part) == 2 else ref
        if new == old:
            raise ValueError(f"{part[0]} contains the same code as its reference")
        if (new, old) in pairs:
            raise ValueError(f"duplicate part {part[0]} would count the same change twice")
        pairs.append((new, old))
        names.append(part[0])
    if not given:
        pairs = find_parts(groups, ref, combo)
        names = [next(folder_of(c, new) for c in groups if new in c.value) for new, _ in pairs]
    if not pairs:
        raise ValueError("Found no measured part of this combination. Name them with --part")
    code_ = composition(index, ref, combo, pairs)
    edits = [(old & ~new, new & ~old) for new, old in pairs]
    n, corners = len(pairs), {}
    for size in sorted({1, 2, n - 1} - {0, n}):
        for chosen in itertools.combinations(range(n), size):
            corners[chosen] = stack(index, ref, [edits[i] for i in chosen])
    corners[tuple(range(n))] = combo
    letters = [part_name(i) for i in range(n)]
    label = lambda chosen: "+".join(letters[i] for i in chosen)
    answers = []
    for c in groups:
        value = c.value
        rows = [dict(name=letters[i], path=names[i], on_reference=old == ref,
                     difference=value[new] - value[old] if new in value and old in value else None,
                     change=percent(value[new], value[old]) if new in value and old in value else None,
                     swings=c.swing(percent(value[new], value[old])) if new in value and old in value else None,
                     readings=[len(c.programs.get(s, ())) for s in (new, old)])
                for i, (new, old) in enumerate(pairs)]
        actual = value[combo] - value[ref] if combo in value and ref in value else None
        if ref not in value and combo not in value and all(r["difference"] is None for r in rows):
            continue
        item = dict(cohort=c.name(), reference=value.get(ref), parts=rows, combination=actual,
                    readings=[len(c.programs.get(s, ())) for s in (combo, ref)])
        complete = all(r["difference"] is not None for r in rows)
        item["sum"] = sum(r["difference"] for r in rows) if complete else None
        if complete and actual is not None:
            extra = actual - item["sum"]
            # Code that belongs to no part makes this a remainder, not an interaction.
            item["additive_test"] = not any(code_[k] for k in ("unexplained", "altered", "dropped", "shared"))
            item.update(extra=extra, extra_percent=100 * extra / value[ref], swings=c.swing(100 * extra / value[ref]))
            # When repeats vary this much, another run of a saved build says more than a new build.
            used = {"combination": combo, "reference": ref} | {letters[i]: new for i, (new, _) in enumerate(pairs)}
            used |= {f"{letters[i]} control": old for i, (_, old) in enumerate(pairs) if old != ref}
            item["repeat"] = [dict(name=name, runner=runner) for name, s in used.items()
                              if len(c.programs[s]) == 1 and (runner := saved_runner(groups, s))] \
                if item["swings"][0] or not item["swings"][1] else []
        # Partial combinations on the same reference show where a difference first appears.
        single = {i: value[corners[i,]] - value[ref] for i in range(n)
                  if ref in value and corners.get((i,)) in value} if n > 1 else {}
        item["partial"] = []
        for chosen, state in corners.items():
            if 1 < len(chosen) < n and state in value and all(i in single for i in chosen):
                both = value[state] - value[ref]
                extra = both - sum(single[i] for i in chosen)
                item["partial"].append(dict(name=label(chosen), difference=both, extra=extra, path=folder_of(c, state),
                                            swings=c.swing(100 * extra / value[ref])))
        item["missing"] = []
        if ref not in value:
            item["missing"].append(dict(name="reference", runner=saved_runner(groups, ref), buildable=True))
        # Pairs that touch the same method are the likeliest to interact.
        close = {frozenset(p) for s in code_["shared"] for p in itertools.combinations(s["parts"], 2)}
        for chosen, state in sorted(corners.items(), key=lambda x: (len(x[0]) > 1, frozenset(x[0]) not in close)):
            if state is None or state not in value:
                item["missing"].append(dict(name=label(chosen), runner=saved_runner(groups, state) if state else None,
                                            buildable=state is not None))
        answers.append(item)
    leads = []
    if code_["unexplained"]:
        wanted = {k for k in touched(versions(index, ref), versions(index, combo)) if k[1] in code_["unexplained"]}
        used = {s for p in pairs for s in p} | {combo, ref}
        near = sorted({s for c in groups for s in c.value} - used, key=lambda s: ((s ^ ref).bit_count(), s))[:40]
        for s in near:
            hits = len(wanted & touched(versions(index, ref), versions(index, s)))
            if hits:
                leads.append(dict(hits=hits, path=next(folder_of(c, s) for c in groups if s in c.value)))
        leads.sort(key=lambda x: -x["hits"])
    return dict(slot=str(slot), reference=str(reference), given=given, parts=names, code=code_, answers=answers, leads=leads[:4],
                mixed=[letters[i] for i, (_, old) in enumerate(pairs) if old != ref])


def audit(index, exclude=()):
    """Summarize repeat noise, duplicated work and prediction accuracy."""
    answers = []
    for cohort in cohorts(index, exclude):
        noise = cohort.noise()
        checks = predictions(index, cohort, exclude)
        rebuilt = 0
        for rs in cohort.programs.values():
            old = {rs[0]["source"]}
            for r in rs[1:]:
                rebuilt += r["source"] not in old
                old.add(r["source"])
        errors = [abs(e["error"]) for e in checks]
        # Compare both predictions using the measured total as denominator.
        unchanged = [100 * abs(1 / (1 + e["actual"] / 100) - 1) for e in checks]
        # Coverage uses only the errors available before each prediction.
        inside = [errors[i] <= quantile(errors[:i], 0.9) for i in range(MIN_CHECKS, len(errors))]
        calls = [(e["predicted"], e["actual"], quantile(errors[:i], 0.9)) for i, e in enumerate(checks) if i >= MIN_CHECKS]
        wins = [a for p, a, w in calls if p < -w]
        losses = [a for p, a, w in calls if p > w]
        answers.append(dict(
            cohort=cohort.name(), readings=sum(map(len, cohort.programs.values())), programs=len(cohort.programs),
            runners=len({r["runner"] for rs in cohort.programs.values() for r in rs}),
            repeated_from_new_source=rebuilt, conflicts=cohort.conflicts,
            swing_quantiles=[quantile(cohort.spreads(), q) for q in (0.5, 0.9, 1)] if noise else None,
            repeats=len(noise), repeat_quantiles=[quantile(noise, q) for q in (0.5, 0.9, 1)] if noise else None,
            predictions=len(checks), error_quantiles=[quantile(errors, q) for q in (0.5, 0.9, 1)] if errors else None,
            unchanged_quantiles=[quantile(unchanged, q) for q in (0.5, 0.9, 1)] if errors else None,
            inside=[sum(inside), len(inside)], wins=[sum(a < 0 for a in wins), len(wins)],
            losses=[sum(a > 0 for a in losses), len(losses)], undecided=len(calls) - len(wins) - len(losses),
            misses=sorted(checks, key=lambda e: -abs(e["error"]))[:5]))
    return answers


# Display

def print_members(rows, limit=12):
    for sign, name in rows[:limit]:
        print(f"    {sign} {name.split('(')[0]}")
    if len(rows) > limit:
        print(f"    … {len(rows) - limit} more, use --json")


def print_measured(m, title="Already measured"):
    spread = 100 * (m["high"] / m["low"] - 1)
    print(f"  {title}: {m['median']:,.0f} from {m['readings']} independent run{'s' * (m['readings'] != 1)}"
          f" (spread {spread:.4f}%) · fuel {m['fuel']:,}")
    for path in m["paths"][:3]:
        print(f"    {path}")


def print_forecast(f):
    for i, step in enumerate(f["steps"], 1):
        if step["clash"]:
            print(f"  Edit {i} does not fit: {'; '.join(step['clash'][:3])}")
        elif not step["contexts"]:
            print(f"  Edit {i} was never measured in isolation on this input.")
        else:
            changes = [c["change"] for c in step["contexts"]]
            print(f"  Edit {i} measured on {len(changes)} background{'s' * (len(changes) != 1)}: "
                  f"nearest {changes[0]:+.4f}%, range {min(changes):+.4f}% to {max(changes):+.4f}%")
            print(f"    {step['contexts'][0]['before']} → {step['contexts'][0]['after']}")
    if f["change"] is not None:
        text = f"{f['predicted']:,} instructions, " if f["predicted"] else ""
        width = f"90th percentile error {f['limit']:.3f}% of total instructions over {f['checks']} past predictions" if f["limit"] is not None \
            else f"only {f['checks']} past predictions, no error band"
        suffix = "stacked edits have no calibrated band" if len(f["steps"]) > 1 else (
            f"{width} · {verdict(f['change'], f['limit'])}")
        print(f"  Forecast {text}{f['change']:+.4f}% · {suffix}")


def print_show(result):
    if result["members"]:
        print("Changed code against the reference")
        print_members(result["members"])
    elif result["members"] == []:
        print("Same recorded IL and options as the reference.")
    if not result["answers"]:
        print("No usable measurements. Run check to inspect conflicts and rejected runs.")
    for a in result["answers"]:
        print(a["cohort"])
        if "forecast" in a:
            if "background" in a["forecast"]:
                print(f"  Not measured. Priced from {a['forecast']['background']}")
            print_forecast(a["forecast"])
        if "measured" in a:
            print_measured(a["measured"], "Measured result" if "forecast" in a else "Matching IL in archive")
        if "nearest" in a:
            print(f"  Nearest measured build: {a['nearest']['path']}")
            print_members(a["nearest"]["members"])
            if "forecast" not in a:
                print("  No measured pair isolates this change. Nothing to predict from.")
        if a.get("unmeasured_reference"):
            print("  The reference was never measured on this input. No comparison.")
        if "change" in a:
            limit = a["repeat_p95"]
            note = "" if limit is None or abs(a["change"]) > limit else \
                f" · inside the {limit:.3f}% range of repeated identical code"
            if not note and a["swings"][0]:
                note = f" · {seen(a['swings'])}"
            print(f"  Against reference {a['reference']['median']:,.0f}: {a['change']:+.4f}%{note}")


def print_suggest(answers):
    if not answers:
        print("This build is unmeasured, or its input has too few past predictions to rank anything.")
    for a in answers:
        print(a["cohort"])
        print_measured(a["current"], "Starting point")
        print(f"  {a['total']} unmeasured combinations forecast a saving beyond {a['limit']:.3f}%, "
              f"{a['reversing']} of them contradicted by another input.")
        for r in a["rows"]:
            note = f" · shares code with #{r['overlaps']}" if r["overlaps"] else ""
            print(f"  #{r['rank']} {r['change']:+.4f}% → {r['predicted']:,} · {r['contexts']} background"
                  f"{'s' * (r['contexts'] != 1)}, worst {r['worst']:+.4f}%{note}")
            print(f"    {r['before']} → {r['after']}")
            for e in r["elsewhere"]:
                print(f"    {'Contradicted' if any(x > 0 for x in e['changes']) else 'Also saved'} on {e['cohort']}: "
                      + ", ".join(f"{x:+.4f}%" for x in e["changes"][:4]))
            print_members(r["members"], 4)


def seen(swings):
    n, total = swings
    if not total:
        return "no program was measured twice here"
    return f"{n} of {total} repeated programs varied this much"


def ratio(swings):
    return f"[{swings[0]}/{swings[1]}]"


def print_history(h):
    size = f"about {h['size']:g}%"
    if h["held"] is None:
        print(f"    {size}: only {h['pairs']} past pairs, too few to summarize")
    else:
        low, mid, high = h["retained"]
        print(f"    {size}: {h['held']}/{h['pairs']} still saved · kept {low:.0%} / {mid:.0%} / {high:.0%} (quartiles)"
              f" · sizes {-h['smallest']:.2f}% to {-h['largest']:.2f}%")


def print_transfer(result):
    print(f"Short  {result['short']}\nLong   {result['long']}")
    print(f"  Past record: {result['held']} of {result['pairs']} short savings also saved on the long input.")
    print(f"  The {MIN_CHECKS} past savings closest to a given size:")
    for h in result["history"]:
        print_history(h)
    if "reference" not in result:
        print("  Largest short savings that became a cost")
        for r in result["reversals"]:
            print(f"    {r['short']:+.4f}% → {r['long']:+.4f}% · long: {seen(r['long_swings'])}")
            print(f"      {r['before']} → {r['after']}")
        return
    ref = result["reference"]
    for name in ("short", "long"):
        if ref[name] is None:
            print(f"  No usable {name} result for the reference. Measure it first.")
    print(f"Against {ref['path']}")
    for a in result["measured"]:
        text = f"{a['short']['change']:+.4f}%" if "short" in a else "unmeasured"
        kept = f" · kept {a['retained']:.0%}" if a.get("retained") is not None else ""
        print(f"  {text} → {a['long']['change']:+.4f}% ({a['long']['difference']:+,.0f}) · {a['status']}{kept}")
        print(f"    {a['path']}")
        for name in ("short", "long"):
            if name in a and a[name]["swings"][0]:
                print(f"    {name}: {seen(a[name]['swings'])}")
    if result["totals"][0] > len(result["measured"]):
        print(f"  … {result['totals'][0] - len(result['measured'])} more, use --limit")
    print("Measure next on the long input" if result["waiting"] else "Nothing listed is waiting for a long result.")
    for a in result["waiting"]:
        text = f"short {a['short']['change']:+.4f}%" if "short" in a else "short unmeasured"
        s = a.get("similar")
        if s:
            text += f" · {s['held']}/{s['pairs']} similar past savings held" if s["held"] is not None else \
                f" · only {s['pairs']} past pairs"
        if a["inside"]:
            text += f" · its code is part of {len(a['inside'])} build{'s' * (len(a['inside']) != 1)} already measured"
        print(f"  {text}")
        print(f"    {a['path']} · {'saved runner, replay only' if a['runner'] else 'no saved runner, needs a build'}")
        if "short" in a and a["short"]["swings"][0]:
            print(f"    short: {seen(a['short']['swings'])}")
    if result["totals"][1] > len(result["waiting"]):
        print(f"  … {result['totals'][1] - len(result['waiting'])} more, use --limit")


def print_names(title, names, limit=5):
    if names:
        shown = list(dict.fromkeys(n.split("(")[0] for n in names))[:limit]
        print(f"  {title} ({len(names)}): {', '.join(shown)}{' …' if len(names) > limit else ''}")


def print_interact(result):
    code_ = result["code"]
    print(f"Combination {result['slot']}\nReference   {result['reference']}")
    if not result["given"]:
        print("Parts found by exact code. Use --part to name others.")
    print(f"{code_['exact']} of {code_['changed']} changed members match a part exactly.")
    print_names("Changed by several parts", [f"{s['member'].split('(')[0]} [{'+'.join(part_name(i) for i in s['parts'])}, "
                                             f"{s['version']}]" for s in code_["shared"]])
    print_names("Differs from its only part", code_["altered"])
    print_names("Changed by a part but not by the combination", code_["dropped"])
    print_names("In no part", code_["unexplained"])
    if result["leads"]:
        print("  Measured builds that also change some of the code in no part")
        for lead in result["leads"]:
            print(f"    {lead['hits']} members  {lead['path']}")
    for i, (path, info) in enumerate(zip(result["parts"], code_["parts"])):
        name = part_name(i)
        where = f" · measured on other code, {info['background']} members differ" if info["background"] else ""
        print(f"  {name}  {path}{where}")
    print("Changes in instructions. In brackets, how many repeated programs varied at least this much between their own runs.")
    for a in result["answers"]:
        print(a["cohort"])
        for part in a["parts"]:
            print(f"  {part['name']:<13} " + ("unmeasured" if part["difference"] is None else
                                             f"{part['difference']:+,.0f}  {part['change']:+.4f}%  {ratio(part['swings'])}"))
        print("  Sum of parts  " + ("unknown, a part is unmeasured" if a["sum"] is None else f"{a['sum']:+,.0f}"))
        print("  Combination   " + ("unmeasured" if a["combination"] is None else
                                     f"{a['combination']:+,.0f} from {a['readings'][0]} run{'s' * (a['readings'][0] != 1)}"))
        if "extra" in a:
            word = "less" if a["extra"] < 0 else "more"
            comparison = f"costs {word} than the sum" if a["extra"] else "matches the sum"
            print(f"  {'Difference' if a['additive_test'] else 'Remainder':<13} {a['extra']:+,.0f}  {a['extra_percent']:+.4f}%  "
                  f"{ratio(a['swings'])} · " + (comparison if a["additive_test"]
                                                else "parts overlap or differ from the combination"))
        for p in a["partial"]:
            print(f"  {p['name']:<13} {p['difference']:+,.0f}, {p['extra']:+,.0f} against its parts  {ratio(p['swings'])}")
        if a.get("repeat"):
            print(f"  Repeat first  {', '.join(r['name'] for r in a['repeat'])}. One run each, runners saved.")
        for m in a["missing"][:4]:
            how = "replay the saved runner " + m["runner"] if m["runner"] else (
                "needs a build" if m["buildable"] else "needs a merged build, its parts change the same code")
            print(f"  Missing {m['name']}: {how}")
        if len(a["missing"]) > 4:
            print(f"  … {len(a['missing']) - 4} more missing, use --json")
    if result["mixed"]:
        print(f"Parts {', '.join(result['mixed'])} were measured on other code. The difference also contains how each "
              "part\nreacts to the new background. Only the missing runs on this reference can separate the two.")
    if not result["answers"]:
        print("Neither the combination nor any part has a usable measurement.")


def print_audit(answers, rejected):
    fmt = lambda q: "/".join(f"{x:.3f}" for x in q)
    for a in [a for a in answers if a["programs"] >= MIN_CHECKS] or answers:
        print(a["cohort"])
        print(f"  {a['readings']:,} runs of {a['runners']:,} runners contain {a['programs']:,} distinct programs. "
              f"{a['repeated_from_new_source']} runs repeated a known program from a different source.")
        if a["repeat_quantiles"]:
            print(f"  Same code measured twice ({a['repeats']}): median/90%/max difference {fmt(a['repeat_quantiles'])}%"
                  f" · over all their runs {fmt(a['swing_quantiles'])}%")
        if a["error_quantiles"]:
            print(f"  Time-ordered forecasts ({a['predictions']}): median/90%/max error {fmt(a['error_quantiles'])}% "
                  f"of total instructions, against {fmt(a['unchanged_quantiles'])}% for assuming no change")
        if a["inside"][1]:
            print(f"  With the band known at the time: {a['inside'][0]}/{a['inside'][1]} inside, "
                  f"{a['wins'][0]}/{a['wins'][1]} savings and {a['losses'][0]}/{a['losses'][1]} regressions "
                  f"had the right direction, {a['undecided']} left undecided")
        for m in a["misses"][:3]:
            print(f"    miss {m['error']:+.3f}: forecast {m['predicted']:+.3f}%, measured {m['actual']:+.3f}%  {m['path']}")
        for paths in a["conflicts"]:
            print(f"  Withheld, same code but different fuel or counts: {', '.join(paths[:3])}")
    small = [a for a in answers if a["programs"] < MIN_CHECKS]
    if len(small) < len(answers) and small:
        print(f"{len(small)} smaller groups with other inputs or drivers hold {sum(a['programs'] for a in small)} programs, use --json")
    reasons = defaultdict(int)
    for r in rejected:
        reasons[r["reason"]] += 1
    for reason, n in sorted(reasons.items(), key=lambda x: -x[1]):
        print(f"Rejected {n}: {reason}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    build = commands.add_parser("index", help="create or extend an index from measurement archives")
    build.add_argument("index", type=Path)
    build.add_argument("archives", nargs="+", type=Path)
    build.add_argument("--skip", action="append", default=[], help="path pattern to leave unread, e.g. '*/round28.*'")
    build.add_argument("--jobs", type=int, default=4)
    build.add_argument("--copies", action="store_true",
                       help="also accept verified copies marked reused when the original run is not indexed")
    ask = commands.add_parser("show", help="look up a build, or price edits on top of it")
    ask.add_argument("index", type=Path)
    ask.add_argument("slot", type=Path, help="measured slot or published checker")
    ask.add_argument("--ref", type=Path, help="slot to compare against")
    ask.add_argument("--add", nargs=2, action="append", default=[], metavar=("NEW", "OLD"),
                     help="apply the change from OLD to NEW, repeat to stack edits")
    rank = commands.add_parser("next", help="rank unmeasured combinations on top of a measured build")
    rank.add_argument("index", type=Path)
    rank.add_argument("slot", type=Path)
    rank.add_argument("--limit", type=int, default=5)
    check = commands.add_parser("check", help="report noise, repeated work and forecast accuracy")
    check.add_argument("index", type=Path)
    move = commands.add_parser("transfer", help="compare short and long results, list what lacks a long run")
    move.add_argument("index", type=Path)
    move.add_argument("slots", nargs="*", type=Path, help="default: everything faster than --ref on either input")
    move.add_argument("--ref", type=Path, help="slot to compare against. Without it, show the past record only")
    move.add_argument("--limit", type=int, default=10)
    move.add_argument("--inputs", nargs=2, metavar=("SHORT", "LONG"), help="input digest prefixes, default the best covered pair")
    mix = commands.add_parser("interact", help="compare a combination with the sum of its parts")
    mix.add_argument("index", type=Path)
    mix.add_argument("slot", type=Path, help="the combination, measured or just published")
    mix.add_argument("--ref", type=Path, required=True, help="the build all parts were added to")
    mix.add_argument("--part", nargs="+", action="append", default=[], metavar="SLOT",
                     help="NEW, or NEW OLD if the part was measured against another build. Default: find exact parts")
    for p in (ask, rank, check, move, mix):
        p.add_argument("--exclude", action="append", default=[], metavar="TEXT", help="ignore runs whose path contains TEXT")
        p.add_argument("--json", action="store_true")
    args = parser.parse_args()
    if args.command == "index":
        index = load(args.index) if args.index.exists() else empty()
        total, new = update(index, args.archives, args.skip, args.jobs, copies=args.copies)
        calibrate(index)
        staged = args.index.with_name(args.index.name + ".partial")
        staged.write_text(json.dumps(index, separators=(",", ":")))
        staged.replace(args.index)
        print(f"{total:,} verified runs, {new:,} new, {len(index['rejected'])} rejected. See check for reasons.")
        if index["revision"] < code["REVISION"]:
            print("This older index also counts nullability annotations as code. Build a fresh one to ignore them.")
        return
    index = load(args.index)
    if args.command == "show":
        result, display = show(index, args.slot, args.ref, args.add, args.exclude), print_show
    elif args.command == "next":
        result, display = suggest(index, args.slot, args.limit, args.exclude), print_suggest
    elif args.command == "transfer":
        result = transfer(index, args.slots, args.ref, args.exclude, args.limit, args.inputs)
        display = print_transfer
    elif args.command == "interact":
        result, display = interact(index, args.slot, args.ref, args.part, args.exclude), print_interact
    else:
        result, display = audit(index, args.exclude), lambda r: print_audit(r, index["rejected"])
    if args.json:
        print(json.dumps(result, indent=2))
    else:
        display(result)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError) as exc:
        sys.exit(f"Cannot use this evidence. {exc}")
