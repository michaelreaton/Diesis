#!/usr/bin/env python3
# Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
# SPDX-License-Identifier: Apache-2.0
"""Draws the pictures of the README: the banner, the way of a proof, the progress of the translation, also of our own kernel, and the times, each for a light and for a dark page, and the badges.

  python3 docs/images/draw.py

The times come from arena.json beside it, which scripts/update-reports.py writes, and the counts of methods from proving/docs/progress.json, which
proving/scripts/count-models.py writes. Nobody types a number here.
"""
import html
import json
from datetime import datetime
from pathlib import Path

OUT = Path(__file__).resolve().parent
SANS = "-apple-system,BlinkMacSystemFont,'Segoe UI','Noto Sans',Helvetica,Arial,sans-serif"
MONO = "ui-monospace,SFMono-Regular,Menlo,Consolas,'DejaVu Sans Mono',monospace"
THEMES = {
    "light": dict(ink="#1f2328", soft="#59636e", line="#d1d9e0", card="#f6f8fa", accent="#5b3fd6", good="#1a7f37", bar="#afb8c1",
                  from_="#6d4aff", to="#b14bd8"),
    "dark": dict(ink="#f0f6fc", soft="#9198a1", line="#3d444d", card="#151b23", accent="#a792ff", good="#3fb950", bar="#59636e",
                 from_="#8a6dff", to="#d07bf0"),
}
rough = lambda seconds: f"{seconds:.0f}" if seconds >= 9.5 else f"{seconds:.1f}".removesuffix(".0")
ARENA = json.loads((OUT / "arena.json").read_text(encoding="utf-8"))
LEAN, OURS = next(row["wall"] for row in ARENA["table"] if row["name"] == "official"), ARENA["workloads"]["Mathlib"]
THREADS = {2: "two", 4: "four", 8: "eight"}.get(ARENA["workers"], ARENA["workers"])
SECONDS = [  # Mathlib
    ("Lean's kernel", "one thread", LEAN, f"{LEAN:.0f} s"),
    ("Diesis", f"processor time of its {THREADS} threads", OURS["cpu"], f"{rough(OURS['cpu'])} s"),
    ("Diesis", "on the clock", OURS["wall"], f"{rough(OURS['wall'])} s"),
]
COUNT = json.loads((OUT.parents[1] / "proving/docs/progress.json").read_text(encoding="utf-8"))
ROWS = 5  # versions in one picture


def methods(row):
    """All methods of a library or of the kernel: each one has one answer, and its kinds are the numbers of the row."""
    return sum(n for n in row.values() if type(n) is int)


def day(date):
    d = datetime.strptime(date, "%Y-%m-%d")
    return f"{d.day} {d:%B}"


def versions(count):
    """The versions for which there is room: the first one, and the newest. One that had a repair, as 2.1.0 had 2.1.1, leaves its place to that."""
    last = {row["version"].rsplit(".", 1)[0]: row for row in count["history"]}
    rows = [(row["version"], day(row["date"]), row["models"]) for row in last.values()]
    return rows if len(rows) <= ROWS else [rows[0], *rows[1 - ROWS:]]


def kernel_steps(count):
    return [("Has a model", "in Lean", count["kernel"]["model"] + count["kernel"]["condition"]), ("Has a proof", "in Lean", count["by hand"]["proofs about the kernel"]["methods"])]


METHODS, MODELS = sum(methods(row) for row in COUNT["libraries"].values()), versions(COUNT)
KERNEL, KERNEL_STEPS = methods(COUNT["kernel"]), kernel_steps(COUNT)
BADGES = [  # file, words on the left and on the right with their widths, colour
    ("nuget", "NuGet", 34, "Diesis", 35, "#6d4aff"),
    ("lean", "Lean", 26, "4.33.1 to 4.38", 81, "#6d4aff"),
    ("licence", "licence", 39, "Apache-2.0", 62, "#6d4aff"),
    ("agents", "\U0001f916 AI & agents", 79, "welcome", 51, "#1a7f37"),
    ("sponsor", "\U0001f49c sponsor", 60, "Diesis", 35, "#bf3989"),
]


def text(x, y, words, size, colour, weight=400, anchor="start", font=SANS, more=""):
    return (f'<text x="{x}" y="{y}" font-family="{font}" font-size="{size}" font-weight="{weight}" fill="{colour}" '
            f'text-anchor="{anchor}"{more}>{html.escape(words, quote=False)}</text>')


def picture(width, height, label, body):
    return "\n".join([f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width} {height}" width="{width}" height="{height}" '
                      f'role="img" aria-label="{html.escape(label)}">', *body, "</svg>", ""])


def banner(c):
    # The sharp sign, which is what a diesis is, with a check mark for its last stroke.
    sign = [
        f'<defs><linearGradient id="g" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="{c["from_"]}"/>'
        f'<stop offset="1" stop-color="{c["to"]}"/></linearGradient></defs>',
        '<rect x="112" y="22" width="112" height="112" rx="26" fill="url(#g)"/>',
        '<g fill="none" stroke="#fff" stroke-linecap="round" stroke-linejoin="round">',
        '<path stroke-width="7" d="M155 48V112M181 42V106"/>',
        '<path stroke-width="11" d="M142 72L194 60"/>',
        '<path stroke-width="11" d="M142 92L157 105L196 80"/>',
        "</g>",
    ]
    return picture(816, 156, "Diesis. Prove your C# code right for every input.", [
        *sign,
        text(252, 76, "Diesis", 58, c["ink"], 700, more=' textLength="166"'),
        text(442, 76, "QED, PDQ.", 22, c["soft"], more=' font-style="italic"'),
        text(254, 119, "Prove your C# code right for every input.", 25, c["ink"], 600),
    ])


def way(c):
    steps = [("Your compiled C#", "a method and a claim"), ("Lean", "a model and a proof"),
             ("Two kernels", "check every step"), ("dotnet test", "same code as proved?")]
    wide, gap, out = 178, 34, []
    for i, (title, below) in enumerate(steps):
        x = 1 + i * (wide + gap - 2)
        out.append(f'<rect x="{x}" y="1" width="{wide}" height="76" rx="12" fill="{c["card"]}" stroke="{c["line"]}"/>')
        out.append(text(x + wide / 2, 34, title, 16, c["ink"], 600, "middle"))
        out.append(text(x + wide / 2, 57, below, 13, c["soft"], 400, "middle"))
        if i:
            out.append(f'<path d="M{x - 26} 39h18m-6 -6l6 6l-6 6" fill="none" stroke="{c["accent"]}" stroke-width="2.5" '
                       'stroke-linecap="round" stroke-linejoin="round"/>')
    return picture(816, 78, "From your compiled C# to a model and a proof in Lean, checked by two kernels, and compared by dotnet test "
                            "with the code it has loaded.", out)


def times(c):
    left, widest, y, out = 300, 440, 22, [text(0, 18, "Checking all of Mathlib", 16, c["ink"], 600)]
    for who, what, seconds, says in SECONDS:
        y += 34
        ours = who == "Diesis"
        length = max(8, round(widest * seconds / max(row[2] for row in SECONDS), 1))
        out.append(f'<text x="0" y="{y}" font-family="{SANS}" font-size="14" fill="{c["soft"]}"><tspan fill="{c["ink"]}" '
                   f'font-weight="600">{html.escape(who, quote=False)}</tspan>, {what}</text>')
        out.append(f'<path d="M{left} {y - 14}h{length - 4:.1f}a4 4 0 0 1 4 4v10a4 4 0 0 1 -4 4h-{length - 4:.1f}z" '
                   f'fill="{c["accent"] if ours else c["bar"]}"/>')
        out.append(text(left + length + 10, y, says, 14, c["ink"], 600))
    return picture(816, y + 14, times_said(), out)


def times_said():
    lean, processor, clock = (rough(seconds) for _, _, seconds, _ in SECONDS)
    return f"Seconds to check all of Mathlib. Lean's kernel with one thread: {lean}. Diesis: {processor} of processor time over {THREADS} threads, and {clock} on the clock."


def bars(c, title, rows, whole, footer, said):
    """One bar for each row: its two words, and how many of the whole."""
    left, wide, y, out = 200, 440, 22, [text(0, 18, title, 16, c["ink"], 600)]
    for name, more, count in rows:
        y += 34
        length = max(2, round(wide * count / whole, 1))
        out.append(f'<text x="0" y="{y}" font-family="{SANS}" font-size="14" fill="{c["soft"]}"><tspan fill="{c["ink"]}" '
                   f'font-weight="600">{name}</tspan>, {more}</text>')
        out.append(f'<path d="M{left} {y - 14}h{length:.1f}v18h-{length:.1f}z" fill="{c["accent"]}"/>')
        rest = wide - length - 2
        out.append(f'<path d="M{left + length + 2:.1f} {y - 14}h{rest - 4:.1f}a4 4 0 0 1 4 4v10a4 4 0 0 1 -4 4h-{rest - 4:.1f}z" fill="{c["line"]}"/>')
        out.append(text(left + wide + 10, y, f"{count:,}", 14, c["ink"], 600))
        share = 100 * count / whole
        out.append(text(left + wide + 66, y, f"{share:.0f} %" if share >= 1 else f"{share:.1f} %", 14, c["soft"]))
    y += 28
    out.append(text(left + wide, y, footer, 13, c["soft"], anchor="end"))
    return picture(816, y + 8, said, out)


def progress(c, count):
    whole, rows, libraries = sum(methods(row) for row in count["libraries"].values()), versions(count), len(count["libraries"])
    said = ", ".join(f"{version} {models:,}" for version, _, models in rows)
    return bars(c, f"Methods that Diesis can read, in {libraries} public .NET libraries", rows, whole, f"all {whole:,} methods",
                f"Methods with a model, of {whole:,} in {libraries} public .NET libraries: {said}.")


def progress_said(count):
    """The words for a page that shows the picture."""
    whole = sum(methods(row) for row in count["libraries"].values())
    return f"Methods with a model, of {whole:,} in {len(count['libraries'])} public .NET libraries. " + " ".join(
        f"Version {version}: {models:,}, {100 * models / whole:.0f} %." for version, _, models in versions(count))


def kernel(c, count):
    whole, steps = methods(count["kernel"]), kernel_steps(count)
    said = ", ".join(f"{name.lower()} {more}: {n:,}" for name, more, n in steps)
    return bars(c, "Diesis on its own kernel", steps, whole, f"all {whole:,} methods", f"Of the {whole:,} methods of Diesis's own kernel, {said}.")


def kernel_said(count):
    whole, ((*_, models), (*_, proofs)) = methods(count["kernel"]), kernel_steps(count)
    return f"Of the {whole:,} methods of Diesis's own kernel, {models:,} have a model in Lean, {100 * models / whole:.0f} %, and {proofs:,} have a proof about their answers."


def badge(left, left_width, right, right_width, colour):
    """Drawn here, so that the README needs no other site for it."""
    middle, wide = left_width + 10, left_width + right_width + 20
    font = "Verdana,'DejaVu Sans',Geneva,sans-serif"
    return picture(wide, 20, f"{left}: {right}", [
        f'<clipPath id="r"><rect width="{wide}" height="20" rx="3"/></clipPath>',
        f'<g clip-path="url(#r)"><path fill="#555" d="M0 0h{middle}v20H0z"/><path fill="{colour}" d="M{middle} 0h{right_width + 10}v20H{middle}z"/></g>',
        text(5, 14, left, 11, "#fff", font=font, more=f' textLength="{left_width}"'),
        text(middle + 5, 14, right, 11, "#fff", font=font, more=f' textLength="{right_width}"'),
    ])


def pictures(count=COUNT):
    """The name of each file, and what is in it."""
    for theme, colours in THEMES.items():
        for name, draw in (("banner", banner), ("how-it-works", way), ("mathlib", times)):
            yield f"{name}-{theme}.svg", draw(colours)
        for name, draw in (("progress", progress), ("kernel", kernel)):
            yield f"{name}-{theme}.svg", draw(colours, count)
    for name, *parts in BADGES:
        yield f"badge-{name}.svg", badge(*parts)


def main():
    for name, text in pictures():
        (OUT / name).write_text(text, encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
