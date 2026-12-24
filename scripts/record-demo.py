#!/usr/bin/env python3
# Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
# SPDX-License-Identifier: Apache-2.0
"""Runs the example of the README and draws what it printed as docs/demo.svg.

  python3 scripts/record-demo.py [--out docs/demo.svg]

Needs Lean 4.37.1 through elan, and diesis-4.37.1 on the PATH. The picture has its own dark
background, so it reads the same on a light and on a dark page. All text is there from the start and
lights up once, in order. The text is what the commands printed. Long lines are wrapped.
"""
import argparse
import html
import subprocess
import tempfile
from pathlib import Path

FILES = {
    "lean-toolchain": "leanprover/lean4:v4.37.1\n",
    "lakefile.toml": 'name = "proofs"\ndefaultTargets = ["Fermat"]\n\n[[lean_lib]]\nname = "Fermat"\n\n'
                     '[[lean_lib]]\nname = "Helpers"\n',
    "Helpers.lean": "axiom key_step (a b c n : Nat) :\n    0 < a → 0 < b → 2 < n → a ^ n + b ^ n ≠ c ^ n\n",
    "Fermat.lean": "import Helpers\n\ntheorem fermat (a b c n : Nat) (ha : 0 < a) (hb : 0 < b) (hn : 2 < n) :\n"
                   "    a ^ n + b ^ n ≠ c ^ n := key_step a b c n ha hb hn\n",
}
COMMANDS = [
    "tail -2 Fermat.lean",
    "lake build | tail -1",
    "lake env leanexport Fermat -- fermat > fermat.ndjson",
    "diesis-4.37.1 --check-export fermat.ndjson --target fermat \\\n"
    "    --allow-axioms propext,Quot.sound,Classical.choice | grep -E 'REFUSED|VERDICT'",
    "cat Helpers.lean",
]
COLUMNS, CHARACTER, LINE, LEFT, TOP = 92, 8.43, 21, 20, 56
COLOURS = {"prompt": "#7ee787", "command": "#f0f6fc", "output": "#b1bac4", "good": "#7ee787", "bad": "#ffa198"}


def record(folder):
    for name, text in FILES.items():
        (folder / name).write_text(text, encoding="utf-8")
    subprocess.run(["lake", "update"], cwd=folder, check=True, capture_output=True)
    scene = []
    for command in COMMANDS:
        result = subprocess.run(["bash", "-c", command], cwd=folder, capture_output=True, text=True)
        if result.stderr.strip():
            raise SystemExit(f"{command}\n{result.stderr}")
        scene.append((command, result.stdout.rstrip("\n").split("\n") if result.stdout else []))
    return scene


def wrap(line):
    parts = []
    while len(line) > COLUMNS:
        at = line.rfind(" ", 1, COLUMNS + 1)
        at = at if at > 0 else COLUMNS
        parts.append(line[:at])
        line = line[at:].lstrip()
    return [*parts, line]


def draw(scene):
    rows, clock, y = [], 0.0, TOP  # (y, colour, text, the second at which it lights up)
    for command, printed in scene:
        for number, line in enumerate(command.split("\n")):
            rows.append((y, "command", ("$ " if number == 0 else "  ") + line, clock))
            y += LINE
        clock += 0.8
        for line in printed:
            colour = "bad" if "refused" in line.lower() else "good" if "success" in line else "output"
            for part in wrap(line):
                rows.append((y, colour, part, clock))
                y += LINE
        clock += 0.9 if printed else 0
        y += LINE // 2
    width, height = round(2 * LEFT + COLUMNS * CHARACTER), y + 4
    out = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width} {height}" width="{width}" height="{height}" '
        'role="img" aria-label="A theorem that Lean builds without a warning. Diesis refuses it, because it rests on '
        'an axiom in another file.">',
        "<style>",
        "text{font:14px ui-monospace,SFMono-Regular,Menlo,Consolas,'DejaVu Sans Mono','Liberation Mono',monospace;"
        "white-space:pre}",
        "@media (prefers-reduced-motion:no-preference){text{animation:light .3s backwards}}",
        "@keyframes light{from{opacity:.3}}",
        "</style>",
        f'<rect x=".5" y=".5" width="{width - 1}" height="{height - 1}" rx="8" fill="#0d1117" stroke="#30363d"/>',
        *(f'<circle cx="{LEFT + 6 + 20 * i}" cy="22" r="6" fill="{c}"/>'
          for i, c in enumerate(("#ff5f57", "#febc2e", "#28c840"))),
    ]
    for y, colour, text, start in rows:
        body = html.escape(text, quote=False)
        if body.startswith("$ "):
            body = f'<tspan fill="{COLOURS["prompt"]}">$</tspan>{body[1:]}'
        # The length keeps the columns in place whatever font the reader has.
        out.append(f'<text x="{LEFT}" y="{y}" fill="{COLOURS[colour]}" xml:space="preserve" '
                   f'textLength="{len(text) * CHARACTER:.1f}" style="animation-delay:{start:.1f}s">{body}</text>')
    return "\n".join([*out, "</svg>", ""]), clock


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path, default=Path(__file__).resolve().parent.parent / "docs/demo.svg")
    options = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        scene = record(Path(folder))
    for command, printed in scene:
        print("$ " + command, *printed, sep="\n")
    picture, seconds = draw(scene)
    options.out.write_text(picture, encoding="utf-8")
    print(f"\n{options.out}: {len(picture):,} characters, {seconds:.0f} s")


if __name__ == "__main__":
    main()
