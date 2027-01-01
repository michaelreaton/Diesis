#!/usr/bin/env bash
# Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
# SPDX-License-Identifier: Apache-2.0
#
# The machine, its model, its program and its proof.
#
#   bash proving/largo/check.sh check [FOLDER]    makes the model and the program again, compares them with the files here, and lets Lean check all proofs
#   bash proving/largo/check.sh remake [FOLDER]   writes Diesis.Largo.Machine/CheckedProgram.cs and Proofs/Compiled.lean again, after a change of the machine or of the translation, and then does the same
#
# With LARGO_WORK=FOLDER, a folder that is not there yet, everything is made in it and stays there.
# It needs the .NET SDK, elan and git. Lean gets con-leche at the revision that Proofs/lakefile.toml names and builds what is needed of it. With FOLDER, a clone of con-leche at this revision, it takes that one.
set -euo pipefail
mode="${1:-}"
if [[ $mode != check && $mode != remake ]]; then sed -n '5,12p' "$0" >&2; exit 64; fi
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
machine=Diesis.Largo.Machine
classes=("$machine" Diesis.Rules.Rules Diesis.Largo.Acceptance)
libraries=(Dotnet DotnetProofs DotnetPatterns DotnetDecimal DotnetBits)
if [[ -n ${LARGO_WORK:-} ]]; then
    mkdir "$LARGO_WORK"
    work="$(cd "$LARGO_WORK" && pwd)"
else
    work="$(mktemp -d)"
    trap 'rm -rf -- "$work"' EXIT
fi
mkdir "$work/Proofs" "$work/$machine"

cp -r "$here"/Proofs/*.lean "$here/Proofs/Allegro" "$here/Proofs/lakefile.toml" "$here/Proofs/lean-toolchain" "$work/Proofs/"
if [[ -n ${2:-} ]]; then
    wanted="$(sed -n 's/^rev = "\(.*\)"/\1/p' "$here/Proofs/lakefile.toml")"
    if [[ "$(git -C "$2" rev-parse HEAD)" != "$wanted" || -n "$(git -C "$2" status --porcelain)" ]]; then echo "$2 is not con-leche at $wanted, without changes" >&2; exit 1; fi
    # The folder takes the place of the address and the revision.
    sed -i -e "s|^git = \"https://github.com/leanprover/con-leche\"\$|path = \"$(cd "$2" && pwd)\"|" -e '/^rev = /d' "$work/Proofs/lakefile.toml"
    grep -q '^path = ' "$work/Proofs/lakefile.toml"
fi

# The model of the machine of today, in $work/model.
model() {
    echo "== The model of the machine"
    dotnet build "$root/proving/Diesis.Proving" -c Release --nologo -v:q
    dotnet build "$here/$machine" -c Release --nologo -v:q
    rm -rf "$work/model"
    mkdir "$work/model"
    dotnet "$root/proving/Diesis.Proving/bin/Release/net11.0/Diesis.Proving.dll" --model "$here/$machine/bin/Release/net11.0/$machine.dll" "${classes[@]}" --out "$work/model" > "$work/model.log" || { cat "$work/model.log"; exit 1; }
}

# Lets Lean build one of the modules. Compiling writes the program into $work.
prove() {
    (cd "$work/Proofs" && lake build "$1") | tee "$work/lean.log"
    if grep -q "declaration uses" "$work/lean.log"; then echo "something is not proved" >&2; exit 1; fi
}

model
if [[ $mode == remake ]]; then
    for file in Compiled "${libraries[@]}"; do cp "$work/model/$file.lean" "$here/Proofs/"; cp "$work/model/$file.lean" "$work/Proofs/"; done
    echo "== The program"
    prove Compiling
    if ! cmp -s "$work/$machine/CheckedProgram.cs" "$here/$machine/CheckedProgram.cs"; then
        cp "$work/$machine/CheckedProgram.cs" "$here/$machine/"
        model
        cp "$work/model/Compiled.lean" "$here/Proofs/"
        cp "$work/model/Compiled.lean" "$work/Proofs/"
    fi
fi
for file in Compiled "${libraries[@]}"; do cmp "$work/model/$file.lean" "$here/Proofs/$file.lean"; done

echo "== The proofs"
prove Stored
for theorem in nobody_accepts_everything accepted_is_stored no_accepted_theorem_says_everything; do
    grep -q "'Allegro.$theorem' depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$work/lean.log"
done
cmp "$work/$machine/CheckedProgram.cs" "$here/$machine/CheckedProgram.cs"
echo "Lean has checked the proofs about the machine of today, with the three usual axioms."
