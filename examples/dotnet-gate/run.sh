#!/usr/bin/env bash
# The gate demonstration: a .NET method, its Lean certificate, and a gate that refuses every
# altered copy. docs/dotnet-gate.md says what this shows and what it does not.
#
#   examples/dotnet-gate/run.sh WORK
#
# WORK is a directory of its own: created if missing, reused if a previous run left it (every
# step is redone or incremental). Needs git, the .NET 11 SDK, Lean 4.35.0 installed through elan
# (`elan toolchain install leanprover/lean4:v4.35.0`) and python3. Downloads LeanCIL at a pinned
# commit and builds the part of its Lean library the proof imports (about 250 Lake jobs).
# LEAN_NUM_THREADS bounds Lean's threads. Ends with status 0 only if every step had the outcome
# written next to it.
set -euo pipefail

work=${1:?usage: run.sh WORK}
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
leancil_url=https://github.com/NethermindEth/LeanCIL.git
leancil_commit=d6e47339ccd4195a15922f7c65d5db99a4b5702d
toolchain=leanprover/lean4:v4.35.0
# What ExampleProof.correctness must state: its statement fingerprint (docs/design.md, 9.3),
# recorded from the run that docs/dotnet-gate.md reports. Pinning it is the reviewer's act of
# saying "this is the statement I read".
expected_statement=${EXPECTED_STATEMENT:-392de0ff0f1ae478f7b9f69f005fd81e1eb48586c4810f0c77cc93422b0b3436}
standard=propext,Quot.sound,Classical.choice

mkdir -p "$work"
work=$(cd "$work" && pwd)
src=$work/leancil
out=$work/out
mkdir -p "$out"
failures=0

step() { printf '\n== %s\n' "$*"; }
lean() { (cd "$src" && elan run "$toolchain" lake env "$@"); }

# expect EXIT SUBSTRING LOG -- COMMAND...: runs COMMAND with output to LOG and checks both.
expect() {
    local want=$1 text=$2 log=$3
    shift 4
    set +e
    "$@" > "$log" 2>&1
    local got=$?
    set -e
    if [[ $got == "$want" ]] && grep -qF -- "$text" "$log"; then
        printf 'PASS  exit %s, "%s"\n' "$got" "$text"
    else
        printf 'FAIL  exit %s (wanted %s), "%s" %s in %s\n' "$got" "$want" "$text" \
            "$(grep -qF -- "$text" "$log" && echo found || echo missing)" "$log"
        failures=$((failures + 1))
    fi
    grep -E '^(VERDICT|REFUSED|REJECTED|DECLINED)|REFUSED:|^    (kind|statement|axioms) |admitted' "$log" | sed 's/^/      /' || true
}

diesis() { dotnet "$repo/src/Diesis.Cli/bin/Release/net11.0/diesis.dll" "$@"; }

step "Diesis: build"
dotnet build "$repo/src/Diesis.Cli" -c Release -nologo -v:q > "$out/diesis-build.log"

step "LeanCIL $leancil_commit: fetch and build the extractor and the example assembly"
if [[ ! -d $src/.git ]]; then
    git clone --quiet "$leancil_url" "$src"
fi
git -C "$src" -c advice.detachedHead=false checkout --quiet "$leancil_commit"
(cd "$src" && dotnet build Extractor -c Release -nologo -v:q > "$out/leancil-extractor.log" \
    && dotnet build Examples/Assembly -c Release -nologo -v:q > "$out/leancil-examples.log")

step "Extract Arithmetic::Add(ulong,ulong): public static ulong Add(ulong x, ulong y) => unchecked(x + y);"
(cd "$src" && rm -rf artifacts/Add && ./Extractor/bin/leancil extract Examples/Assembly/bin/Examples.dll \
    "Arithmetic::Add(ulong,ulong)" artifacts/Add)

framework=(CIL.Runtime.ProgramEntry CIL.Extraction.DecodedDefinition CIL.SymbolicExecution
           CIL.InstructionEquations CIL.Safety.Execution CIL.Safety.ResolutionFacts
           CIL.Safety.MethodContract)

step "Lean 4.35: build the framework modules the proof imports"
(cd "$src" && elan run "$toolchain" lake build "${framework[@]}" > "$out/lake-build.log" 2>&1) \
    || { tail -20 "$out/lake-build.log"; exit 1; }

olean=$work/olean
mkdir -p "$olean"
compile() { # MODULE SOURCE: Lean compiles only files under its root, so the source is copied there.
    local log=$out/$(basename "$2" .lean).lean.log
    cp "$2" "$src/$1.lean"
    lean bash -c 'LEAN_PATH="$LEAN_PATH:$0" lean -o "$1" "$2"' "$olean" "$olean/$1.olean" "$1.lean" \
        > "$log" 2>&1 || { cat "$log"; return 1; }
    grep -h "depends on axioms\|does not depend" "$log" | sed 's/^/  Lean: /' || true
}
leanchecker() { lean bash -c 'LEAN_PATH="$LEAN_PATH:$0" leanchecker "$1"' "$olean" "$1"; }
leanexport() { lean bash -c 'LEAN_PATH="$LEAN_PATH:$0" leanexport "$@"' "$olean" "$@"; }

step "Lean 4.35: elaborate the extraction and the proof, and replay both in Lean's kernel"
compile Extracted "$src/artifacts/Add/Extracted.lean"
compile Proof "$src/Examples/Proofs/Add.lean"
printf 'import Extracted\n#print axioms Extracted.method0_body_validated\n#print axioms Extracted.method0_decoded\n' \
    > "$work/ExtractedAxioms.lean"
compile ExtractedAxioms "$work/ExtractedAxioms.lean"
leanchecker Extracted > "$out/leanchecker-Extracted.log" 2>&1
leanchecker Proof > "$out/leanchecker-Proof.log" 2>&1
echo "  leanchecker accepted Extracted and Proof"

# The two theorems about the method, and the two that tie Extracted.program to the method's bytes
# in the assembly: without these, the certificate would not depend on the bytes at all.
theorems=(ExampleProof.correctness ExampleProof.holds Extracted.method0_body_validated Extracted.method0_decoded)

step "Export the certificate (the theorems' closure) and the base (the framework's whole environment)"
{ printf 'import %s\n' "${framework[@]}"; } > "$work/Base.lean"
compile Base "$work/Base.lean"
leanexport Proof -- "${theorems[@]}" > "$out/cert.ndjson"
leanexport Base > "$out/base.ndjson"
head -1 "$out/cert.ndjson"
ls -l "$out/cert.ndjson" "$out/base.ndjson" | awk '{print "  " $5 " bytes  " $9}'

step "Diesis checks the certificate (plain check, as before)"
expect 0 "VERDICT   accepted" "$out/diesis-plain.log" -- diesis --check-export "$out/cert.ndjson"

gate=(--target ExampleProof.correctness --target ExampleProof.holds
      --target Extracted.method0_body_validated --target Extracted.method0_decoded
      --expect-statement "ExampleProof.correctness=$expected_statement" --allow-axioms "$standard")

step "The gate: both theorems exist, are theorems, rest only on standard axioms; the statement is pinned"
expect 0 "every target met the policy" "$out/gate.log" -- diesis --check-export "$out/cert.ndjson" "${gate[@]}" --json "$out/gate.json"

step "Tampered 1: the theorem replaced by an axiom of the same name and statement (Lean accepts this file)"
compile Proof "$here/variants/AxiomNotTheorem.lean"
leanexport Proof -- ExampleProof.correctness > "$out/t1.ndjson"
expect 3 "ExampleProof.correctness is an axiom, not a theorem" "$out/t1.log" -- \
    diesis --check-export "$out/t1.ndjson" --target ExampleProof.correctness \
    --expect-statement "ExampleProof.correctness=$expected_statement" --allow-axioms "$standard"

step "Tampered 2: a true theorem of the same name stating something weaker (Lean accepts this file)"
compile Proof "$here/variants/WeakerStatement.lean"
leanexport Proof -- ExampleProof.correctness > "$out/t2.ndjson"
expect 3 "ExampleProof.correctness states" "$out/t2.log" -- \
    diesis --check-export "$out/t2.ndjson" --expect-statement "ExampleProof.correctness=$expected_statement" \
    --allow-axioms "$standard"

step "Tampered 3: the arithmetic fact assumed as an axiom one lemma down (Lean accepts this file)"
compile Proof "$here/variants/AxiomInDependency.lean"
leanexport Proof -- ExampleProof.correctness > "$out/t3.ndjson"
expect 3 "depends on an axiom not allowed: ExampleProof.wrap_add" "$out/t3.log" -- \
    diesis --check-export "$out/t3.ndjson" --expect-statement "ExampleProof.correctness=$expected_statement" \
    --allow-axioms "$standard"
compile Proof "$src/Examples/Proofs/Add.lean"

step "Tampered 4: the proof swapped for another theorem's, in the export"
python3 -I "$here/tamper.py" "$out/cert.ndjson" "$out/t4.ndjson" swap-proof ExampleProof.correctness BitVec.toNat_add
expect 1 "VERDICT   rejected" "$out/t4.log" -- diesis --check-export "$out/t4.ndjson" "${gate[@]}"

step "Tampered 5: the method's IL changed from add (0x58) to sub (0x59) in the export, nothing else"
# The body bytes 12 02 03 58 2A (tiny header, ldarg.0, ldarg.1, add, ret) are one numeral.
python3 -I "$here/tamper.py" "$out/cert.ndjson" "$out/t5.ndjson" natlit $((0x120203582A)) $((0x120203592A))
expect 1 "VERDICT   rejected" "$out/t5.log" -- diesis --check-export "$out/t5.ndjson" "${gate[@]}"

step "Manifest: check the base once and record what was checked"
expect 0 "manifest written to" "$out/base.log" -- diesis --check-export "$out/base.ndjson" --write-manifest "$out/base.manifest.json"
manifest_sha=$(sha256sum "$out/base.manifest.json" | cut -d' ' -f1)
echo "  manifest SHA-256 $manifest_sha"

step "The certificate against the base: framework admitted, the rest checked"
expect 0 "admitted from the manifest $manifest_sha" "$out/gate-manifest.log" -- \
    diesis --check-export "$out/cert.ndjson" "${gate[@]}" --manifest "$out/base.manifest.json" --manifest-sha256 "$manifest_sha"

step "Tampered 6: a base theorem's proof swapped, its name kept, with the manifest on"
python3 -I "$here/tamper.py" "$out/cert.ndjson" "$out/t6.ndjson" swap-proof BitVec.toNat_add instDecidableLtBitVec._proof_1
expect 1 "VERDICT   rejected" "$out/t6.log" -- \
    diesis --check-export "$out/t6.ndjson" "${gate[@]}" --manifest "$out/base.manifest.json" --manifest-sha256 "$manifest_sha"

step "Tampered 7: the manifest edited after it was pinned"
cp "$out/base.manifest.json" "$out/edited.manifest.json"
printf ' ' >> "$out/edited.manifest.json"
expect 3 "cannot be used" "$out/t7.log" -- \
    diesis --check-export "$out/cert.ndjson" "${gate[@]}" --manifest "$out/edited.manifest.json" --manifest-sha256 "$manifest_sha"

printf '\n%s\n' "$([[ $failures == 0 ]] && echo "every step had the expected outcome" || echo "$failures step(s) did not")"
exit $((failures == 0 ? 0 : 1))
