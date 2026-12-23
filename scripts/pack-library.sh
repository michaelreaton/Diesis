#!/usr/bin/env bash
# Pack the library from source, then build and run a program that uses each package.
# It has a directory of its own because publish-nuget.yml publishes all that pack-nuget.sh writes.
set -euo pipefail
if (( $# < 1 || $# > 2 )); then
    echo "usage: $0 fresh-directory [all|LeanVersion]" >&2
    exit 64
fi
case "${2-all}" in
    all) versions=(4.36.0 4.37.0 4.37.1 4.38.0-rc1) ;;
    4.36.0|4.37.0|4.37.1|4.38.0-rc1) versions=("$2") ;;
    *) echo "Unsupported Lean version: $2" >&2; exit 64 ;;
esac
mkdir -- "$1"
feed="$(cd -- "$1" && pwd)"
cd "$(dirname "$0")/.."
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT

number() { sed -n 's:.*<Version>\(.*\)</Version>.*:\1:p' "src/$1/$1.csproj"; }
version="$(number Diesis.Kernel)"
if [[ -z "$version" || "$version" != "$(number Diesis.Cli)" ]]; then
    echo "The library and the command-line tool have different versions." >&2
    exit 1
fi

# The kernel of the command-line packages.
pids=()
for v in "${versions[@]}"; do
    dotnet pack src/Diesis.Kernel -c Release -p:LeanVersion="$v" -p:DiesisV5=true -warnaserror -o "$feed" \
        > "$tmp/$v.log" 2>&1 &
    pids+=("$!")
done
failed=0
for i in "${!versions[@]}"; do
    status=0
    wait "${pids[$i]}" || status=$?
    echo "== pack of Lean ${versions[$i]} (exit $status)"
    cat "$tmp/${versions[$i]}.log"
    if (( status != 0 )); then failed=1; fi
done
if (( failed )); then exit 1; fi

# Outside the repository, so that nothing of its build settings reaches the program. Only the
# feed just packed can satisfy the reference.
use() {
    local v="$1" id="Diesis.Kernel.Lean.$1" dir="$tmp/use-$1"
    if [[ "$v" == 4.36.0 ]]; then id=Diesis.Kernel; fi
    mkdir "$dir"
    cp global.json "$dir/"
    cat > "$dir/nuget.config" <<XML
<configuration>
  <config><add key="globalPackagesFolder" value="$dir/packages" /></config>
  <packageSources><clear /><add key="local" value="$feed" /></packageSources>
</configuration>
XML
    cat > "$dir/use.csproj" <<XML
<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <OutputType>Exe</OutputType>
    <TargetFramework>net11.0</TargetFramework>
    <Nullable>enable</Nullable>
    <TreatWarningsAsErrors>true</TreatWarningsAsErrors>
    <UseAppHost>false</UseAppHost>
  </PropertyGroup>
  <ItemGroup><PackageReference Include="$id" Version="[$version]" /></ItemGroup>
</Project>
XML
    cat > "$dir/Program.cs" <<'CS'
using System;
using System.Linq;
using Diesis.Kernel;

if (ProofChecker.LeanVersion != args[0]) throw new Exception($"The package is for Lean {ProofChecker.LeanVersion}.");
foreach (int threads in new[] { 1, 2 })
{
    CheckResult good = ProofChecker.Check(args[1], new CheckOptions { Names = ["t_none", "t_propext"], Threads = threads });
    if (good.Verdict != CheckVerdict.Accepted) throw new Exception($"{good.Verdict}: {good.Reason}");
    if (good.Declarations["t_none"] is not { Kind: DeclarationKind.Theorem, Axioms.Count: 0 }) throw new Exception("t_none");
    if (good.Declarations["t_propext"].Axioms.Single() is not { Name: "propext", IsStandard: true }) throw new Exception("t_propext");
    Console.WriteLine($"accepted on {threads}, t_none states {good.Declarations["t_none"].Statement}");
}
CheckResult bad = ProofChecker.Check(args[2]);
if (bad.Verdict != CheckVerdict.Rejected) throw new Exception($"{bad.Verdict}: {bad.Reason}");
Console.WriteLine($"rejected: {bad.Reason}");
CS
    dotnet build "$dir" -c Release -o "$dir/out"

    if [[ "$v" == 4.38.0-rc1 ]]; then
        gzip -dc tests/fixtures/profiles/438-gate-a.ndjson.gz > "$dir/good.ndjson"
    else
        cat "tests/fixtures/profiles/$v.json" > "$dir/good.ndjson"
        tail -n +2 tests/fixtures/gate/gate-a.ndjson >> "$dir/good.ndjson"
    fi
    { cat "$dir/good.ndjson"; echo '{'; } > "$dir/bad.ndjson"
    dotnet "$dir/out/use.dll" "$v" "$dir/good.ndjson" "$dir/bad.ndjson"
    dotnet publish "$dir" -c Release -o "$dir/published"
    dotnet "$dir/published/use.dll" "$v" "$dir/good.ndjson" "$dir/bad.ndjson"

    # What is behind the interface cannot be named.
    mkdir "$dir/inside"
    cp "$dir/global.json" "$dir/nuget.config" "$dir/use.csproj" "$dir/inside/"
    echo 'System.Console.WriteLine(typeof(Diesis.TypeChecker));' > "$dir/inside/Program.cs"
    if dotnet build "$dir/inside" -c Release -o "$dir/inside/out" > "$dir/inside.log" 2>&1; then
        echo "A program can name the kernel's own types." >&2
        return 1
    fi
    grep -Eq 'error CS0(234|246)' "$dir/inside.log"
}
pids=()
for v in "${versions[@]}"; do
    (set -e; use "$v") > "$tmp/use-$v.log" 2>&1 &
    pids+=("$!")
done
for i in "${!versions[@]}"; do
    status=0
    wait "${pids[$i]}" || status=$?
    echo "== a program that uses the package for Lean ${versions[$i]} (exit $status)"
    cat "$tmp/use-${versions[$i]}.log"
    if (( status != 0 )); then failed=1; fi
done
exit "$failed"
