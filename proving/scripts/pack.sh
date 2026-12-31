#!/usr/bin/env bash
# Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
# SPDX-License-Identifier: Apache-2.0
#
# Packs the library for test projects and runs the example with the packages alone. Then makes a diesis for all versions of Lean that
# has the framework's commands too, installs it and asks it for a model.
#
#   bash proving/scripts/pack.sh fresh-directory
set -euo pipefail
if (( $# != 1 )); then sed -n '5,8p' "$0" >&2; exit 64; fi
mkdir -- "$1"
feed="$(cd -- "$1" && pwd)"
cd "$(dirname "$0")/.."
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
kernels=(4.36.0 4.37.0 4.37.1 4.38.0-rc1)

# The package of the framework asks for the one of the kernel by its own version, and the tool carries both.
number() { sed -n 's:.*<Version>\(.*\)</Version>.*:\1:p' "$1"; }
version="$(number Diesis.Proving/Diesis.Proving.csproj)"
for project in Diesis.Kernel Diesis.Cli Diesis.Tool; do
    if [[ -z "$version" || "$version" != "$(number "../src/$project/$project.csproj")" ]]; then
        echo "Diesis.Proving and $project have different versions." >&2
        exit 1
    fi
done

# Each version of Lean has its own output and intermediate directories, so they can be built together.
pack_for() {
    local v="$1" output="../artifacts/lean-$1/bin/Diesis.Proving/release" project
    if [[ $v == 4.36.0 ]]; then output=Diesis.Proving/bin/Release/net11.0; fi
    dotnet build Diesis.Proving -c Release -p:LeanVersion="$v" -warnaserror --nologo -v:q
    mkdir -p "$tmp/kernels/$v"
    cp "$output"/diesis.{dll,pdb} "$output"/Diesis.*.{dll,pdb} "$tmp/kernels/$v/"
    for project in ../src/Diesis.Kernel Diesis.Proving; do
        dotnet pack "$project" -c Release -p:LeanVersion="$v" -warnaserror -o "$feed" --nologo -v:q
    done
}
pids=()
for v in "${kernels[@]}"; do
    (set -e; pack_for "$v") > "$tmp/$v.log" 2>&1 &
    pids+=("$!")
done
failed=0
for i in "${!kernels[@]}"; do
    status=0
    wait "${pids[$i]}" || status=$?
    echo "== packages for Lean ${kernels[$i]} (exit $status)"
    cat "$tmp/${kernels[$i]}.log"
    if (( status != 0 )); then failed=1; fi
done
if (( failed )); then exit 1; fi
dotnet pack ../src/Diesis.Tool -c Release -p:KernelsFolder="$tmp/kernels" -p:KernelProgram=Diesis.Proving -warnaserror -o "$feed" --nologo -v:q

# Outside the repository, so that nothing of its build settings reaches the example.
mkdir "$tmp/example"
for library in Diesis.Proving/Dotnet*.lean; do
    for folder in example/*.Tests/Proofs; do cmp "$library" "$folder/${library##*/}"; done
done
tar -C example --exclude=bin --exclude=obj --exclude=.lake -c . | tar -x -C "$tmp/example"
cp ../global.json "$tmp/example/"
for project in "$tmp"/example/*.Tests/*.csproj; do
    sed -i '/Not needed beside the package/d; /Diesis.Proving.targets/d' "$project"
    sed -i "s|<ProjectReference Include=\".*Diesis.Proving.csproj\" />|<PackageReference Include=\"Diesis.Proving\" Version=\"[$version]\" />|" "$project"
    grep -q '<PackageReference Include="Diesis.Proving" Version' "$project"
done
cat > "$tmp/example/nuget.config" <<XML
<configuration>
  <config><add key="globalPackagesFolder" value="$tmp/packages" /></config>
  <packageSources><clear /><add key="local" value="$feed" /><add key="public" value="https://api.nuget.org/v3/index.json" /></packageSources>
  <packageSourceMapping>
    <packageSource key="local"><package pattern="Diesis.*" /></packageSource>
    <packageSource key="public"><package pattern="*" /></packageSource>
  </packageSourceMapping>
</configuration>
XML
# This variable is stronger than the file above. Where it is set to a folder that other projects use, the packages would stay behind there, and the next run would test the old ones.
export NUGET_PACKAGES="$tmp/packages"
dotnet restore "$tmp/example/Shop.Tests" --nologo
dotnet restore "$tmp/example/Calendar.Tests" --nologo
if [[ ! -d "$tmp/packages/diesis.proving/$version" ]]; then echo "The example did not take the package from its own folder." >&2; exit 1; fi

# Code that does the same in another way: the old test passes, and the run says that nothing is proved. On a build server it fails.
cp -r "$tmp/example" "$tmp/changed"
sed -i 's/price > highest/price >= highest/' "$tmp/changed/Shop/Pricing.cs"
if cmp -s "$tmp/example/Shop/Pricing.cs" "$tmp/changed/Shop/Pricing.cs"; then echo "Pricing.cs is as before." >&2; exit 1; fi
cp -r "$tmp/changed" "$tmp/required"

# The same with the runner in which the test program runs itself.
cp -r "$tmp/changed" "$tmp/platform"
# What was restored for the other test packages would say that this project does not have the runner.
rm -r "$tmp"/platform/*/obj
sed -i '0,/{/s//{ "test": { "runner": "Microsoft.Testing.Platform" },/' "$tmp/platform/global.json"
sed -i 's:"xunit" Version="[^"]*":"xunit.v3" Version="4.0.4":; /Microsoft.NET.Test.Sdk/d; /xunit.runner.visualstudio/d; s:<IsPackable>:<OutputType>Exe</OutputType>&:' "$tmp/platform/Shop.Tests/Shop.Tests.csproj"
# A second test project with an old C# that sees the internal types of the first one. Both have the file with the warning in them.
sed -i 's:</Project>:<ItemGroup><InternalsVisibleTo Include="Old.Tests" /></ItemGroup></Project>:' "$tmp/platform/Shop.Tests/Shop.Tests.csproj"
mkdir "$tmp/platform/Old.Tests"
cat > "$tmp/platform/Old.Tests/Old.Tests.csproj" <<XML
<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup><TargetFramework>net11.0</TargetFramework><OutputType>Exe</OutputType><LangVersion>7.3</LangVersion><TreatWarningsAsErrors>true</TreatWarningsAsErrors></PropertyGroup>
  <ItemGroup><PackageReference Include="xunit.v3" Version="4.0.4" /><ProjectReference Include="../Shop.Tests/Shop.Tests.csproj" /></ItemGroup>
</Project>
XML
echo 'public class OldTests { [Xunit.Fact] public void One() { Xunit.Assert.Equal(1, 1); } }' > "$tmp/platform/Old.Tests/OldTests.cs"

# The same proofs in a test project for .NET 10. That of the calendar is about the code of .NET 11.
cp -r "$tmp/example" "$tmp/older"
rm -r "$tmp/older/Calendar.Tests"
rm -r "$tmp"/older/*/obj
sed -i 's:<TargetFramework>net11.0</TargetFramework>:<TargetFramework>net10.0</TargetFramework>:' "$tmp"/older/*/*.csproj

proved() {
    CI=true dotnet test "$tmp/example/Shop.Tests" -c Release --nologo | tee "$tmp/proved.txt"
    if grep 'NOT PROVED' "$tmp/proved.txt"; then return 1; fi
}
older() {
    CI=true dotnet test "$tmp/older/Shop.Tests" -c Release --nologo | tee "$tmp/older.txt"
    if grep 'NOT PROVED' "$tmp/older.txt"; then return 1; fi
    grep -q 'Passed!.*(net10.0)' "$tmp/older.txt"
}
calendar() {
    CI=true dotnet test "$tmp/example/Calendar.Tests" -c Release --nologo
}
changed() {
    CI= dotnet test "$tmp/changed/Shop.Tests" -c Release --nologo | tee "$tmp/changed.txt"
    grep -q 'warning DIESIS001: NOT PROVED: Shop.clamp' "$tmp/changed.txt"
}
platform() {
    local other="$tmp/platform/Shop.Tests/bin/Release/net11.0/diesis-not-proved/other.txt"
    dotnet build "$tmp/platform/Old.Tests" -c Release --nologo -v:q
    # A note of another run that is not over yet is neither shown nor deleted.
    mkdir -p "$(dirname "$other")"
    echo 'NOT PROVED: Something of another run' > "$other"
    (cd "$tmp/platform" && CI= dotnet test --project Shop.Tests -c Release) | tee "$tmp/platform.txt"
    grep -q 'warning DIESIS001: NOT PROVED: Shop.clamp' "$tmp/platform.txt"
    if grep 'of another run' "$tmp/platform.txt"; then return 1; fi
    [[ -f "$other" ]]
}
required() {
    if CI=true dotnet test "$tmp/required/Shop.Tests" -c Release --nologo > "$tmp/required.txt"; then echo "A build server took the old test for a proof." >&2; return 1; fi
    grep 'The old test was not run in its place, because this is a build server' "$tmp/required.txt"
}
tool() {
    dotnet tool install Diesis --source "$feed" --tool-path "$tmp/bin" --no-http-cache
    dotnet build "$tmp/shop" -c Release -o "$tmp/shop/out" --nologo -v:q
    "$tmp/bin/diesis" --model "$tmp/shop/out/Shop.dll" Shop.Pricing | grep -q '^def Compiled.Shop.Pricing'
    "$tmp/bin/diesis" --claims "$tmp/example/Shop.Tests/Proofs/proofs.ndjson.gz" | grep -q 'CodeClaim'
    for v in 4.37.1 4.38.0-rc1; do
        gzip -dc "fixtures/library-$v.ndjson.gz" > "$tmp/$v.ndjson"
        "$tmp/bin/diesis" --check-export "$tmp/$v.ndjson" > /dev/null
    done
}
page() {
    if command -v lake > /dev/null; then bash scripts/first-proof.sh "$feed" "$tmp/first-proof-$1" "$1"; else echo "scripts/first-proof.sh was not run: there is no Lean here."; fi
}
cp -r "$tmp/example/Shop" "$tmp/shop"
# They share nothing but the packages, which are there already.
pids=()
checks=(proved older calendar changed platform required tool "page net10.0" "page net11.0")
for check in "${checks[@]}"; do
    (set -e; $check) > "$tmp/$check.log" 2>&1 &
    pids+=("$!")
done
for i in "${!checks[@]}"; do
    status=0
    wait "${pids[$i]}" || status=$?
    echo "== ${checks[$i]} (exit $status)"
    cat "$tmp/${checks[$i]}.log"
    if (( status != 0 )); then failed=1; fi
done
if (( failed )); then exit 1; fi
ls -l "$feed"
