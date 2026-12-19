#!/usr/bin/env bash
# Linux x64, .NET 11, cc and Valgrind with Cachegrind client requests.
# Pass separate Release output directories containing diesis.dll.
set -euo pipefail
if [[ $# != 3 ]]; then
    echo "Usage: $0 export.ndjson control-directory candidate-directory" >&2
    exit 2
fi
input=$(realpath "$1")
control=$(realpath "$2")
candidate=$(realpath "$3")
cd "$(git rev-parse --show-toplevel)"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
dotnet_bin=$(readlink -f "$(command -v dotnet)")

# Keep the instrumentation outside the checker. Each process loads just one
# build. Its first check warms the JIT and its second check is measured.
cat > "$tmp/meter.c" <<'C'
#include <valgrind/cachegrind.h>
void start_measure(void) { CACHEGRIND_START_INSTRUMENTATION; }
void stop_measure(void) { CACHEGRIND_STOP_INSTRUMENTATION; }
C
cc -shared -fPIC "$tmp/meter.c" -o "$tmp/libmeterprobe.so"
cat > "$tmp/Meter.csproj" <<'XML'
<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <OutputType>Exe</OutputType>
    <TargetFramework>net11.0</TargetFramework>
    <ImplicitUsings>enable</ImplicitUsings>
  </PropertyGroup>
  <ItemGroup>
    <Reference Include="diesis"><HintPath>control/diesis.dll</HintPath></Reference>
    <Reference Include="Diesis.Core"><HintPath>control/Diesis.Core.dll</HintPath></Reference>
    <Reference Include="Diesis.Load"><HintPath>control/Diesis.Load.dll</HintPath></Reference>
    <Reference Include="Diesis.Ref"><HintPath>control/Diesis.Ref.dll</HintPath></Reference>
  </ItemGroup>
</Project>
XML
cat > "$tmp/Program.cs" <<'CS'
using System.Runtime.InteropServices;
using Diesis.Cli;

static class Meter
{
    [DllImport("meterprobe")] static extern void start_measure();
    [DllImport("meterprobe")] static extern void stop_measure();
    static int Main(string[] args)
    {
        int first = CheckExport.Run(args[0], 10, jobs: 1);
        if (first != 0) return first;
        GC.Collect();
        GC.WaitForPendingFinalizers();
        GC.Collect();
        start_measure();
        int second = CheckExport.Run(args[0], 10, jobs: 1);
        stop_measure();
        return second;
    }
}
CS
mkdir "$tmp/control" "$tmp/candidate"
cp "$control"/*.dll "$tmp/control/"
cp "$candidate"/*.dll "$tmp/candidate/"
dotnet build "$tmp/Meter.csproj" -c Release --disable-build-servers -warnaserror

for arm in control candidate; do
    dir="$tmp/$arm"
    cp "$tmp/bin/Release/net11.0/"Meter{.dll,.deps.json} "$tmp/libmeterprobe.so" "$dir/"
    cp "${!arm}/diesis.runtimeconfig.json" "$dir/Meter.runtimeconfig.json"
    (
        cd "$dir"
        export DOTNET_TieredCompilation=0 DOTNET_GCRegionRange=0x400000000
        "${VALGRIND:-valgrind}" --tool=cachegrind --instr-at-start=no --smc-check=all \
            --aspace-minaddr=0x100000000 --cachegrind-out-file=count \
            "$dotnet_bin" Meter.dll "$input" >stdout || { tail -30 stdout >&2; exit 1; }
        grep -E '^(Checked |Assumed |Failed |Budget |VERDICT )' stdout >report
        [[ $(grep -c '^VERDICT .*accepted' report) == 2 ]]
        awk '/^summary:/ { print $2 }' count >instructions
        [[ $(cat instructions) =~ ^[1-9][0-9]*$ ]]
    )
done
diff -u "$tmp/control/report" "$tmp/candidate/report"
cat "$tmp/control/report"
awk 'NR == 1 { base = $1 } NR == 2 {
    printf "Warm guest instructions: %.0f -> %.0f (%+.3f%%)\n", base, $1, 100 * ($1/base - 1)
}' "$tmp/control/instructions" "$tmp/candidate/instructions"
