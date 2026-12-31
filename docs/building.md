# Build from source

Requires the exact .NET SDK in `global.json`. Release builds normalize checkout paths.
Run `bash scripts/check-reproducible-build.sh` on Linux to compare the committed revision
in two clean clones and verify that one can use the other’s manifest.

```
dotnet build src/Diesis.Cli -c Release
dotnet test tests/Diesis.Tests -c Release
dotnet src/Diesis.Cli/bin/Release/net11.0/diesis.dll --check-export <file.ndjson>
dotnet src/Diesis.Cli/bin/Release/net11.0/diesis.dll --check-export <file.ndjson> --jobs 8
```

The default build targets **Lean 4.36.0** and also checks exports of 4.33.1, 4.34.0, 4.34.1
and 4.35.0 ([why](lean-versions.md#lean-4331-to-4350)). For **Lean 4.37.1**, use
`dotnet build src/Diesis.Cli -c Release -p:LeanVersion=4.37.1` and run
`dotnet artifacts/lean-4.37.1/bin/Diesis.Cli/release/diesis.dll --check-export <file.ndjson>`.
Use `4.37.0` or `4.38.0-rc1` in both places for the other profiles.
These builds have the kernel of the NuGet tools and of the Arena.
Each build has fixed kernel rules.
Use the matching toolchain's bundled `leanexport`. Unknown or mismatched toolchains
are declined. Only `--arena-export`, the command for the Lean Kernel Arena, makes exceptions for old files there.
See [Lean versions and releases](lean-versions.md) for exact pins and checks.

A file that a [second kernel](second.md) can finish in 10 seconds is checked twice: by the fast kernel, and by this one, which shares no code with it. Only what both
say is a verdict. A line `SECOND` in the output says whether that happened. `--second 60s` gives it more time and `--second all` as much as it needs.

Lean 4.38.0-rc1 uses `lean4export` format 3.2.0. Earlier profiles use 3.1.0.

The [exit codes](commands.md#exit-codes) are the same for every build.
