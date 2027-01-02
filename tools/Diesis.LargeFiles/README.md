# Wrong declarations inside of a large file

The tests that a checker has to reject are small, and the files that it is fast on are large. This program puts the one
into the other: a small wrong export goes into a large right one, and the checker is asked about the whole.

```bash
dotnet run -c Release --project tools/Diesis.LargeFiles -- --copies 50 --of SMALL.ndjson --to LARGE.ndjson
dotnet run -c Release --project tools/Diesis.LargeFiles -- --run 'bash scripts/arena-check.sh "$IN"' --large LARGE.ndjson --workers 2 TESTS
```

`TESTS` are exports that have to be rejected, or the list that `scripts/arena-tests.py DATA sync` writes (`current.json`).
`--run` is any command: exit status 0 means accepted and 1 rejected. So it can be another checker.

Each test goes in at the beginning, in the middle and at the end. Beside it, at the same place, goes a part of the same file
that is right: as many of its lines as the checker accepts alone, as far as a search for the first wrong line finds them. More
lines may be right than it finds. The checker has to reject the one and to accept the other. Without the second, a file that this
program had damaged would look like a test that was passed.

| Exit status | |
|---|---|
| 0 | At each place each test was rejected, and its right part accepted |
| 1 | Something wrong was accepted, even if the same text was rejected another time |
| 2 | Anything else is missing or not as it has to be. So it is if nothing could be put in |
| 64 | The command is not understood |

## What is asked is one build

`--report FILE` writes what was asked and what came out: the contents of everything as SHA-256, how many terms the large file has without
what was put in, each answer, and for each test that was not put in the reason. Names are not enough for that, because what they stand for
can change. So a report needs `--programs`, which names all files and folders that the command runs or reads, with .NET if it needs that:

```bash
dotnet run -c Release --project tools/Diesis.LargeFiles -- --run 'bash scripts/arena-check.sh "$IN"' --programs arena-bin --programs scripts \
    --large LARGE.ndjson --report REPORT.json TESTS
```

- These files are copied once, the copy may not be written, and the command runs in it. So a build or a change that comes later does not
  reach the checker. At the end the copy has to be what it was. A command that names the folder of `--in` is refused, because it would run
  the original.
- The command gets `PATH`, `HOME`, the variables that say where temporary files go, and `IN`. What else it needs of the environment has to
  be in the command, which is in the report.
- If the large file is another one at the end, or at any time in between, this ends with 2. Each test is read once.
- A report comes from one call and is written at its end, as a new file. Nothing is taken over from an earlier one.

It does not see everything. A checker that takes the protection away from its own copy, changes itself and changes itself back looks the same.
So do programs outside of `--programs`, such as the shell and what it finds in `PATH`, and files below `HOME`. This is about mistakes. It does not hold off a checker that
wants to deceive.

## How a file is put in

- In an export every name, level and term has a number, the next one each time. What comes in gets the numbers at its place, and
  everything behind it is moved up. The program knows the keys of the format and nothing else of it, and shares no code with the
  readers of Diesis. A line that is no record goes in as it is.
- "The beginning" is right behind the first line, or behind the last declaration that the small file shares with the large one.
- A declaration that the large file has too, word for word, is left out. One of the same name that says something else
  gets ` (small)` behind its name.

## What cannot be put in

The program says which tests these are, and why:

- One with a declaration of its own for a name that kernels know, such as `Nat`, if the large file has another one.
- One that lacks something, such as a constant or `Nat` for a literal, if the large file has it. There it would no longer be lacking.
- One whose fault is in the first line. The large file has its own.
- One that the checker declines, also without the large file.
- One that shares its last declarations with the end of the large file, so that there are no three places for it.

`--copies` writes a large file in which the first two do not happen: many copies of a small export, each below a name of its
own, without literals, quotients, axioms and markers such as `outParam`.

Which files were tried with a release, and what came out, is in [docs/arena.md](../../docs/arena.md).
