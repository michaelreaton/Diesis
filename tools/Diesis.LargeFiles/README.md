# Wrong declarations inside of a large file

The tests that a checker has to reject are small, and the files that it is fast on are large. This program puts the one
into the other: a small wrong export goes into a large right one, and the checker is asked about the whole.

```bash
dotnet run -c Release --project tools/Diesis.LargeFiles -- --copies 50 --of SMALL.ndjson --to LARGE.ndjson
dotnet run -c Release --project tools/Diesis.LargeFiles -- --run 'bash scripts/arena-check.sh "$IN"' --large LARGE.ndjson --workers 2 TESTS
```

`TESTS` are exports that have to be rejected, or the list that `scripts/arena-tests.py DATA sync` writes (`current.json`).
`--run` is any command: exit status 0 means accepted and 1 rejected. So it can be another checker.

Each test goes in at the beginning, in the middle and at the end. Beside it, at the same place, goes the longest part of
the same file that is right. The checker has to reject the one and to accept the other. Without the second, a file that this
program had damaged would look like a test that was passed.

The exit status is 0 if all answers were so, 1 if something wrong was accepted, 2 if there was another answer somewhere,
and 64 for a wrong command. `--report FILE` keeps a line for each run, and a run that it has is not made again.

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

`--copies` writes a large file in which the first two do not happen: many copies of a small export, each below a name of its
own, without literals, quotients, axioms and markers such as `outParam`.

Which files were tried with a release, and what came out, is in [docs/arena.md](../../docs/arena.md).
