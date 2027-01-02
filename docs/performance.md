# Speed, against Lean's own kernel

## Checking again after an edit

`diesis --changed` on Lean 4.38.0-rc1 exports, 23 December 2026, native build, eight workers on
one socket. Instructions are for the whole process in user mode. Times are medians of three
runs, and of four for the first run on Mathlib. On Mathlib the plain check and the edits took turns. The machine
was loaded by other work, so the times differ by up to a half between runs, and the counts by 1%.

Mathlib, 820,355 declarations, 6.7 GB:

| Run | Affected | Instructions | Time | Peak memory |
| --- | ---: | ---: | ---: | ---: |
| `--check-export` | | 139.4 billion | 41.1 s | 6.7 GB |
| First run | | 390.4 billion | 40.9 s | 7.1 GB |
| Nothing changed | 0 | 72.3 billion | 2.3 s | 0.05 GB |
| Another proof near the end | 0 | 76.7 billion | 3.8 s | 0.25 GB |
| Another proof in the middle | 15 | 185.1 billion | 12.0 s | 3.0 GB |
| A wrong proof there (rejected) | 15 | 181.3 billion | 13.8 s | 2.9 GB |
| The same with `--check-export` (one run) | | 182.8 billion | 114.0 s | 10.6 GB |
| `MeasureTheory.Measure.restrict` | 14,585 | 493.3 billion | 49.1 s | 10.5 GB |
| `Set.image`: all is checked | 208,537 | 475.4 billion | 59.4 s | 9.8 GB |

`Init`, 68,493 declarations, 0.4 GB, and the first 100,000 declarations of a Mathlib export:

| Run | `Init` instructions | Time | 100,000: instructions | Time |
| --- | ---: | ---: | ---: | ---: |
| `--check-export` | 8.3 billion | 3.2 s | 16.2 billion | 6.6 s |
| First run | 23.1 billion | 6.2 s | 44.7 billion | 7.9 s |
| Nothing changed | 4.5 billion | 0.3 s | 8.5 billion | 0.3 s |
| Another proof near the end | 5.0 billion | 0.8 s | 23.0 billion | 1.7 s |
| Another proof in the middle | 11.0 billion | 1.0 s | 46.3 billion | 8.5 s |
| A wrong proof there (rejected) | 10.7 billion | 1.1 s | 60.3 billion | 23.4 s |
| The same with `--check-export` | 11.0 billion | 7.7 s | 23.7 billion | 17.6 s |
| `List.map`: all is checked | 28.9 billion | 4.3 s | 56.1 billion | 10.4 s |

The proof in the middle of the 100,000 has 314 others that rest on it, and with what they need that is
more than half of all terms. So everything is checked there, for the wrong proof too, and both runs are slower than a plain check.

**Where it goes.** The digests of the file are 72 billion instructions for Mathlib, on a processor
without instructions for SHA-256. That is all an unchanged export costs. The rest of the
instructions of an edit in the middle are nearly all spent on reading and comparing the half of the file behind it. The
check itself took about 1 s there, and 0.1 s near the end. For `Measure.restrict` about half of the time is the comparison
and the copying, and half is the check of 16,000 declarations over 128,000 that are taken over. A first run
on Mathlib spends 7 to 11 s on the record after its check.

**What it costs a plain check.** Nothing. On one worker the median counts of 1.7.0 and of this
build are 7.327 and 7.324 billion on `Init` and 13.209 and 13.210 billion on the 100,000. On Mathlib with
eight workers they are 139.07 and 138.91 billion.

**Against a manifest.** `--manifest` leaves out unchanged declarations too, but computes the fingerprint of
each. On `Init` that takes 75.6 billion instructions and 30 s when nothing changed.

All 505 tests of the current Arena run give the expected outcome with the native build, the .NET build, and
the .NET build with every round handed out from its start. The default test suite has 4,141 tests and the V5
suite for Lean 4.38.0-rc1 has 5,557. All pass.

## Changes for 2.2.0

Counts of whole runs of the native programs over Mathlib (Lean 4.38.0-rc1) in user mode, as they are published, with the compiler
profile of each version.

| Run | 2.1.0 | 2.2.0 | Reduction |
| --- | ---: | ---: | ---: |
| Mathlib, one worker | 87.24 billion | 81.80 billion | 6.2% |
| Mathlib, eight workers, mean of three | 83.23 billion | 77.67 billion | 6.7% |
| First 100,000 declarations, one worker | 9.21 billion | 8.67 billion | 5.9% |
| `Init`, one worker | 5.17 billion | 4.89 billion | 5.4% |

Times were taken on the machine named under 2.1.0, on eight of its cores, while the others were busy with other work. The versions took turns.

| Run, eight workers | Pairs | 2.1.0, median | 2.2.0, median | 2.2.0 was faster in |
| --- | ---: | ---: | ---: | ---: |
| Mathlib | 8 | 40.3 s | 32.3 s | 6 of 8 |
| Init | 8 | 1.89 s | 1.72 s | 7 of 8 |
| First 100,000 declarations | 8 | 11.6 s | 9.7 s | 4 of 8 |

So 2.2.0 was faster in most pairs over Mathlib and `Init`. How much faster it is these runs cannot tell. The machine was much busier than for 2.1.0: runs of one
version over Mathlib took between 26 and 48 seconds, and those over the first 100,000 declarations between 2.5 and 30. The latter say nothing about either version.

2.1.1 has the kernel of 2.1.0. No rule for reusing a result was added, and no comparison is left out.

**Less work for each step.** The plans that the kernel makes of terms, the stores of values and the reader do less each time they are asked. The largest of
two universe levels is put together from parts that are in order already, and the last 512 of them are kept. The text of a literal, which can be
megabytes long, is hashed once and not in each of three tables. Large numbers are added and subtracted in blocks where words are full or empty.

**Terms get their names with fewer instructions.** The reader gives the copies of a term one name. Applications, most of all terms, have a part of the
table to themselves now, so nobody has to ask what kind of term stands at a place.

**What the compiler copies into callers.** The marks of more than sixty methods that ask for this or forbid it were changed, each chosen by the exact number
of instructions of a native build and by the size of its machine code. More than half of the gain of the last twenty is one call in the loop that reads terms.

**A shortcut that was wrong, and never released.** One of these changes read the variables of a function from a set that does not always name all of them, and
a file with a false proof was accepted. A model of another maker found it when it read the changes. It is repaired, and `VariablesFromFarAwayTests` fails
without the repair.

## Changes for 2.1.0

Counts of whole runs of the native programs over Mathlib (Lean 4.38.0-rc1) in user mode, as they are published, with the compiler
profile of each version.

| Run | 2.0.0 | 2.1.0 | Reduction |
| --- | ---: | ---: | ---: |
| Mathlib, one worker | 90.84 billion | 88.14 billion | 3.0% |
| Mathlib, eight workers, mean of three | 86.54 billion | 83.35 billion | 3.7% |
| First 100,000 declarations, one worker | 9.58 billion | 9.21 billion | 3.9% |
| Init, one worker | 5.38 billion | 5.17 billion | 3.9% |

Times were taken on eight cores of a machine with two Xeon Gold 6130 (2.10 GHz). The other cores were busy with other work, and the versions took turns.

| Run, eight workers | Pairs | 2.0.0, median | 2.1.0, median | 2.1.0 was faster in |
| --- | ---: | ---: | ---: | ---: |
| Mathlib | 8 | 31.3 s | 26.8 s | 6 of 8 |
| Init | 6 | 1.33 s | 1.32 s | 4 of 6 |
| First 100,000 declarations | 6 | 2.21 s | 2.21 s | 3 of 6 |

So 2.1.0 is not slower. How much faster it is on Mathlib these runs cannot tell: single runs took between 24.6 and 38.4 seconds, while the
rest of the machine was busy. Processor time outside the operating system fell by about 1%.

The kernel does the same steps in the same order as before. No rule for reusing a result was added, and no comparison is left out.

**Tables are read with fewer instructions.** Values, closures, environments and most other records stand in long arrays and are named by their
place. .NET compares each place with the length of the array before it reads. The kernel gives out these places itself, no file contains one, and
a table is made longer before the next place is given out, so the comparison never fails. It is left out in the parts that run most, by a few small functions in one file. Checks of numbers that do come from
a file are all still there. For the release, a build that compares every such address with the length of its array checked Mathlib, `Init`, the
first 100,000 declarations and the small files of the Arena, and passed the whole test suite. It found no wrong place. The other savings
of this kind are smaller: a record is addressed anew for each word in place of a kept reference, places are kept in one width, and the kind of a value has a byte of its own.

**Numbers of loaded terms take half the room.** While a file is read, each term gets a number that its copies share. A term takes three words in the table
of terms, and the table of numbers had three as well, of which two were never used. It now has three half words, and the number stands in the
first two. The peak memory on Mathlib with eight workers falls from 9.55 to 8.91 GiB, and with one worker from 5.36 to 4.73 GiB.

## Changes for 2.0.0

Counts of whole runs of the native programs over Mathlib (Lean 4.38.0-rc1) in user mode, as they are published, with the compiler
profile of each version.

| Run | 1.7.4 | 2.0.0 | Reduction |
| --- | ---: | ---: | ---: |
| Mathlib, one worker | 111.68 billion | 90.76 billion | 18.7% |
| Mathlib, eight workers, mean of three | 107.04 billion | 86.44 billion | 19.2% |
| First 100,000 declarations, one worker | 11.64 billion | 9.58 billion | 17.7% |
| `Init`, one worker | 6.51 billion | 5.38 billion | 17.4% |

In time, with eight workers, medians. The programs took turns on Mathlib and `Init`, and ran at the same moment on the 100,000 declarations, each on eight threads of one processor:

| Run | Pairs | Time | CPU time | Peak memory |
| --- | ---: | ---: | ---: | ---: |
| Mathlib | 4 | 22.8 to 17.0 s | 82.6 to 83.0 s | 8.54 to 9.52 GiB |
| First 100,000 declarations | 6 | 2.70 to 2.11 s | 12.6 to 10.0 s | 2.13 to 2.50 GiB |
| `Init` | 6 | 1.52 to 1.20 s | 6.8 to 5.6 s | 1.63 to 2.13 GiB |

2.0.0 was faster in all of these pairs. The machine had other work, so the times say more about the order than about the size of the gain. **Where it was slower:** in four earlier pairs on Mathlib,
when other programs filled the machine, 2.0.0 took 24% longer in the median. The likely reason is that the system then has few free blocks of 2 MB and spends time making them.
With 2.0.0 the system part of the CPU time rose from 9 to 25 s on Mathlib even in the pairs above, and the program's own part fell from 73 to 57 s.

The run with one worker gives the same count each time. With eight the three counts lie within 2.1% of each other for 1.7.4 and within 0.1% for 2.0.0.
The paragraphs below give what each change saved when it was made, most of them with one worker. They were measured against different versions, so
they do not add up to the table. "In turns" means that the workers take turns in a fixed order, so that a repeat with eight gives the same count.

**Names of bound variables, 1.8%.** The kernel gives the copies of a term one number, so that work on one
serves the others. Terms read from a file were copies only if the names written at their binders agreed too.
No rule reads such a name, and terms the kernel builds itself never had it as part of their identity. It is
no longer compared, and everything else still is. In 57 pairs of whole runs with eight workers, both builds at the same
moment, this took 1.5% less time, with a 95% interval of 0.5 to 2.5%, and the peak memory was 0.14% lower.

**Names for terms with far variables, 0.69%.** The reader gives the copies of a term one name, so that work on one serves the
others. Terms that read a variable past the 30th had none and were described anew whenever they were met. They now get their name
while the file is read, by the same rule, after comparing every part exactly. In 46 pairs of runs the processor time was 1.2% lower,
with a 95% interval of 0.1 to 2.4%. The wall time was 1.1% lower, but its interval, from 1.2% higher to 3.3% lower, includes no change.
The peak memory was 0.25% lower. Small files gain nothing: the 480 test inputs together take 0.3% more instructions.

**Places that need no note, 1.1%.** With every answer it kept, the kernel noted the latest constant that was read for it, and
compared that at each reuse with what the declaration at hand may see. In file order the comparison never fails, and when a
session goes back it has been found before that every declaration names earlier constants only. Both are proved for a model
([`proofs/reuse`](../proofs/reuse)). So the note is gone, and one condition at the start of a check takes its place. The kernel with the
notes is still built for the tests, where it compares them at each reuse. In 72 pairs of runs with eight workers the processor time was 0.9%
lower, with a 95% interval of 0.0 to 1.7%. No change of the wall time could be shown, and the peak memory was the same.

**Variables of a term in its own node, 1.4%.** Which loose variables a term reads was kept in two places: the first eleven in the
flags of its node, the first 31 in a list beside the nodes, and any later ones as one bit. A node now has a word for the first 63 and one
bit for the rest, so the reader writes a term in two steps where it took five, and the kernel reads one place. Few terms reach
past the 63rd variable: those that need the longer way when copies get their name are far fewer. The name takes four bytes where
name and list took eight, and a node has 24 where it had 20, so a term takes as much memory as before. One thread names the terms where there were two.
Time was not measured.

**Questions before a comparison, 0.46%.** Before two values are compared in full, cheap questions can settle the answer:
whether the pair failed before, whether two chains of projections meet, whether the arguments are of different families.
Each question was left out in turn and the run counted. Nearly all of them save far more than they cost: without the memory of failed
pairs a run is 9.6% dearer, without the chains 4.0%. So they stay, and are asked more cheaply. The largest part, 0.22%, is that the
constant a definition applies below its binders is now kept with the definition, not looked up at each question. Small
literals are read in place. None of this adds a way to answer "equal". In 61 pairs of runs on a busy machine
no difference in time could be shown: the mean was 0.7% slower, with a 95% interval from 2.2% slower to 0.7% faster.
The peak memory was the same.

**Types that nobody reads, 0.45%.** When the constant part of an application, `f a` in `fun x => f a x`, is checked once
for all its uses, only the values of its arguments are wanted afterwards. Its type was built all the same and is now left out.
A closed function that stands as an argument is checked straight against its domain when it is met first, as open ones
were already. Every argument is still compared with its domain. In 100 pairs of runs on a loaded machine the time was the same within
an error of 0.75%, and the peak memory rose from 8.94 to 8.96 GB. A count of all values says that little of this kind is left: 10.2% of
them are never used on Mathlib, but only 1.1% of the instructions run for those alone.

**Facts kept with constants, 0.32%.** Whether an application of a constant can be a proof, and which of its arguments are proofs, follow
from its type alone. Both were kept in tables of each worker, where another constant could push them out, and are now kept with the
constant. The values for level parameters are found by the names of the parameters, so constants with the same names share them, and
the check that every level is declared takes two shorter ways. Every answer is the one given before. In 16 pairs of runs on a busy
machine neither time nor memory changed measurably.

**Parameters nobody reads, 0.30%.** `a ≤ b` is `LE.le α inst a b`, and `LE.le` only reads `inst`. The type `α`, often one full of
instances, is no longer compared when both calls can be unfolded.

**Different types seen sooner, 0.04%.** When two calls of one function have different inductive types at the same place, as
`Nat` and `Fin n`, their arguments cannot all agree. This was seen for types with arguments and is now seen for those without too.
Unfolding still decides whether the calls are equal.

**Larger tables and shorter ways, 0.27%.** Seven tables that keep values for later were nearly full on long files and are two to four
times as large. That takes about 12 MB more for each worker. A copied function that reads up to 64 variables now shares the value of the
first one, as those with up to 31 did. A pattern made for the type of one argument serves every other argument of that type from its
first use, and a motive applied to several arguments is reduced at once, as one with a single argument was. The comparison that decides
stays the same in each case. With eight workers in turns it is 0.18%, the mean over five lengths of turn.

**Wrappers and small steps, 0.09%.** A domain such as `optParam α v` is compared as `α` at once where Lean unfolds the wrapper first,
which holds when the wrapper is an abbreviation and the other type is not. The rest is shorter code for the same steps.

**A repair, +0.004%.** If a declaration given in code brings a recursor that takes data out of a proof, every argument is
compared from then on, as Lean does ([design.md](design.md)). No export of Lean 4.38 has one, so there it costs one test for each declaration.

**Questions in their cheapest order, 1.07%.** A shortcut asks several questions before it applies. How often each combination of answers
occurs was recorded over all of Mathlib, and the cheapest order was calculated from that. Eleven places now
ask in that order. Prices do not know how a processor's registers are used: four
orders that should have been cheaper were dearer when counted, and were left out. The larger part comes from fewer questions for the
same answers: one field now says at once whether a kept link may be used, and one bound says whether a constant may be read. Values are
kept without the 1 that marked them as known. The number of levels of a constant is no longer counted during a check, because the check
of the term has counted it; questions from outside, whose terms nobody checked, still count it. With eight workers in turns it is 0.98%.
The repair below now costs 0.005%. Time was not measured.

**Shorter table reads, 0.38%.** The machine code of the busiest functions was compared with the shortest code found for the same
work, and the source written so that the compiler gets there. An index is complete before the address of an entry is formed
(`Table.At`), places in tables of sixteen-byte entries are kept doubled (`Table.AtDoubled`), and some loops count down to zero. No
bounds test was removed. With eight workers in turns it is 0.37%. Time was not measured.

**Rare cases apart and larger tables, 0.46%.** Twenty busy functions kept registers for cases that hardly ever occur. Those cases are now
functions of their own, and an application whose value is asked for is made without a search for level parameters it cannot have. Fifteen
tables of a long session are four times as large, which takes about 21 MB more for each worker (computed from the sizes of the
entries). Six more tables would have saved another 0.03%, or 0.07% with eight workers, for 53 MB each, and stay as they were. With eight
workers in turns the whole is 0.48%. Time was not measured.

**Fewer values kept over rare calls, 0.39%.** A function that calls another has to save what it needs afterwards. The entry for an
application under binders is now found from one word, which holds the name of the term and its variables, and only the name is kept.
Compiling a plan and comparing two values keep less in the same way. The entries found and the answers are the same.

**Less memory work, 0.11%.** Short lists are copied by whole blocks, and a substitution of levels holds the number of its parameters
in place of a reference to them. With eight workers in turns it is 0.17%, and the peak memory with one worker fell from 4.95 to 4.84 GB.
In 35 pairs of runs with eight workers no difference in time could be shown. The collector itself has nothing left to give: with eight
workers and eight heaps it runs once in all of Mathlib and takes 0.02% of the instructions. This and the change before it
together save 0.54% with eight workers in turns.

**A second repair, +0.07%.** Five short ways could call two proofs equal because both come to one value. Lean compares the types of
two proofs first and leaves it at that, so with the rules up to 4.37 the types are now compared there too ([design.md](design.md)).
With the rules of 4.38 the answers for a file stay as they were, and the cost is the test that decides whether to ask.

**A third repair, +0.003%.** The variable of a `let` now has the type that is written, as in Lean, and not the type of its value
([design.md](design.md)). This too is only asked where types need not chain, so a file of Lean 4.38 costs one test at each such place. With
eight workers in turns it is 0.005%.

**Results that read no argument, 0.06%.** When the type of a function ends in a sort or a constant, the result of applying it is the
same whatever the arguments are. It is now kept for the function as it is written, with its levels, and looked up there. The table
takes 256 KB for each checker.

**The common case first, 0.58%.** Methods that are called millions of times saved their registers and then found the answer in a
table. A short method now looks at the first place, compares the whole key, and hands every other case to the full method. The value
of a level parameter past the third is read from the substitution's own list instead of being worked out again.

**Reading and naming, 0.28%.** The variables of a term past the 128th, and the places its parts have among them, come from one pass in
place of three. Stretches of the file without such terms are passed over 32 terms at a time. Looking at several lines at once was
built in two forms and costs more, as four of five applications need the line just before them.

**Functions as arguments, 0.31%.** The pattern of a type is now found by its term, as the types of many constants have the same parts.
A plan made for a term under new bindings runs at once, not only at the next visit. A motive applied to one argument is reduced
without first asking whether it matches as it stands. No judgment is reused that was not reused before.

**Four changes to the generated code, 0.75%.** Sixteen pairs of runs show no difference in time: the means are
within 0.4% of each other, with an error of 3 to 6% on a busy machine. The peak memory is the same.
Each part was counted alone, with one worker, against 1.7.0:

- **Terms and plans, 0.24%.** A value computed for the first time has methods of its own, and so have the
  rare long applications. Loops over the arguments of a wide application do less for each one.
- **Comparison of two values, 0.21%.** Pairs that are not two applications have a branch of their own, and the
  first differing argument is looked up again, not carried along.
- **Captured values, 0.17%.** The search for a closure compares the first candidate in place. The rest of a
  chain, a full table and a new view of an environment have methods of their own.
- **Environments, 0.13%.** A plan of at most 32 words runs in a frame of that size, not of 64, which has to be
  cleared at every entry. Terms without variables have a method of their own.

These four ask the same questions in the same order as before, and keep no result that was not kept before.

**Nothing fetched before the test that makes it needless, 0.25%.** A count of every instruction and of how often its result is read
showed values that were worked out and then not used: the place of a binder whose domain does not read it, the levels of a head
that has none, the register of an argument before its kind is known. They are now worked out where they are read. No comparison
is added, left out or moved.

**Variables that nothing names, 0.12%.** To check the body of a binder the kernel makes a variable of the binder's type. If neither the
body nor the type expected of it names that variable, as in `fun _ : A => b`, it is no longer made, and the body is checked once for all
types such a binder can have. The binder's own type is checked and compared as before. The gain is 0.30% on `Init` and
0.08% on the first 100,000 declarations of Mathlib. Time was not measured. The idea it came from, to make every value only when somebody
looks at it, has little to give: work done only for values that nobody uses is 0.6 to 0.7% of a run.

**Written out, not matched first, 0.29%.** The type of an argument, and the domains and the result of a function in such a place, are
compared with the type that is written there. Where that type had no prepared pattern, or the argument was a function, the kernel used
to walk through the text beside the value to see whether they fit, and wrote the text out only if they did not. The walk reads what
writing out reads, and values already seen are found again by their number, so the walk cost more than it saved. The type is now
written out at once and compared by number, then by the ordinary comparison. None is left out. The gain is 0.26% on `Init` and 0.29% on the first
100,000 declarations of Mathlib. Time was not measured.

The last three places that matched such a text in place followed: the arguments of a call without a plan, a wrapper around a type
without a pattern, and a function whose type is already known. This changes Mathlib by less than 0.01%. It removes 160 lines
of the kernel.

**A pattern later, 0.11%.** An application in the type of an argument gets a pattern of its own when it has been met often enough.
Now that a type without one costs less, it is made at the 14th use and not at the fourth. The gain is 0.06% on `Init` and
0.13% on the first 100,000 declarations of Mathlib. From about the 18th use on, all three files cost more again. Time was not measured.

**The checker is its own store, 1.72%.** Each worker had two objects that live as long as it does: the checker and the store of its values.
Nearly every step loaded the address of the second one from the first, and a method that needed both kept both in registers. Now the checker
is a store itself, so there is one address. It also reads a loaded term through a reference of its own and no longer through the object that
holds all terms. A long reduction of a closed term runs in a small store of its own. For that the checker exchanges all its contents with the
small store and exchanges them back at the end, after an error too. No step of the check changes. On Mathlib with one worker the count fell
from 102.15 to 100.39 billion. The idea to give the checker's state a fixed place comes from [lojok](https://github.com/pmatos/lojok) (MIT), which reads it
without an address in a register. Static fields would do the same in .NET, but reading one costs more there than the address (computed from branch records, not built).

**Numbers that need no shift, 0.8%.** The number of a value was its place in the table. A value has 32 bytes, and an address on
x86-64 can scale a number by eight at most, so nearly every access began with a shift. The number now counts the words of eight bytes
before the value, so it goes into the address as it is. One number still names one value, and no answer changes. A session can hold 15
values fewer than before, of 536 million. Time was not measured.

**Arrays without a null test, 1.21%.** .NET tests an array for null before it takes the place of its first element, unless it knows
that the array is there. It never knows that of a field. The kernel's tables are fields that a constructor sets and that are never
null. In the native programs that are published, one helper (`Table.First`) now reads such a field as a reference to a place and adds
the sixteen bytes to the first element. Before it reads a file, the program compares that distance for every type of element, and
stops if it is wrong. A test finds these fields in the compiled kernel and goes through them after every way in which they change.
The managed build and the library keep the plain form.

**A full table is left by a jump, 0.28%.** The methods that add a value, a local, a constant, a frame or a binding kept what they
needed over the one call that makes a full table larger. That call is rare, but .NET saves the registers for it at every entry. They
now ask first whether something is full, and leave by a jump to a cold method that makes room and starts them again. All entries get
the numbers they had.

**Arguments in one block, 0.27%.** An application of a constant takes its arguments from the frame of the method that checks it,
where eight words can always be read. So up to eight arguments are hashed in pairs, and compared and stored as one block. What stands
behind them never counts.

**The frequent way calls nothing, 0.35%.** For the same reason as with full tables, more methods now settle the frequent case first,
without a call, and leave by a jump for anything rare: a closed prefix resolved under the same parameters, a sort at a parameter or its
successor, an argument appended to a short application, the inner maximum of two early levels, and a constant that one read finds.

The four together are 2.09% on Mathlib (102,157 to 100,020 million instructions, one worker) and 2.11% on its first 100,000
declarations. No comparison is left out and no answer changes. Memory stays the same. Time was not measured.

**Numbers of terms without a multiplication, 1.36%.** A term takes 24 bytes, and an address can scale an index by eight at most, so each look at a term by its number
took a multiplication by three. The number of a term now counts the words of eight bytes before it. No step of the check changes. On Mathlib with one worker the count fell
from 94.70 to 93.41 billion. Peak memory with one worker rose by 19%, from 4.68 to 5.58 million KB, because the names of the loaded terms are an array with one entry for each number.
In 28 pairs of runs on a busy machine no difference in time could be shown.

**Tables that bring their mask along, 0.66%.** A look into a table of the store took the length of its array, one off, and then the place. The mask now lies beside the
array in a field of its own, and one method sets all masks from the arrays that are there, after every line that puts another array in place. The places of evaluated constants
and of conversions are kept doubled, because an address can scale an index by eight at most and an entry takes 16 bytes. No table grows and no step of the check changes. On
Mathlib with one worker the count fell from 93.41 to 92.79 billion. No difference in time could be shown.

**Large pages for all tables of a checker.** The tables of a worker were meant to lie on pages of 2 MB, but were asked for only after all of them had been made. The system gives a large page only
where no small one is yet, and each new array begins with a header that is written at once, so many of the places were taken. Tables under 4 MB were left out. Now each table asks as it is made, for the whole pages it
begins and ends in. The instructions stay the same, and the time falls. With eight workers, in turns with the version before, medians: `Init` 1.48 to 1.27 seconds in six pairs,
the first 100,000 declarations 2.39 to 2.11 in four, and Mathlib in 16 GB of memory 14.97 to 13.82 in only two. Page faults fall by a third to a half. The peak rises by at most 0.1 GB.

### A new compiler profile

The native build for the Arena reads counts of a training run. Those of 1.7.0 no longer fitted the
code and made it dearer than none at all. Counted exactly on one worker, native build, before the
last changes of this version:

| Compiler profile | Mathlib | First 100,000 declarations |
| --- | ---: | ---: |
| None | 95.20 billion | 10.02 billion |
| Of 1.7.0 | 95.82 billion | 10.08 billion |
| Recorded again | 94.11 billion | 9.89 billion |
| Recorded again, other methods left out | 93.35 billion | 9.82 billion |

The way of the last row is used: 2.6% fewer instructions than with the old counts. Recorded once more from the finished kernel it saves 2.45% there on Mathlib. No gain in time could be
shown. In nine runs in turns on Mathlib with eight workers the first three rows were level, and a
difference of 1 to 2% would not have been seen. The last row was not timed.

**Tried and dropped.** A build for processors with AVX-512, whose lookup of terms with their
captured values takes up to sixteen values at a time (idea from lojok, github.com/pmatos/lojok,
MIT), needed 0.9% fewer instructions on Mathlib and more time. On a Xeon Gold 6130 it ran at 2.4 in
place of 2.65 GHz and took 6 to 8% more processor time in two runs of each on one worker.

## Diesis 1.7.0

Two rounds of changes on the source of 1.6.0. Counts are whole native runs over
Lean 4.38.0-rc1 exports, in user mode, with eight workers and as many collector
heaps as on the Arena. Runs of both builds alternate, and the table gives medians.

| Input | Runs | 1.6.0 | 1.7.0 | Reduction | Peak memory | Time |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Mathlib | 4 | 125.70 billion | 105.44 billion | 16.1% | 6.42 to 8.96 GB | 27.3 to 23.6 s |
| `Init` | 8 | 7.85 billion | 7.16 billion | 8.7% | 1.50 to 1.69 GB | 2.4 to 2.1 s |
| First 100,000 declarations | 6 | 13.59 billion | 12.31 billion | 9.3% | 2.09 to 2.22 GB | 4.5 to 3.9 s |
| 444 small Arena inputs together, one worker | 1 | 118.90 billion | 41.83 billion | 64.8% | | |

Both builds ran at the same moment, each on eight cores of one processor, and changed
places after each pair. The machine did other work beside them.

Most of the last row comes from five tests, named below. Some refused files became
dearer, because a refusal after a failed comparison is checked again: `ite-taken-branch-bad`
from 1.32 to 1.82 billion and `loop-unfolded-once-bad` from 0.30 to 0.72.

All 505 tests of the current Arena run give an accepted outcome with the native
build, the .NET build, and the .NET build with every round handed out from its
start. The default test suite has 4,761 tests and the V5 suite for Lean
4.38.0-rc1 has 6,631. All pass.

**What it costs.** Memory: on Mathlib the peak grows by 2.5 GB, or 40%, for the reason given
under *Longer sessions*. The .NET build, which the NuGet tools run, with `--check-export`, eight
workers and all threads of a run on one processor:

| Input | Runs | Time | CPU time | Peak memory |
| --- | ---: | ---: | ---: | ---: |
| Mathlib | 4 | 38.9 to 38.2 s | 154 to 140 s | 6.81 to 9.51 GB |
| `Init` | 6 | 3.45 to 3.12 s | 14.8 to 12.3 s | 1.56 to 1.75 GB |
| First 100,000 declarations | 4 | 6.79 to 7.05 s | 28.3 to 27.7 s | 2.09 to 2.20 GB |

Pair by pair, Mathlib took 6.0% ± 5.0 less time and `Init` 9.9% ± 4.3. The middle size is level: another
six pairs of the same code there, before a change that does not concern it, gave 5.4% ± 3.1 less.

Each row was measured on Mathlib on top of the rows that were in before it, without the
compiler profile. The rows overlap. Unless a row says otherwise, it was counted with eight
workers and one collector heap. With one worker a count repeats to 0.001%.

| Change | Mathlib |
| --- | ---: |
| Number the loaded terms by the names of their parts, without a hash, and look at each named constant once to see that a file names only earlier ones | 0.75% ± 0.16 |
| Remember applications evaluated under registers by shape, captured values and universe substitution | 0.83% |
| Choose places in the tables of closures, frames and type facts with one or two CRC steps | 0.45% ± 0.10 |
| Compile argument types of up to 127 operations in place of 64, enlarge two code tables, and drop a comparison of level lists that was made twice | 0.39% ± 0.07 |
| Check a `let` against the expected type, with a local in place of a proof | 0.34% ± 0.15 |
| Keep the field that a definition reads with the definition, in place of a table in each checker | 0.28% ± 0.12 |
| Count the open binders of a type in place, send the bodies of functions straight to their check, skip three lookups that always answer no, and drop a memo that cost more than it saved; read a `let` without leaving the reader's main loop | 0.71% ± 0.03 |
| Drop two early comparisons of argument types that seldom answered | 0.41% ± 0.12 |
| Leave out the search for the type of an open prefix of an application | 0.06% ± 0.05 |
| Let a compiled plan apply a function that it takes from the environment | 0.30% ± 0.08 |
| Give terms with more than 31 variables in reach, and their copies, one name | 0.65% ± 0.11 |
| Name terms that reach past the 64th variable like their nearer copies | 0.43% ± 0.09 |
| Take over the check of an application whose captured variables are renamed ones of the same types | 0.16% (one worker) |
| Read the one selected field of a record straight from its arguments, and compile its plan at once | 0.20% (one worker) |
| Let functions that read past the 31st variable stand for their copies, and compute long numerals four words at a time | 0.534% (one worker) |
| Remember the first check of any open application in the flat table | 0.163% (one worker) |
| Look the constants of a case tree up once in a check | 0.356% (one worker) |
| Group related declarations by their first instance argument | 1.4% ± 0.1 (eight heaps) |
| Within those, bring the ones with the very same argument together | 0.11% ± 0.02 (eight heaps) |
| Shorten two lookups that nearly every check makes | 0.108% (one worker) |
| Build only the branch that a recursor selects | 0.147% (one worker) |
| Shorten nine small steps, such as proving the kind and length of a stored value by its hash | 0.314% (one worker) |
| Remember a failed comparison for the session, and check a refusal after one again from the start | 0.146% (one worker) |
| Copy up to sixteen words without a call, and start the hash of an application with its head | 0.191% (one worker) |
| Give three tables of a checker four times as many places | 0.114% (one worker), 0.0 to 0.1% with eight |
| Keep nothing over a rare call in the check of an application | 0.7% ± 0.1 (eight heaps), 0.737% (one worker) |
| The same for the evaluation and the check of an open application | 0.74% (one worker), 0.7 to 0.8% with eight |
| Run a short compiled type in the frame of the application, with fewer copies and a mark in place of an end address | 0.85% (one worker), 0.8% with eight |
| Read the lines of applications with fewer steps, and match a pattern without a frame while all it needs is known | 0.52% (one worker) |
| Take buffers that every call cleared from one place in the checker, and return second results without a place in memory | 0.38% (one worker), 0.37% with eight |

**Longer sessions.** A worker keeps its values and memos until its session is full. On a large
file a session may now hold up to 3,670,016 values, four times as many, and the tables of a
worker lie on pages of 2 MB. As on the Arena, with eight collector heaps and 16 GB of memory,
Mathlib goes from 118.25 to 115.76 billion instructions, and the processor time falls by
7.1% ± 1.7. This costs memory: the peak is 8.9 GB. Still longer sessions reach
114.8 billion, but need 11.4 GB, which is too close to the 16 GB of that machine.
The room is made for the last round only. With `DIESIS_FIRST_THREAD_STEPS=0`, as up to 2.3.0 with `--check-export`, there are about 500 short rounds before
it on Mathlib, and a worker clears its whole table after each. With the large tables, reading and
these rounds took 102 seconds of processor time in place of 77 in 1.6.0. With small ones they take 73.

**Larger tables for long sessions.** Larger tables had been tried in the round before and
saved 0.03%, within the error. Now that a session holds four times as much, they pay: the filter of
checked terms grows from 256 KB to 8 MB and five tables of the checker have four to sixteen times
as many places on large files. One worker 121.43 to 120.50 billion (0.77%), eight workers
112.8 to 111.9, time and peak memory level. In a trial, long sessions alone saved 1.79 billion and
the larger filter alone 0.10, but both together 2.44.

**Two routes to one answer.** Some comparisons are endless in Lean's order of rules and short in
another. The other way now gets a turn after a few steps ([design](design.md#3-the-checker)). This
is for single files and not for Mathlib, which takes 0.035% more instructions. One worker,
billions of instructions; the first row is the arithmetic on long numerals:

| Arena test | before | now |
| --- | ---: | ---: |
| `gf3-matrix-product` | 38.80 | 4.78 |
| `unfold-before-literal` | 10.37 | 0.05 |
| `unfold-before-literal-fallback` | 10.37 | 0.05 |
| `short-circuit-and` | 7.42 | 0.19 |
| `discarded-argument-chain` | 6.08 | 0.17 |
| `proj-applied-struct-arg-bad` | 10.38 | 6.37 |

Five short tests became dearer, by 0.27 billion together. The largest is
`loop-unfolded-once-bad`, from 0.31 to 0.44.

**The young generation.** Each collector heap now starts with 64 MB for new
objects and keeps to it. Before, the limit was 32 MB and the start smaller. A
Mathlib run then makes no collection because of small objects. Three runs each on
the same source, without the compiler profile: 122.51 to 120.11 billion
instructions in all, 6.49 to 6.62 GB at the peak, and the same CPU time. One of the 480 inputs,
`gf3-matrix-product`, goes from 1.8 to 2.6 GB. The same build needs 2.4 GB
there with 32 MB and 1.7 GB with 16 MB.

**Cycles.** Instructions are the Arena's measure and not the whole story. Both builds
ran on Mathlib at the same moment on two halves of one processor, and changed halves
after each pair. In four pairs 1.7.0 needed 12.7% ± 7.2 fewer cycles than 1.6.0,
8.6% ± 2.3 fewer reads from main memory and 11.0% ± 8.2 less time.

**Proofs given to a recursor.** Lean 4.36 reduces such a proof to find its
constructor, and never takes a proof of a structure apart. Lean 4.37 does the
opposite of both. Every earlier Diesis build reduced the proof, and took it apart if
the branch does not use its fields. Each build now follows its own Lean version
([design](design.md#3-the-checker)). No Arena test depends on
the difference.

The first thread lays out the last round while the workers wait. It took 376 ms on Mathlib and
takes 128 ms now (medians of four to five runs), because the tree of names, the question whether
sessions may go back, the search for repeated declarations and that for first instances run beside
it. The instructions stay the same. By the clock a run is 1.85% shorter (66 pairs on a busy
machine, 95% between 0.38% and 3.46%). The time saved on the first thread accounts for about 1%.

## Diesis 1.6.0

Two rounds of changes on the source of 1.5.0. Counts are whole native runs over
Lean 4.38.0-rc1 exports, in user mode, with eight workers and as many collector
heaps as on the Arena. Runs of both builds alternate, and the table gives
medians.

| Input | Runs | 1.5.0 | 1.6.0 | Reduction | Peak memory | Time |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Mathlib | 3 | 148.84 billion | 126.40 billion | 15.1% | 6.23 to 6.44 GB | 58 to 44 s |
| The same outside the collector | 3 | 145.24 billion | 123.60 billion | 14.9% | | |
| `Init` | 7 | 8.92 billion | 7.83 billion | 12.2% | 1.31 to 1.48 GB | 4.0 to 3.4 s |
| First 100,000 declarations | 6 | 15.69 billion | 13.61 billion | 13.3% | 1.64 to 2.09 GB | 7.8 to 4.4 s |
| 480 small Arena inputs together, one worker, without the compiler profile | 1 | 125.24 billion | 122.73 billion | 2.0% | | |

The machine was loaded by other work, so the times say little.

All 505 tests of the current Arena run give an accepted outcome with the native
build, the .NET build, and the .NET build with every round handed out from its
start. The default test suite has 3,841 tests and the V5 suite for Lean
4.38.0-rc1 has 5,257. All pass.

**What it costs.** The .NET build, which the NuGet tools run, takes longer
than 1.5.0 when a run spreads over the two processor sockets of our server.
Medians with `--check-export` and eight workers, in alternation:

| Input | Runs | Time | CPU time | Peak memory |
| --- | ---: | ---: | ---: | ---: |
| Mathlib | 3 | 44.4 to 47.9 s | 219 to 227 s | 7.01 to 7.20 GB |
| `Init` | 5 | 7.2 to 8.7 s | 30.7 to 33.7 s | 1.38 to 1.55 GB |
| First 100,000 declarations | 7 | 8.7 to 10.7 s | 41.9 to 51.2 s | 1.91 to 2.13 GB |

With all threads of a run on one socket, which is what most computers
have, that loss is gone except on `Init`:

| Input | Workers | Runs | Time | Cycles | Peak memory |
| --- | ---: | ---: | ---: | ---: | ---: |
| Mathlib | 8 | 4 | 39.5 to 36.8 s | -5.9% | 7.00 to 7.22 GB |
| `Init` | 8 | 9 | 4.7 to 5.2 s | +2.5% | 1.39 to 1.55 GB |
| First 100,000 declarations | 8 | 5 | 10.6 to 10.4 s | +6.6% | 1.96 to 2.11 GB |
| First 100,000 declarations | 1 | 5 | 17.9 to 16.4 s | -11.4% | 0.80 to 0.82 GB |

The machine was loaded by other work in both series. A setting that lets the .NET
compiler keep more than 1,024 locals in registers, one collector heap, and no tiered
compilation did not remove the loss on two sockets. The release of 1.6.0 gave only
the first table and called the cause unknown.

### The second round

Each row was measured alone against the result of the first round, on Mathlib
with eight workers and one collector heap, where a count repeats to 0.03%. The
rows overlap. Together they took 139.67 to 128.74 billion, 7.8%. One worker
needs 130.54 in place of 137.06 billion, 4.8% less.

| Change | Mathlib |
| --- | ---: |
| Hand out the last round of a large file by the tree of names, in runs of one session, and let sessions go back in the file where the terms prove that every declaration names only earlier constants | 3.47% ± 0.11 |
| Check applications in a loop of their own that keeps in registers only what it needs | 2.51% |
| Treat a level substitution that gives every parameter itself as the empty one, copy captured values in blocks, and find functions with far variables again | 0.92% ± 0.10 |
| Keep level lists and substitutions past the values of a session, and forget fewer compiled plans | 0.50% ± 0.06 |
| Compare the head of an argument type as one kept value, and shorten table and register reads | 0.48% ± 0.09 |
| Keep less in registers while two functions are compared, and end a chain of projections where it meets the other side | 0.14% ± 0.04, on top of the others |

The native build also reads counts of a training run now
(`scripts/arena-profile.sh`), which tell the compiler which branches and calls
are frequent, and two of its settings are changed. On an earlier mix that
saved 1.7% on Mathlib outside the collector (127.08 to 124.86 billion). It
changes the machine code and not the program. The counts must be taken again when hot
code changes: stale counts of one reader method cost 1.9%. The .NET build does
not use them.

**Tried and dropped.**

* Remembering closed terms that passed a full check for all workers saved 0.05%
  on top of the others, for 160 more lines in the kernel.
* Running the compiler's optimizer twice saved another 0.8% on Mathlib. Few
  programs run code made this way, so a fault in the compiler would be found
  late, which matters in a proof checker.
* Comparisons that repeat up to the names of their variables take 17% of the
  conversion time. Making a key that recognises them costs more than that.
* Following open terms that repeat over sessions through their written contexts
  cost more than it saved.
* Splitting the interpreter of argument patterns into smaller methods lost
  0.1% to 0.6% each time.
* A larger table of substitutions, or keys by value or by shape, lost.

### The first round

Six groups of changes on the source of 1.5.0. Counts are whole native runs
over Lean 4.38.0-rc1 exports, in user mode, with eight workers and as many
collector heaps as on the Arena. Runs of both builds alternate.

| Input | Runs | 1.5.0 | Combined | Reduction | Peak memory | Time |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Mathlib | 3 | 147.80 billion | 138.80 billion | 6.26% ± 0.37 | 6.25 to 6.26 GB | 30.9 to 20.9 s |
| First 100,000 declarations, before the last two changes to the mix | 6 | 15.65 billion | 14.51 billion | 7.46% ± 0.35 | 1.65 to 1.97 GB | 10.6 to 6.7 s |
| 480 small Arena inputs together, one worker | 1 | 125.24 billion | 123.03 billion | 1.77% | | |

The next table gives what each group added to the ones already in, on Mathlib
with eight workers and one collector heap, where a count repeats to 0.03%.

| Change | Mathlib |
| --- | ---: |
| Inline 64 small functions in the native build | 1.45% ± 0.10 for the first 47, 0.86% ± 0.04 for the rest |
| Admit types ahead of the checks in large files, set repeats aside before the last round, cut that round by terms, and make tables at their full size | 2.32% ± 0.04 together with the second half of the next row |
| Compare and evaluate the patterns of argument types in loops | 0.22% ± 0.04 for the first half |
| Unfold a call once first when its body is headed by the constant of the other side | 0.44% ± 0.04 |
| Read constants, `let` terms and names without leaving the main loops | 0.31% ± 0.06 and 0.18% ± 0.06 |
| Evaluate only the `let` values that a field reads, and give fields of recursor rules in registers | 0.27% ± 0.11 |

**What it costs.** The peak rises by a fifth for the first 100,000
declarations and from 1.29 to 1.49 GB for `Init`, because each worker starts
with full tables. The inlining is limited to the native build: with it the
.NET build took 8.8% more instructions over `Init`, most likely to compile the
larger functions in each run.

Both test suites pass, and so do all 504 tests of the Arena run of 23 December
2026 with the native build, the .NET build, and the .NET build with every round
handed out from its start.

**One collector heap can mislead.** The first version of the admissions ahead
of checks saved 1.27% with one heap and nothing with eight, where the
collector took 7.35 in place of 2.84 billion. One cause was an object made for
each of 812,787 registered declarations.

**The first 100,000 declarations can mislead too.** An early version of the
change to `let` values accepted all of them and refused 107 valid declarations
of Mathlib, because it lost values after the 32nd.

**Tried and dropped.**

* Reusing the check of a term for a copy with other variables could save 2.0%
  of the checking time at most, before the cost of finding the copy.
* Checking a term by matching it with a value that exists already: 2.1% at
  most, before its own cost.
* Letting the reader number the terms itself cost 2.7% and nearly doubled the
  reading time, since the thread that numbers behind it has nothing left to do.
* Keeping calls as syntax while following a chain of projections. 45% to 75%
  of the values made there are not in the result, but later work uses them.
* Matching a second function body as syntax against the value of the first
  cost 3.5%.
* A larger budget for the young generation led to the same three collections.
* Conversion is spread over about 85,000 pairs of heads. The ten dearest take
  1% of a Mathlib run, and repeats inside one session are 21,551 of 14.2
  million.

## Diesis 1.5.0

Seven groups of changes, each measured alone against the source of 1.4.0
without its last check for nested families, then combined. Counts are whole
native runs over Lean 4.38.0-rc1 exports, in user mode. Runs of both builds
alternate. The table gives medians, and the reduction of the means with two
standard errors where there are several runs.

| Input | Workers | Runs | Before | Combined | Reduction | Peak memory |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Mathlib | 8 | 3 | 169.06 billion | 147.86 billion | 12.61% ± 0.41 | 6.53 to 6.26 GB |
| Mathlib | 1 | 1 | 157.82 billion | 142.26 billion | 9.86% | 4.73 to 4.54 GB |
| First 100,000 declarations | 8 | 6 | 18.24 billion | 15.64 billion | 14.17% ± 0.18 | 1.70 to 1.65 GB |
| 480 small Arena inputs together | 1 | 1 | 288.19 billion | 125.31 billion | 56.52% | |

The Arena counted 193.16 billion instructions for 1.3.2 on full Mathlib and
[148.39 billion](https://github.com/leanprover/lean-kernel-arena/actions/runs/51285978296/job/158426047281)
for 1.5.0, 23.18% fewer. The local median of 147.86 billion is 0.4% below that.

With one worker a count repeats to about 0.01%. With eight workers the
collector's share follows the load of the host, so the next table gives the
reduction outside the collector for eight workers and in total for one. The
gains overlap a little, and the rows do not add up.

| Change | Mathlib, 1 worker | Mathlib, 8 workers |
| --- | ---: | ---: |
| Reduce `Decidable.decide` with values, remember where a chain of projections ends, and reduce in one go when the other side is finished | 5.01%, and 0.23% more on the others | 4.87% ± 0.07 without the last part |
| Check what the admissions need in ascending places, give the first thread more of the short rounds, and read shared levels without a call | none | 2.67% ± 0.08 |
| Work out each variable mask once while reading, and number terms in a tighter loop | 2.00% | 1.95% ± 0.06 |
| Read captured values eight at a time | 1.15% | 1.19% ± 0.05 |
| Keep the workers' tables out of the heap of large objects | 0.54% | none outside the collector, whose share fell from 9.5 to 3.0 billion |
| Count a step over syntax without comparing the count | 0.49% | 0.54% ± 0.12 |
| Remember functions made while a compiled plan runs | 0.21% | 0.19% ± 0.04 |

The [design notes](design.md) say what is remembered, under which key, and why
no answer can change.

**What it costs.**

* `magma-list-pair-n21` peaks at about 2 GB in place of 0.35 GB, because a
  long nest of decisions now keeps its values until the outer one ends. Its
  instructions fall from 33.5 to 9.9 billion. Two attempts to lower the peak
  gave no memory back.
* With `--arena-export` a check takes fewer instructions and more time. The
  first thread now does alone what several threads shared before the last
  round. Medians on a loaded host, before, combined, and combined without this
  one change: 31.6, 36.9 and 35.4 seconds for Mathlib, and 5.4, 7.6 and 6.4
  for the first 100,000 declarations. An earlier pair of measurements gave
  38.3, 40.1 and 38.8, and 6.5, 6.9 and 5.5. Without the change the reductions
  are 9.9% and 5.3%. Up to 2.3.0 `--check-export` shared every round from its
  start.
* A run over a small file asks for 512 MB of address space that it never
  touches. Without it the 480 small inputs take 238 billion instructions
  together, with it 136 billion (measured before the last change).

**Tried and dropped.**

* A compiled comparison program for each pair of argument type and expected
  type cost 4.2% at 100,000 declarations. Half of the types it was meant to
  avoid are built later anyway. Its first versions also took two open `let`
  terms for equal without comparing their captured values, which an existing
  test found.
* Sharing proven equalities of closed values between workers saved 0.4% alone
  and nothing on top of the other changes, for 2% more memory. Its first
  versions could read an entry while another thread replaced it.
* Comparing two function bodies as syntax before evaluating them cost 1.5% to
  3.4%. More than half of the pairs do end in one value, but those are the
  cheap ones.
* Reducing at once also when the finished side is a local variable made three
  tests with sums run into the step ceiling.
* Longer sessions for all workers saved another 1.4% and raised the peak from
  6.4 to 8.7 GB.
* Sharing the longest of the early rounds between four threads, or letting the
  other workers go ahead during them, was slower as well as dearer.
* Looking for a stop request every 256 steps broke the promise of 32.
* A memo of parts of compiled plans, of exact pattern matches, of trimmed
  environments, and plans copied for renamed terms saved at most 0.05% each.
* A larger memory budget for the young generation, or none of the induced
  collections, gained nothing or cost up to three times as much on inputs with
  deep stacks.

## Diesis 1.4.0

Since 1.3.2 the Arena counts a whole native run with eight workers, from start
to exit. So these changes were measured that way, against the 1.3.2 source,
whose checker 1.3.3 shares. The runs of both builds alternate on a shared Xeon
Gold 6130 host. The table gives medians of the instructions in user mode, and
the reduction of the means with two standard errors.

| Lean 4.38.0-rc1 export | Workers | Runs | Diesis 1.3.2 | Combined | Reduction | Peak memory |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Mathlib | 8 | 3 | 194,191,806,920 | 169,241,250,563 | 12.82% ± 0.31 | 7.07 to 6.44 GB |
| First 100,000 declarations | 8 | 12 | 20,415,357,456 | 18,273,005,538 | 10.52% ± 0.28 | 1.95 to 1.69 GB |
| First 100,000 declarations | 1 | 3 | 15,791,024,728 | 15,199,393,614 | 3.74% ± 0.03 | 0.85 to 0.74 GB |
| Init | 8 | 7 | 11,296,569,359 | 10,807,700,862 | 4.62% ± 0.65 | 1.50 to 1.31 GB |

Wall and CPU time followed the load of the host and show no difference.

At 100,000 declarations 1.3.2 used 29% more instructions with eight workers
than with one, because the workers repeated each other's work. That is where
most of the gain comes from. Each change was also measured alone on Mathlib
with eight workers. The gains overlap, so the rows do not add up.

| Change | Alone on Mathlib |
| --- | ---: |
| Read terms with ids of nine digits on the fast path, size the term table from the file's last lines, and find what an admission reads in a shorter walk | 4.77% ± 0.47 |
| Compute powers of two by shifting, search for a large literal once, and share compiled code between workers | about 3.7% (medians) |
| Give each worker its whole share of a round, keep its compiled code between rounds, share finished checks, and read universe levels inline | 3.23% ± 0.46 |
| Leave out the built-in and unscheduled-constant tests where they cannot fail | about 0.35% |
| Give the pages of replaced and abandoned tables back at once | no change, 285 MB less |
| Keep the variable masks of loaded terms once | 0.46% ± 0.42, 63 MB less on top of the others |

The [design notes](design.md#11-checking-on-several-threads) say what the
workers share and why that is sound.

**After these runs** two checks of nested inductive types were brought in line
with Lean. The larger one runs only for families with nested occurrences:
51 in Mathlib, where it took 47 ms in one instrumented managed run.

**Small files with one worker.** Keeping the masks once costs 0.11% more
instructions on the first 25,000 declarations and 0.22% on the first 100,000,
within the figures above.

**How many workers.** Native, full Mathlib, medians of two or three runs, all
changes but the fourth row and the masks. The times are rough, since the host
was shared, and the one for a single worker was not steady enough to state.

| Workers | Diesis 1.3.2 | Combined | Wall time | Peak memory |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 171.33 billion | 156.75 billion | | 4.95 GB |
| 2 | 186.31 billion | 166.49 billion | 61.8 s | 5.17 GB |
| 4 | 190.02 billion | 168.01 billion | 53.1 s | 5.72 GB |
| 8 | 194.97 billion | 170.88 billion | 32.6 s | 6.62 GB |

**Tried and dropped.**

* The first version of the single masks freed large arrays just before the
  first full collection. The collector then allowed the large-object heap to
  grow by less, ran one more full collection, and the count rose 1.3%.
* Memo tables that start small and grow lowered the peak on Init by 16%, not
  6%, and cost 0.59% on Mathlib.
* A young generation of 8 MB a heap in place of 32 MB saved 100 MB on Mathlib
  and cost about 1%.
* Sharing compiled code with the only worker of a run cost 0.66%. Only the
  forks of a round share it now.
* Handing out whole shares without halving at the end left seven threads
  waiting 1.9 seconds for the last one. Halving in the early rounds as well
  cost steps.
* Moving the argument checks of `InferApp` into calls cost 0.5% to 1.3%.
* Keeping a worker's session when the set of trusted built-ins changes would
  save steps and is unsound.

**A pitfall in the measurements.** With eight workers the collector's threads
look for work in each other's heaps. On a loaded host that alone added up to
31 billion instructions to a Mathlib run. A single run says little, and
medians of alternating runs are compared here.

## Diesis 1.3.2

Every change was measured alone, then all of them together, against the
1.3.1 source, with the [warm instruction counter](kernel-tracing.md).

| Lean 4.38.0-rc1 Mathlib sample | Diesis 1.3.1 | Diesis 1.3.2 | Reduction |
| --- | ---: | ---: | ---: |
| First 25,000 declarations | 3,365,091,644 | 3,089,696,427 | 8.18% |
| First 100,000 declarations | 18,886,869,625 | 17,267,090,253 | 8.58% |

The Arena counted 237.42 billion instructions for 1.3.1 on full Mathlib and
[193.16 billion](https://github.com/leanprover/lean-kernel-arena/actions/runs/51172384530/job/158046686845)
for the native build of 1.3.2, 18.64% fewer. The larger sample had projected
13.98 billion fewer for the managed build. The managed and the native build
accepted full Mathlib and gave the expected verdict on all 488 local Arena
inputs and on all 480 files of the Arena's test archive of 22 December.

Each row was measured alone at 100,000 declarations, against 1.3.1. The gains
overlap, so the rows do not add up to the combined result.

| Change | Reduction alone |
| --- | ---: |
| Name every loaded term by its first copy while the file is read | 5.03% |
| Describe a term and find its variables in one pass, with shorter paths in the value store | 1.56% |
| Count a step once, and look for a requested stop on the slow path | 0.85% |
| Remember single fields read from a record, and read a second field alone too | 0.65% |
| Evaluate applications and functions in smaller frames, and substitute levels directly | 0.56% |
| Answer a repeated declaration from the check of the same terms, and remember successor levels | 0.48% |
| Follow chains of definitions before the proof check | 0.37% |
| Reuse the check of a universe list under other parameter lists | 0.11% |

The [design notes](design.md) describe the names of loaded terms and the
repeated declarations, and why both are sound.

**A valid file that did not finish.** Diesis 1.3.1 ran out of memory on the
Arena's `nat-lit-offset`, which states `x + 2^64 = (x + (2^64 - 1)) + 1`. It
took one successor off both sides at a time. Successors that both sides have
are now taken off at once. The file is accepted in under a second with
143 MB. `Round33Slot253NatOffsetTests` fails on 1.3.1.

**Whole runs.** Hardware counters, instructions in user mode, eight workers,
startup included, one run each on a shared Xeon Gold 6130 host. 1.3.1 and the
managed build run on the .NET runtime. The native build is compiled ahead of
time for x86-64-v3.

| Export | 1.3.1 | 1.3.2 managed | 1.3.2 native |
| --- | ---: | ---: | ---: |
| Init.Prelude, instructions | 4,769,465,201 | 2,081,235,961 | 118,717,482 |
| Init, instructions | 22,684,539,770 | 21,151,429,545 | 11,351,090,995 |
| Mathlib, instructions | 251,069,702,694 | 208,449,844,007 | 193,952,459,368 |
| Mathlib, CPU time in user mode | 248.7 s | 142.9 s | 145.6 s |
| Mathlib, wall time | 55.7 s | 37.6 s | 40.2 s |
| Mathlib, peak memory | 6.26 GB | 7.19 GB | 7.06 GB |

Compare the columns, not the figures with the Arena's, whose machine differs.
The host was busy, so times vary between runs, and the Init.Prelude count of
1.3.1 is about twice what the Arena measured. Peak memory on Mathlib is 13% to
15% higher than in 1.3.1. The names of the loaded terms take part of it.

**A run starts on one thread.** An Arena run checks its first steps before it
builds eight checkers. Under Valgrind this saved 17.6% on Init.Prelude and 4.1%
on Init in the managed build.

**The native build.** On one source, the native build used 219.09 billion
instructions on full Mathlib and the managed one 254.34 billion. Three tests
with very deep recursion get slower: `unfold-before-literal` and its fallback
take two to three times the instructions, `proj-applied-struct-arg-bad` about
1.6 times. The collector walks a deep stack slowly in native code. The slowest
took 28 seconds alone, against limits of 120 to 270.

**Tried and dropped.**

* A table of names that forgets old entries saved 1.87% on the first sample
  and cost 1.59% at 100,000 declarations. The next copy of a forgotten term
  gets another name, and so does every term above it.
* Comparing a compiled plan with the expected type instead of building the
  value cost 0.9% to 2.0%. Building is one table lookup, about as cheap as
  comparing.
* Advancing two chains of projections in step and comparing at the first
  equal head took more steps in all five versions.
* Skipping the scan for clashing inductive types cost 0.86% more steps.
* Keying substituted applications by the values they capture cost 0.1% to
  0.2%.
* Keeping part of the value store when a session is reset would save about
  0.25% of the steps before its own cost.
* Four times larger tables for decoded records cost 0.04% at 100,000
  declarations.
* Checking open functions in two stages, or numbering their applications
  later, saved nothing or cost up to 3.8%.

**A pitfall in the measurements.** Two counts of one patch differed by 0.41%.
One run made one more collection of the middle generation, which depends on
timing. Counts are now compared only between runs with the same number of
collections.

## Diesis 1.3.1

These changes were made in four steps. Every change was measured alone, then
all of them together, against the 1.3.0 source, with the
[warm instruction counter](kernel-tracing.md).

| Lean 4.38.0-rc1 Mathlib sample | Diesis 1.3.0 | First step | Second step | Third step | Fourth step | Reduction |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| First 25,000 declarations | 4,118,636,288 | 4,028,041,577 | 3,730,475,069 | 3,510,371,145 | 3,365,091,644 | 18.30% |
| First 100,000 declarations | 23,062,321,479 | 22,620,256,477 | 20,596,674,609 | 19,441,487,912 | 18,886,869,625 | 18.11% |

The 100,000-declaration sample projects to 36.04 billion fewer instructions
on full Mathlib, 12.47% of the total projected for 1.3.0. The combined build accepted
full Mathlib and gave the expected verdict on all 488 local Arena inputs,
but its instructions on full Mathlib were not counted.

### First step

Each row was measured alone at 100,000 declarations, against 1.3.0. The gains
overlap, so the rows do not add up to the combined result.

| Change | Reduction alone |
| --- | ---: |
| Compare lambda bodies by evaluation only, without a syntactic check first | 0.63% |
| Compile plans in a smaller frame, and relink known heads without the slow path | 0.38% |
| Swap the two flat environment views as blocks, and extend a view by one binding | 0.26% |
| Remember up to 16 checked leading arguments instead of 8, in twice the slots | 0.19% |
| Store universe lists in two arrays, with a shorter path to append a term | 0.19% |
| Keep a compiled plan when another term maps to its slot | 0.15% |
| Read the last, partial block of terms with the same loop as the others | 0.04% |

**A fault fixed on the way.** In 1.3.0, a compiled plan whose compilation ran
out of stack left its slot at zero. Two visits later the slot named plan 1,
which belongs to another term, and the evaluator returned that term's value.
The slot is now refused before compilation starts.
`EnvironmentPlanStackLimitTests` fails on 1.3.0 with the wrong value and
passes with the fix. We have not produced an export that reaches the fault through
the command line, where the checking thread has the largest stack .NET allows.
Releases before 1.3.0 have no such plans.

**Memory.** On the first sample, peak RSS with one worker was unchanged (388
and 392 MB before, 389 and 394 MB after). With eight workers it rose from
1,186 and 1,246 MB to 1,297 and 1,271 MB, about 5.5% on average.

**Tried and dropped.**

* A broader syntactic comparison of lambda bodies cost 3.1% on the first
  sample. Evaluation is memoized and usually returns the identical value.
* Of 394,441 comparisons that missed the cache, 98.8% were equal and only
  0.5% had been seen before, so caching more results cannot pay.
* Remembering 32 leading arguments saved less at 100,000 declarations than 16
  (0.16% against 0.19%) and used more memory.
* A shared stack for the argument buffers of case reductions saved 0.02%.
* Compiling environment plans after 2 misses instead of 8 cost 1.9%, and after
  24 or 128 misses 0.06% and 0.31%.
* Skipping the closure memo for small applications cost 0.8% to 1.3%.

### Second step

Each row was measured alone at 100,000 declarations, against the first step.

| Change | Reduction alone |
| --- | ---: |
| Key closures by the shape of their term and the values they capture, and share equal functions | 7.48% |
| Compare captured values before opening two closures, and skip proof fields in structure eta | 1.28% |
| Read names, declarations and parameter lists in one pass, with a small table for universe lists | 1.19% |
| Hold the binder table across an argument loop | 0.09% |

The [design notes](design.md) describe the shapes and why sharing them is
sound. Together the four changes save 8.95% of what the first step used.

**Memory.** On the first sample, three runs each, peak RSS with one worker was
391 to 393 MB after the first step and 385 to 395 MB after both. With eight
workers the mean was 1,295 MB and 1,270 MB.

**Tried and dropped.**

* Reusing the judgment of a whole application under other binders saved 225
  million instructions on the first sample and spent 460 million on finding
  the match. Eight variants cost 6% to 18% more in total.
* Reusing leading arguments by value, without the same environment, skipped
  more than twice as many steps and still cost 0.3% to 1.0%. The steps it
  skips are mostly constants and variables, which are cheap to check.
* Numbering shapes piece by piece cost 8% to 11%. Describing a whole
  application spine as one row made it pay.
* Finding a candidate closure first and comparing it exactly on demand cost
  31%.
* Walking two closures without comparing captured values first saved much
  less, and an early version was wrong for terms that read variable 30
  together with a later one. The version kept here gave up on such terms,
  and the third step removed it.
* A prefix table four times as large saved 0.05%, within the noise of code
  placement.

### Third step

Each row was measured alone at 100,000 declarations, against the second step.

| Change | Reduction alone |
| --- | ---: |
| Compile plans over the loaded terms directly, and run them without a span of bindings | 1.59% |
| Probe the shape table instead of overwriting it, and remember copied functions | 1.40% |
| Reuse a judgment when only the declaration's list of universe names differs, and stop searching for judgments of open functions | 0.73% |
| Find the digits of an application line with one comparison and a table of layouts | 0.58% |
| End eta after a failed comparison of one constructor's arguments, and drop the comparison of captured values | 0.46% |
| Read one field of a record without building the record | 0.44% |
| Make a copied function from its representative at once | 0.35% |
| Compare outside questions as terms first, and lift each field type once for two uses | 0.19% |

Together they save 5.61% of what the second step used. That includes making
copied functions at once in compiled plans too, which raises that row to
0.61% when measured without the other changes.

The second step compared captured values before opening two closures. Once
equal functions share one value, that comparison finds too little to pay for
itself. Without it the tests still cover the same pairs and near misses.

The probed table explains why a larger pool of shapes had been slower. The
table lost shapes that the memo still held, so later copies got another
representative and every term above them did too.

Finding digits this way needs BMI2. AMD processors before Zen 3 run its bit
extraction slowly. Instruction counts do not show that, and we have not
timed the reader on such a processor.

**A fault fixed on the way.** A compiled plan that lacked a register gave its
term back to the evaluator, which ran the plan again until the stack was
gone. A term with a missing variable now skips the plan and ends in the usual
error. The fault is reproduced only by a test that calls the evaluator
directly. `Round31MissingRegisterTests` covers it.

**Memory.** On the first sample, three runs each, peak RSS with one worker was
378 to 385 MiB after the second step and 363 to 377 MiB after the third. With
eight workers the mean was 1,275 MiB and 1,243 MiB, within the spread of the
runs.

**Tried and dropped.**

* Leaving the proof fields of a record unevaluated gave up about half of what
  reading single fields saves. A compiled plan builds the whole record cheaply.
* Remembering register evaluations across calls, by term or by
  representative, cost 0.20% or saved 0.04% on the first sample.
* Finding more repeated application checks by shape cost 0.3% to 1.8%. They
  are 11.8% of all checks but only about 3% of the time.
* Remembering universe instantiations cost 0.04%. Half of the requests
  repeat, but those are the cheap ones.
* Two more places in the plan interpreter that could make copied functions at
  once saved nothing. With copies made at once, the table that remembers them
  saves nothing measurable either.
* Reading constants inside the reader's loop over applications cost more in
  register spills than it saved. They are read between two runs of it.

### Fourth step

Each row was measured at 100,000 declarations. The filter was measured on top
of the first row, the others alone against the third step.

| Change | Reduction |
| --- | ---: |
| Derive recursors beside the stated ones, and stop searching a constructor for the family at the family's first mention | 1.13% |
| Compare the ends of two chains of projections before the structures between | 0.87% |
| Let the filter of checked terms grow with the export, from 64 KB to 256 KB | 0.40% |
| Keep the values of applications that read universe parameters in a fixed table | 0.32% |

Together they save 2.85% of what the third step used.

**Memory.** On the first sample, three runs each, peak RSS with one worker was
367 to 380 MiB after the third step and 360 to 376 MiB after the fourth. With
eight workers the mean was 1,215 MiB and 1,220 MiB, within the spread of the
runs.

An attempt to compare chain ends can fail after reading a large record. Its
steps count against the allowance for early argument checks, which bounds the
loss. The worst Arena input we saw, `ite-taken-branch`, took 20% to 30% more
CPU time and 35% more memory. Over the 48 Arena performance inputs the
checker's own step count fell 5%.

**Tried and dropped.**

* Keeping the table of shapes in two generations, so that a shape in use
  survives a full pool, saved 0.35% on the first sample and cost 0.35% at
  100,000 declarations.
* Following chains of projections without a way back lost an equality that
  only a step between the ends shows. A test now covers it.
* Building two records field by field, without making the records, cost 0.7%
  to 0.9% on the first sample.
* A matcher that follows every part of a pattern saved 30 million
  instructions of evaluation and spent 57 million.
* Giving up shared closures for applications with many captures cost 3.2%.
* Resuming a compiled plan with registers already known cost 0.87%.

## Diesis 1.3.0

We measured the kernel and reader together, then measured the additional
cost of giving unused pages back to Linux. These are local development
measurements. The [published 1.2.0 run](https://github.com/leanprover/lean-kernel-arena/actions/runs/50823290959/job/156852322652)
uses hardware counters for the entire process on the Arena runner.

**On the Arena.** The [22 December run](https://github.com/leanprover/lean-kernel-arena/actions/runs/51025522401/job/157537238114)
counted 279,481,675,680 instructions on full Mathlib, 13.74% fewer than
1.2.0. The projection from the first 100,000 declarations was 289.02 billion,
3.4% too high.

| Lean 4.38.0-rc1 Mathlib sample | Diesis 1.2.0 | Combined kernel and reader | Reduction |
| --- | ---: | ---: | ---: |
| First 25,000 declarations | 5,017,538,283 | 4,118,615,671 | 17.92% |
| First 100,000 declarations | 27,115,936,629 | 23,057,937,058 | 14.97% |

The [warm instruction counter](kernel-tracing.md) counts guest instructions
with the same inputs and a warmed runtime. The combined build includes the
memory changes. These samples predate the final startup tuning and the
additional array range checks. They exclude process startup and cannot
establish the full Mathlib score or rank.

In six pairs on the full Mathlib export, enabling the memory changes reduced
peak RSS in every pair. The median paired reduction was 13.97% (about 1 GiB).
CPU time increased by 0.91% and elapsed time by 0.70% at the paired median.
The comparison used the same optimized kernel on both sides with eight
workers. The memory changes release whole unused pages on Linux and keep
arrays referenced by a running check alive until that check finishes.

The CLI also uses inline scratch buffers and disables tiered profile-guided
optimization while retaining tiered compilation. This reduces compilation
work during short runs. The Arena launcher uses the same runtime settings
as the packaged tools.

One cold [Init.Prelude](history/arena-438/README.md#local-init-comparison) replay
with the standard launcher took 2,612,416,185 guest instructions in
1.3.0 and 4,039,798,179 in the public 1.2.0 tool, a reduction of
35.33%. Cachegrind counted both the launcher and the checker. Both
checked 1,881 declarations with eight workers on the same Lean 4.38.0-rc1
export. This is one local pair and includes compilation at startup.

## Historical comparison with Lean

The original comparison below was measured on 29 and
30 July 2026, on the `Init` library of Lean 4.33.0-rc1, with Diesis running on .NET 10, on a
32-core Windows workstation that was doing other work at the same time. That is all the hardware
detail that was recorded.

The kernel changed substantially in December 2026: it now checks nested and mutual inductive
families itself, applies several rules more strictly, and targets .NET 11. **None of the timings
here has been re-measured since.** Current run times, with their dates and toolchain versions,
are in the [README](../README.md) and in [results](results.md). The limits quoted here (fuel, depth) are the ones in force in
July; the current values are also in the README.

What is worth keeping from this document is the method and the negative results, which do not
depend on the numbers still being right.

## Summary

The first measurement, on 29 July 2026, put Diesis at about 9× the wall clock of Lean's kernel on
all of `Init`. After the six changes below, on 30 July 2026, it was about 4.1× (215.9 s against
Lean's median of 53 s). Every row was measured with identical verdicts: 57,335 checked, 12 failed,
4 exhausted, depth 93, 614 inductives, 592 recursors identical to Lean's, 0 K-flag disagreements.
(Later on 30 July a separate change took the same corpus to 57,351 checked, 0 failed and
0 exhausted; see [F-004](findings.md). The timings here predate it.)

| | 29 July | 30 July |
|---|---|---|
| Traversal steps | ~32 billion | **2.04 billion** (−94%) |
| Allocated | 156.2 GB | **37.6 GB** (−76%) |
| Peak working set | 10,697 MB | **2,383 MB** (−78%) |
| Wall clock | 456–957s | **215.9s** |
| CPU | ~480s | **194.7s** |
| vs Lean's kernel | ~9× | **~4.1×** |

## The six changes that did it

All six were found by attribution, and none was the thing that seemed likely beforehand.

| Change | Effect |
|---|---|
| Pool `Subst.Traverse`'s two per-call stacks | allocation −72% |
| Depth-aware skip in instantiation and lifting | traversal steps −33% |
| Batched beta reduction (`instantiateRev`) | steps −37%, `Instantiate1` calls −79% |
| Infer lambda telescopes in one pass | steps −68%, worst declaration −74% |
| Skip abstraction by free-variable range | **abstraction steps −99.8%** |
| Instantiate telescopes once, not per binder | steps −23%, worst declaration −51% |

The through-line is that four of them are the *same defect in different places*: doing per-binder
or per-argument what can be done once for the whole telescope. Each is quadratic in nesting depth,
and each was invisible until the right quantity was counted.

## The method, which mattered more than any single fix

Several attempts made on a hypothesis failed before any of this worked: the five listed under
"Five optimizations that did nothing", the ten-million expansion cap, and the GC heap-count
sweep. What worked was a chain of attribution, each step narrowing the last:

1. **Counts → steps.** Call counts said `Traverse` ran 123 million times; step counts said it
   visited *2 billion nodes*. A count is not a cost.
2. **Per declaration.** One **accepted** declaration,
   `WellFounded.partialExtrinsicFix₃_eq_partialExtrinsicFix`, was 92% of all traversal work — a
   477× outlier over the runner-up. This overturned the hypothesis it was built to test, and
   capping per-declaration work, as had been intended, would have turned the corpus's most
   expensive legitimate proof into a spurious EXHAUSTED.
3. **Per substitution kind.** `Abstract` was 91% of it — not beta, not lifting.
4. **Per call site.** `Infer`'s lambda case abstracted once per binder.
5. **Per productivity.** Abstraction walked 6,909,480,938 nodes for 2,028,281 rewrites —
   **0.03% productive**. That number turned "make the walk faster" into "do not take the walk",
   which is the fix that mattered.

Instantiation was measured the same way and came back **0 inert, 0 renumbered** — a perfectly
tight skip, and the remaining traversal is the ancestor spines that must be rebuilt above 280
million leaf substitutions. That is structural to eager substitution, which is also what Lean
does.

---

## The first measurement (29 July 2026)

Corpus: all of `Init`, checked from scratch by both. The export holds 57,977 declaration records.
The driver's total at the time was 57,370: the definitions, theorems and opaque constants it
checked, failed or gave up on (57,335 + 12 + 4), plus 19 axioms and quotient constants. Both
figures appear in this project's history, and they count different things. The difference of 607
is consistent with one record per inductive family, which the driver counted separately; it was
not re-counted for this revision.

| | wall clock (median) | runs | peak working set |
|---|---|---|---|
| **Lean's kernel** (`leanchecker --fresh Init`) | **53s** | 40, 42, 64, 66 | ~412 MB (sampled, not a true peak) |
| **Diesis** (JIT, default config) | **498s** | 403, 498, 650 | 1,514 / 1,540 / 2,323 MB |
| ratio of medians | **≈9.4×** | — | ≈3–5× |

The spread is wide on both sides — Lean 40–66s, Diesis 403–650s — so individual-run ratios
range from 6.1× to 16.3×. The machine was not quiesced. **The conclusion survives the noise
because the gap is an order of magnitude, not a few percent**, but the figure should be read as
"roughly 9×, somewhere between 6× and 16×" rather than as 9.4.

The 498 s here is the starting point. The 215.9 s in the summary is the same corpus one day
later, after the six changes; the record gives that one figure, with no run count or spread.

Reproduce, with the `leanchecker` binary of the Lean 4.33.0-rc1 toolchain on the path (elan
installs it under `~/.elan/toolchains/leanprover--lean4---v4.33.0-rc1/bin/`):

```bash
# Lean's kernel, replaying every constant into a fresh environment
leanchecker --fresh Init < /dev/null

# Diesis
dotnet run -c Release --project src/Diesis.Cli -- --check-export init.ndjson
```

`leanchecker` needs `< /dev/null`; with an open stdin it hangs indefinitely.

---

## Where the time went at the first measurement

The first runs allocated **156 GB in total** against an arena that retained 130 MB, with ~31,500
gen0 collections. That was the clearest signal available and it is machine-independent, unlike
wall clock on that machine. At that point its cause had not been identified; the sections below
are the search, in the order it happened.

Unary `Nat` reduction was a large part of the cost, but **not** confined to the four exhausted
declarations. Capping the numeral that may be expanded one constructor deep at ten million turned
`Init` from 57,335 checked / 4 exhausted into 53,304 checked / **230** exhausted: 226 further
declarations legitimately walked more than ten million successors and completed inside the
fifty-million-step budget that was the default then (it is 350,000,000 now). Large unary walks
were ordinary business in this corpus.

### A correction

An earlier revision of this document said that disabling the normalize-both-sides fallback
"isolates the cost" of the four declarations at 232s, or 47% of wall clock. **That attribution was
wrong.** `DIESIS_FALLBACK=0` changes three things at once: it removes the four, it removes
fallback normalization from every other declaration, and it causes 5,928 declarations to fail
early and stop consuming time. The 498s → 266s difference is the sum of all three. The cost of the
four is not isolated by that experiment, and no experiment here isolates it.

### What did work: pooling the substitution stacks

`Subst.Traverse` allocated two `Stack`s on every call, and for a term of N nodes the work stack
grows to O(N), reallocating its backing array on the way. It runs on every beta reduction and
every instantiation — roughly **10 KB per inference step**. Pooling them per nesting depth (it
re-enters itself: `Instantiator` lifts its argument, and `Lift` is another traversal) gave, on the
full corpus with every verdict identical:

```
allocated   156.2 GB -> 40.8 GB   (-74%)
CPU                    -12%       (same-binary A/B, 153.0s -> 134s on a 20k subset)
```

`SpineHead` removed a further 15 million allocations by answering "is the head a recursor /
constructor" without building the argument list that nearly every caller then discarded.

**Full corpus, same machine state, verdicts identical in both:**

| | allocated | CPU | wall | peak working set | gen0 |
|---|---|---|---|---|---|
| pooled | **37.3 GB** | 381.4s | 374.3s | 3,574 MB | 10,929 |
| not pooled | 132.6 GB | 440.9s | 459.7s | **2,266 MB** | 26,580 |

The allocation figure is deterministic and is the one to trust. The timing difference is a single
pair on a machine later measured swinging 80% run to run, so treat −13% CPU as suggestive rather
than established.

**Peak working set got worse, by 58%, and that is not a mistake.** Allocating less means collecting
less often — 10,929 gen0 collections against 26,580 — so more floating garbage sits uncollected at
any instant. Allocation rate and peak footprint pull in opposite directions here, and the earlier
"workstation GC is 4× worse" result is the same effect misread as a property of the collector.

**How it was found matters more than the fix.** Exact call counts, not sampled bytes.
`GC.GetAllocatedBytesForCurrentThread` is quantised to the thread's allocation context, so short
spans read low and the arithmetic did not close — 47.5 GB over one long span against 26.1 GB
across its parts. Counting calls is exact, and it was a count that ruled `SpineOf` *out*
(74.5M × ~74 bytes = 5.5 GB) and pointed at something costing kilobytes per call.

### The measurement had to be fixed first

Wall clock on that machine swung **403–957s across identical runs** — far more than any effect
being tested. Four earlier optimizations were judged against that noise, which is why they looked
like no-ops in one direction and wins in another. Two changes fixed it:

- **CPU time** is reported alongside wall clock and was stable to ~2%.
- **Every optimization is switchable at runtime** (`DIESIS_NOPOOL`, `DIESIS_ROLLBACK=0`,
  `DIESIS_FALLBACK`, `DIESIS_LIMIT`), so a comparison happens inside one binary and one
  machine state instead of across two builds.

Even then, a single before/after pair is not enough: the substitution memo below measured −25% CPU
on its first run and nothing at all across three interleaved pairs. **Interleave, take medians,
and distrust n=1.**

### Five optimizations that did nothing

Recorded so they are not retried. All were measured on the full corpus with verdicts confirmed
identical, against a 156.2 GB / ~950s baseline taken on the same machine in the same session:

| Attempt | Result |
|---|---|
| Workstation GC instead of server | **4× worse memory** — 6,185 MB against 1,583 MB. Fewer collections at this allocation rate means more floating garbage |
| `SpineOf` right-sized rather than grown-and-reversed | 159.2 GB — no measurable change |
| Successor counter as `long` rather than `BigInteger` | no measurable change |
| `NatLit(v-1)` on a machine word rather than `BigInteger` | 159.1 GB — no measurable change |
| Memoizing `Lift` and `Instantiate1` on the arena | **`Traverse` calls −72% at a 62% hit rate, and CPU unchanged**: interleaved medians 132.7s against 131.3s. Reverted |

The memo is the most instructive of these. It did exactly what it was designed to do — 123.6 million
traversals became 34.7 million — and bought nothing, because the traversals it eliminated are on
terms of two or three arguments and walking one costs about what a tuple-keyed dictionary lookup
costs. It also *raised* allocation slightly and added two dictionaries with a rollback-invalidation
obligation. **A count is not a cost.**

Before the pooling above, the only change that reduced allocation (to 79.6 GB) was the ten-million
expansion cap, and it did so by *not doing correct work* — it broke 4,031 declarations.

### GC heap count — a trend that was drift

The machine has 32 cores, so server GC runs 32 heaps while the checker is single-threaded. A
sequential sweep of `DOTNET_GCHeapCount` looked decisive:

```
default(32)  134.9s CPU
heaps=8      138.5s
heaps=4       83.9s
heaps=2       69.0s
```

A clean monotonic trend, with a plausible mechanism — every one of ~11,000 gen0 collections
coordinating 32 GC threads for a mutator that uses one. **It did not replicate.** Interleaved:

| pair | default(32) | heaps=2 |
|---|---|---|
| 1 | 121.7s | 121.6s |
| 2 | 105.6s | 88.6s |
| 3 | **67.6s** | 88.1s |

The sweep ran in the order 32, 8, 4, 2 and the machine got quieter as it went. **A monotonic trend
across a sequential sweep is indistinguishable from drift**, and the only defence is to interleave.
Default heap count is kept; working set was in fact slightly worse with two heaps.

### The measurement environment was the limit

CPU time was stable to 2% earlier in the session (136.9 / 137.8 / 135.1s) and later swung
**67.6–121.7s for identical configuration** — 80%. Nothing in the kernel changed between those; the
machine did. Timing differences smaller than about 2× could not be established there, which is why
the claims in this document lean on allocation, a deterministic count, rather than on the clock.

### Two reductions that barely moved CPU

Before the six changes, two large, deterministic reductions produced almost no change in CPU:

| Change | Effect on counts | Effect on CPU |
|---|---|---|
| Pool traversal stacks | allocation −74% | −12% |
| Memoize substitution | traversals −72% | **0%** |

So at that point the workload was **neither allocation-bound nor traversal-count-bound**, and
call counters could not say what dominated: they measure how often, not how long. The gap to
Lean's kernel was still ~9×, and these two had moved it by roughly a tenth of that. What found the
rest was counting traversal *steps* per declaration and per call site, as described under "The
method" above.

### What was left on 30 July 2026

The profile after the six changes:

```
Instantiate    1,735,555,219 steps   (85%)   13.8% productive, 0 inert, 0 renumbered
Instantiate1     292,293,552
Lift             157,820,725
Abstract          14,776,998
intern probe   1,743,639,033 steps           1.25 per call — the table is healthy
```

Instantiation was 99% of traversal and its skip test is provably tight: every bound variable it
reaches is a target. The 86% of nodes that are not leaves are the spines that must be rebuilt to
replace those leaves, which eager substitution requires by construction. Removing that needs a
different term representation — lazy or explicit substitutions — which Lean does not use either,
so it is a research change rather than an optimization.

The remaining ~4× against Lean was therefore not another quadratic. The likely candidates are
constant factors: hash-consing every rebuilt node, cache-miss behaviour on a chunked arena, and
C# against C++. Which of them it is has **not been established**. That needs a sampling CPU
profiler (`dotnet-trace` with speedscope, or PerfView) on a quiet machine, which this
investigation did not use.

---

## Scaling, at the first measurement

| | `Init.Core` (3,268) | `Init` (57,370) | factor |
|---|---|---|---|
| Lean's kernel | ~1s | 53s | ~50× |
| Diesis, 29 July | 0.6s | 498s | ~830× |

The declaration count grows 17.6×, so neither side is linear in count — `Init`'s declarations are
larger. But Lean absorbed that at ~50× and Diesis took ~830×. After the six changes the `Init`
figure was 215.9 s; `Init.Core` was not timed again, so there is no second row.

`Init.Core` is not a useful comparison on its own — at one second, `leanchecker` is dominated by
process startup and `.olean` loading, and Diesis is nominally *faster* there. The number that
matters is how each grows, and Diesis grew much worse. Part of that was the four pathological
declarations, which do not exist in the smaller corpus, and part was the quadratic telescope
handling the six changes removed. Whether anything else is superlinear is **not established**,
and finding out means profiling rather than reasoning — this project's record on reasoning about
its own hot paths is poor.

---

## What the comparison does and does not include

Stated because it is easy to oversell in either direction.

**Favours Diesis:**
- Its figures exclude the 4.8s spent parsing 332 MB of NDJSON, which is reported separately.
  `leanchecker` loads memory-mapped binary `.olean`, so its figure includes its own load.

**Favours Lean:**
- Diesis computed an **axiom closure for every declaration**. `Environment.replay` does not.
- Diesis **regenerates every recursor and compares it** against the exported one. Lean's
  kernel generates recursors when adding an inductive but has nothing to compare against.
- Diesis **rolls the arena back** after each declaration — 9% measured.
- Diesis tracks diagnostics Lean has no equivalent of.

**Neither:**
- `leanchecker` is Lean code driving the C++ kernel through `Environment.replay`, so its number
  carries Lean-side overhead and is **not a pure C++ kernel figure**. It is the standard
  tamper-check tool shipped with Lean, which makes it a reasonable reference.
- Both are single-threaded. Diesis has no parallel checking, so this is like for like. A parallel
  figure, if one ever exists, must not be quoted against another kernel's single-threaded one.

**Methodology gaps, stated rather than hidden.** A sound comparison needs at least three runs
with median and spread, on a quiesced machine, with the cache state controlled. There are three
runs of Diesis and four of Lean at the first measurement, and the medians are reported — but the
machine was running other work throughout and the spreads show it: 40–66s for Lean (±25% of
median) and 403–650s for Diesis (±25%). The 215.9 s after the six changes was recorded as one
figure with no spread. Peak working
set varied 1.5–2.3 GB across identical Diesis runs, which is server-GC heap sizing rather than
anything the kernel did. Cold-cache control was not attempted. The order of magnitude is safe;
the second digit is not. Redo this on a quiet machine, on a current toolchain, before quoting
any ratio from this document.

---

# 10 December 2026: removing avoidable work, on Lean 4.36

Measured on 10 December 2026 on Linux x86-64 (Intel Xeon Gold 6130, 64 logical CPUs, shared),
.NET SDK 11.0.100, exports of Lean 4.36.0 made with `lean4export` 3.1.0. The machine was running
other jobs throughout: its load average was between 22 and 230. So every timing below is a
comparison made **side by side**, the two binaries started together on the same input, or is
stated as one-off, and the deterministic counters (reduction steps, substitution node visits,
call counts) carry the argument wherever the timings are close. Base is commit `185c0ca`.

The inputs: `Init`; a closure of 17,974 Mathlib declarations exported for five slow ones
(`SheafOfModules.instHasColimitsOfShapeOfPresheafOfModulesObjFunctorOppositeRingCatIsSheaf`,
`AlgebraicGeometry.Spec.sheafedSpaceMap_comp`,
`CommRingCat.instCreatesLimitRingCatForget₂RingHomCarrierCarrier`,
`AlgebraicGeometry.LocallyRingedSpace.comp_ring_hom_ext`,
`CategoryTheory.MonoidalCategory.ofBifunctor.Pentagon.firstMap`; "the closure" below); the
first 75,000 declarations of Mathlib (revision `fc4f59e5`); and the Arena's tests.

## Result

| | Base `185c0ca` | After | |
|---|---|---|---|
| `Init`, CPU (side by side) | 152.7 s | **108.6 s** | −29% |
| `Init`, wall clock | 150.7 s | 106.4 s | |
| `Init`, reduction steps | 233,157,063 | 74,953,316 | −68% |
| `Init`, substitution node visits | 501,548,323 | 421,612,224 | −16% |
| `Init`, peak resident memory | 446,284 KB | 445,300 KB | same |
| Closure, CPU (side by side) | 412.9 s | **74.4 s** | 5.5× |
| Closure, reduction steps | 1,040,406,028 | 72,784,827 | −93% |
| Closure, substitution node visits | 1,583,034,679 | 361,325,805 | −77% |
| Closure, peak resident memory | 475,536 KB | 290,328 KB | −39% |
| Mathlib, first 75,000 declarations, checking time (one after the other) | 1,136.8 s | **231.2 s** | 4.9× |
| Mathlib prefix, reduction steps | 1,648,856,917 | 247,127,106 | −85% |
| Mathlib prefix, substitution node visits | 2,747,698,287 | 1,074,359,429 | −61% |
| Mathlib prefix, peak resident memory | 6,661,536 KB | 5,985,628 KB | −10% |
| Arena, total time of 269 runs | 1,122 s | 910 s | |
| Arena, correct / wrong / declined | 237 / 0 / 3 | 238 / 0 / 2 | |

Lean's kernel (`leanchecker --from-export`) took 62.4 s wall clock and 311,596 KB on the closure,
measured once. On the Mathlib prefix both commits check 72,893 declarations and reject the same
308 with the same messages, all from the checks on inductive types and present at base. Loading
the whole Mathlib export took 218 s and 242 s in those two runs, before the reader change.
Every verdict is the same as at base except `perf/magma-list-deep-n36`, which base stopped at
its step budget and which is now accepted in 66 s (the Arena allows 360). The `Init`, Arena and
Mathlib-prefix runs used commit `c2dd0e0`; the reader change after it does not affect verdicts.
No speed was bought with memory: peak resident memory fell or stayed the same everywhere.

**All of Mathlib**, at `45886a5`, measured once at a load average of 60 to 80: 5,932 s wall clock
(320 s loading, 5,609 s checking), 5,679 s of CPU, 7,046,384 KB peak resident memory, 3.29
billion reduction steps. 703,975 declarations checked, 10,838 rejected, none stopped by the
budget. The rejections are the inductive-type defect seen in the prefix, and the list of root
failures is the one the base run (`185c0ca`, started earlier the same day and still running)
reports, less one: `AlgebraicGeometry.Proj.awayι_comp_map`, which base stopped at its step budget
and which is now accepted in 98.8 s and 216,607,011 steps, the largest single declaration. The
base run had reached 550,000 declarations after about 3.6 hours. The Arena allows 4,120 s for
Mathlib and Lean's kernel takes 3,029 s there; on this loaded machine Diesis took 1.44 times the
limit. Declarations over one second account for 764 s of the 5,609; the rest is spread thinly.

## Where the time went at base

Three things Lean 4.36's kernel does and base Diesis did not accounted for most of the work:

- **Universe substitution into unfolded constants**: 72% of `Init`'s reduction steps
  (166,881,858 of 233,157,063) were spent substituting universe levels into a constant's value,
  over 6,755,987 calls, most of them repeats of the same constant at the same levels.
- **Inference that checks inside equality**: Lean infers types without checking them when
  definitional equality needs a type (proof irrelevance, eta, unit-like types). Diesis checked
  every argument there too, which on the closure tripled the reductions.
- **Reduction without delta**: `WhnfCore` was recomputed for the same term each time equality
  met it.

The profiles were taken with `dotnet-trace` (sampled thread time, viewed as Speedscope). Two
cautions came out of using it. The sampler over-weights native code: it put an emptied
`Dictionary` (a `memset`) at 22% of the closure, and counting the bytes it zeroed showed about
1% of the run. And on a loaded machine a single timing says little: one binary's CPU time on `Init`
ranged from 126 s to 175 s between runs made at different times.

## The changes, one commit each

| Commit | Change | Measured effect |
|---|---|---|
| `c46906e` | Cache a constant's value with its universe arguments substituted, keyed by the constant term (Lean's `m_unfold`), and memoise shared subterms within one level substitution (Lean's `replace_rec_fn`) | `Init`: reduction steps 233.2 M → 85.8 M, level-substitution steps 166.9 M → 19.5 M; closure: steps 1,040 M → 298 M; `magma-list-deep-n21` with the cache off and on in one binary: 15.2 s → 10.5 s |
| `0add226` | Empty the substitution memo in constant time, by stamp, instead of clearing a `Dictionary` | `Init` allocation 5.0 GB → 4.0 GB; `magma-list-deep-n21`, interleaved: 12.9 and 12.1 s → 9.7 and 10.2 s |
| `153c114` | Infer without checking inside equality, as Lean's `infer_type` does | Closure: steps 298 M → 104.7 M, node visits 1,583 M → 482 M, `WhnfCore` calls 89.5 M → 26.3 M, CPU 458 s → 175 s (one binary, on then off, at load ~200); `Init`: steps 85.8 M → 79.0 M, CPU unchanged within noise |
| `078e7d1` | Empty the level-substitution memo in constant time | Removes 4.47 billion bucket slots zeroed on the closure and 4.05 billion on `Init`, counted with an instrumented build; the time saved is within the noise of side-by-side runs |
| `1b45758` | Find rolled-back intern slots by comparing slot values, without reading nodes | `RollbackTo`'s own time on the closure, traced side by side: 13.7% of 263 s → 7.9% of 221 s |
| `c2dd0e0` | Cache `WhnfCore` results (Lean's `m_whnf_core`) | One binary, on and off side by side: closure steps 104.7 M → 72.8 M, CPU 151.8 s → 133.4 s; `magma-list-deep-n21` 14.6 s → 7.8 s; `Init` steps 79.0 M → 75.0 M, CPU the same |
| `45886a5` | Decode each distinct property name in the export once | `Init` reader allocation 1.7 GB → 0.5 GB, load median 15.7 s → 13.8 s over three paired runs; closure 0.6 GB → 0.2 GB, 5.8 s → 5.1 s |

Why each is sound, briefly; the commit messages and tests give the detail.

- The unfolding cache is keyed by the constant term, which carries its universe arguments, and
  is emptied with the other term caches before a rollback reuses ids. A test builds two
  declarations whose terms reuse a rolled-back id and fails if the cache survives the rollback.
- Unchecked inference never answers a checked request: the two have separate caches, as Lean's
  `m_infer_type[2]`, and the unchecked one is used only where Lean uses `infer_type`. A test gives
  equality an ill-typed term that unchecked inference types, and requires the declaration using
  it to be rejected.
- A cheap `WhnfCore` result is never stored, so a full call cannot stop where a cheap one did;
  a full result answers a cheap call, as in Lean. Tests fail if cheap results are stored or if
  the rollback leaves entries.
- Rollback deletion relies on the intern table shifting entries back rather than leaving
  tombstones, so a scan from the home slot to the first empty one finds the entry.
- A property-name slot answers only when its bytes match.

## Tried and dropped

- **Storing every term `WhnfCore` passes through**, as Lean's recursion does, not only the first:
  node visits on the closure fell 0.9% and peak memory rose 35 MB; not kept.

## What is left

On the closure, after these changes, the profile is: substitution (`Subst.TraverseCore`) 33% of
samples, almost all of it beta reduction in `WhnfCore`; `RollbackTo` 8%; hash-consing (`Mk`) 7%;
`SpineOf` 4%; level substitution 4%. Beta reduction substitutes eagerly and rebuilds the spine
above every replaced variable, as Lean's `instantiate` does; Lean pays for it in C++ with
pointer-identity sharing instead of a hash-consed arena. Rollback still deletes each discarded
term's intern entry one at a time.

`corner-cases/eta-struct-major-no-whnf` and `-and-no-whnf`, on which Lean's kernel does not
terminate either, now take 86 to 92 s instead of about 60 s to reach the step budget: each step
of their endless loop is now a cache hit and a spine rebuild, so the same budget buys more
iterations. Both are declined before and after; the Arena allows 60 s for them.

The reader took 218 to 320 s to load all of Mathlib (107 million terms) in these runs, at
different machine loads, before and after `45886a5`; that change was measured side by side on
`Init` and the closure only. On the closure, rollback deletes 49.5 million intern entries and
reads 41 million nodes for the backward shift that moves only 0.88 million of them; keeping the
table in insertion order through growth would let a newest-first rollback skip those reads.

## 11 December 2026: all of Mathlib inside the Arena's time and memory

Measured on 10 and 11 December 2026 on the same machine (Intel Xeon Gold 6130, two sockets, two
NUMA nodes of 32 logical CPUs, shared; load average between 12 and 290 during these runs). Base is `2e000c7` (`release-candidate`); after is `54b6de0`. Same inputs as above,
plus the first 100,000 declarations of the Mathlib export ("the prefix": 15,152,707 terms, 97,877
declarations checked).

Two things made timings on this machine comparable at all. Every comparison is **side by side**:
the binaries start together on the same input. And both are bound to **one NUMA node** with
`numactl --cpunodebind=N --membind=N`: unbound, the same pair of binaries differed by up to 25% in
either direction depending on where the scheduler put them. The deterministic counters
(substitution node visits, intern probe steps, call counts) back every claim where timings are
close. The full Mathlib runs were meant to imitate the Arena's runner: 8 CPUs
(`AllowedCPUs=16-23`), memory from one node, and a 16 GB cgroup limit (`MemoryMax=16G`), which
.NET also reads as a 12 GB heap limit. Correction of 12 December 2026: `AllowedCPUs` on a user
unit does nothing on this machine (the cpuset controller is not delegated to the user manager;
`nproc` inside such a unit prints 64), so these two runs were not confined to 8 CPUs and the
collector did not run 8 heaps. The memory limit and the node binding were in force, and the two
runs were made the same way, so the comparison between them stands.

### Result

| | Base `2e000c7` | After `54b6de0` | |
|---|---|---|---|
| Mathlib, wall clock (8 CPUs, 16 GB) | 4,602 s | **3,303 s** | −28% |
| Mathlib, loading / checking | 195 s / 4,405 s | 224 s / 3,078 s | |
| Mathlib, peak resident memory | 7,920,860 KB | **6,463,212 KB** | −18% |
| Mathlib, verdict | accepted, 714,712 checked, 0 failed | accepted, 714,712 checked, 0 failed | same |
| Mathlib, substitution node visits | 17,673,047,516 | 15,618,905,453 | |
| Mathlib, intern probe steps | 16,896,873,722 | 10,554,843,725 | |
| Prefix, CPU (side by side) | 416.2 s | 270.7 s at `3ea8d55`, then −10% to `54b6de0` | about −41% |
| Prefix, peak resident memory | 1,000,236 KB | 785,020 to 826,568 KB | −17% to −21% |
| `Init`, CPU (side by side, twice) | 87.9 s, 88.9 s | **60.3 s, 59.5 s** | −32% |
| `Init`, wall clock | 74.8 s, 75.9 s | 47.3 s, 47.0 s | |
| `Init`, peak resident memory | 494,276 KB, 492,080 KB | 432,124 KB, 437,088 KB | −12% |
| Arena, 269 runs: exit status | as `r2` | identical to `r2` for every test | |
| Arena, total time of 269 runs | 1,480 s (`r2`, not side by side) | 971 s | |

The two full runs were made one after the other, not side by side, and the machine was busier
for the second: load average about 20 during the base run and rising to 190 to 290 during the last
part of the run after. So 3,303 s is an upper bound for this machine, and the reduction is at least
what the table shows; CPU time fell from 4,578 s to 3,287 s and allocation from 83.7 GB to
71.8 GB. Both runs accept the same 714,712 declarations and reject none. Declarations over one
second: 236 taking 927 s before, 168 taking 654 s after; the largest, about 216 million node
visits, is unchanged in work. The Arena allows 4,120 s, and Lean's kernel takes 3,029 s on the
Arena's runner. That runner's processor is not known here, so whether 3,303 s on this 2017 Xeon
at 2.1 GHz is inside the limit there is an estimate, not a measurement: it is if the runner is no
more than about 25% slower per core. Peak memory is 6.5 GB of the 16 GB, with the
collector's 8 heaps.

The base's own complete run on the same day (`mathlib436-m6`, unrestricted CPUs, load average
100 to 237) took 6,423 s wall clock (371 s loading, 6,050 s checking) and 8,029,656 KB; an
intermediate commit (`3ea8d55`) run with the runner's limits at load 25 to 80 took 3,608 s
(260 s loading, 3,347 s checking) and 7,751,224 KB. All three accepted the same 714,712
declarations.

### Where the time and memory went at base

A sampled profile of the prefix at base: substitution (`Subst.TraverseCore`) 31% of the samples,
deleting rolled-back intern entries (`RollbackTo`) 12%, hash-consing (`Mk`) 11%, universe
substitution 5%, renting and returning pooled arrays 4%, the binder-name dictionary 2%. Comparing
binder telescopes (`IsDefEqBinder`) was 39% inclusive: it instantiated both whole remaining bodies
at every binder. After loading all of Mathlib at base the arena tracked 3.95 GB: 2.05 GB of nodes,
1.0 GB of intern table, 0.41 GB of free-variable bounds that were all zero (loaded terms are
closed), and about 0.46 GB of binder names in a dictionary beside the arena. `HeightOf` allocated
12 GB of a full run's 66 GB for heights nothing reads.

### The changes, one commit each

Each row is a side-by-side run on the prefix, bound to one NUMA node; the commit messages give the
soundness argument and the test that fails if the invariant is broken.

| Commit | Change | Measured effect on the prefix |
|---|---|---|
| `a8f8d0b` | Compute a definitional height only for a regular definition, the only kind whose height lazy delta reads | Allocation 7.8 → 6.3 GB; counters identical |
| `b4734c3` | Keep lambda and forall binder names in the node's unused third word, outside identity | Peak memory 1,022,580 → 943,768 KB |
| `d3d0dba` | Give a node block a free-variable array only when one of its nodes has a free variable | Peak memory 943,768 → 845,016 KB; Mathlib: free-variable arrays 438 → 30 MB |
| `38e3c8f` | Compare a binder telescope at once, as Lean's `is_def_eq_binding` | Node visits 1,624 M → 1,415 M, probe steps 1,845 M → 1,690 M, CPU 349.3 → 335.9 s |
| `34f3b7b` | Keep the intern entries of terms made since the open mark in a table of their own | CPU 410.0 → 318.6 s (−22%), probe steps 1.69 G → 1.07 G; peak memory +75 MB |
| `56054da` | Instantiate from the caller's arguments without copying them into a pooled array | CPU 318.6 → 316.2 s |
| `3ea8d55` | Take application spines from a stack owned by the checker instead of a locked pool | CPU 252.5 → 240.6 s (−4.7%) |
| `884a7ed` | Allocate node blocks and intern tables pinned and advise them for 2 MB pages | CPU 238.4 → 223.7 s (−6%), peak memory 917,128 → 814,148 KB (−11%) |
| `5ac5f16` | Look at an application's head before building its spine in `WhnfCore` and `TryQuot` | Spines built 241.6 M → 113.0 M; CPU 197.2 → 194.3 s |
| `66967f1` | Return a term a substitution leaves alone before setting up the walk | CPU 196.7 → 193.0 s and 194.3 → 190.4 s; counters identical |
| `54b6de0` | Keep the types of constant instances from one declaration to the next | Level-substitution calls 7.14 M → 5.10 M; CPU 193.0 → 191.1 s and 190.4 → 189.3 s |

CPU times differ between rows because the machine's load changed between pairs; only the pair in
one row compares. From `3ea8d55` to `54b6de0`, multiplying the pairs: about −10% CPU on the prefix.

Huge pages need a word. The intern table and the nodes are read at random addresses, so nearly
every probe also misses the processor's address-translation cache with 4 KB pages. Linux gives
2 MB pages to anonymous memory only where the program asks (`transparent_hugepage=madvise`, the
common default), and the .NET collector does not ask. In one binary, pinned arrays without the
advice against pinned arrays with it: 230.1 s against 209.4 s; a running check showed 381 MB of
its 846 MB resident in 2 MB pages. Pinning alone also lowered peak memory by about 100 MB. On an
operating system or kernel without the call the arrays are allocated as before. This adds a
P/Invoke of `madvise` to `Diesis.Core`; it uses no unsafe code.

### Tried and dropped

- **Reading each node once per traversal visit** (one `ref readonly` read instead of several
  accessor calls): CPU 249.5 s against 248.7 s; not kept.
- **Reusing the node when a rebuilt node's children are unchanged**, in substitution and universe
  substitution: 1.7% fewer intern calls on `Init`, no CPU difference; not kept.
- **Not pushing children the substitution will skip** (rebuilding from the node instead): node
  visits −14%, CPU 254.5 s against 257.5 s; the time is in memory reads, not in the stack. Not
  kept.
- **Garbage-collector settings**, with the prefix at `3ea8d55`: the default server collector
  241.3 s and 916,024 KB; 8 heaps 240.3 s and 1,338,392 KB; workstation 238.0 s and 1,418,364 KB;
  workstation concurrent 238.3 s and 1,320,008 KB. Time within 1.5%; the default uses the least
  memory. Kept as it is. With 8 CPUs, as on the runner, the server collector runs 8 heaps, which
  on the prefix cost about 0.4 GB of peak memory against 32.
- **Fusing an unfolding with the beta reduction that follows it**, suggested in a review: not
  tried. It would skip the `WhnfCore` cache lookup of the unfolded application and so could
  return a different reduct, and so take a different path through definitional equality, than
  Lean's order does.

### What is left

On the prefix at `884a7ed`, sampled: substitution 21%, intern probing 16%, `Mk` 9%, universe
substitution 6%, `SpineOf` 5% (halved since), reading the export 7%. Inclusive, definitional
equality is two thirds of the time, proof irrelevance (inferring both sides' types) 40% of it.
Further candidates, not measured: caching an application's head in the unused third word of
`App` nodes; skipping the fresh local in a telescope when neither body uses it, as Lean does;
instantiating universes only in the part of a constant's type an unchecked application keeps.
The scratch intern table keeps its largest size between declarations (on Mathlib the intern
tables tracked 1,280 MB against 1,024 MB at base).

## 11 December 2026 — application spines

At `4cbc58c`, a fresh `dotnet-trace` profile of the 100,000-declaration Mathlib prefix attributed
23.7% of samples to the substitution traversal itself, 14.4% to intern probes, 7.8% to interning
outside the probes, 6.5% to term traversal for universe substitution, and 2.8% to collecting
application spines. Reading the export accounted for 10.3% including callees.

Application nodes now keep their non-application head in their existing third word. The arena
copies it from the function child as it derives the node's flags. Head tests in weak-head
reduction and lazy delta can read it without walking the spine. Delta and iota collect arguments
only after finding a candidate, and the iota constructor test needs only the head. The cached
head comes from a descendant, so it is valid for the life of the node. Rollback discards the node
with its metadata and a reused id gets a newly derived head. Intern keys and node size are
unchanged.

Paired runs used .NET SDK 11.0.100 on the shared Xeon Gold 6130. Each side had eight physical
cores on the same NUMA node, memory bound to that node, and a 16 GiB cgroup memory cap. CPU is
user plus system time and RSS is in KiB. Load is the range of the machine's one-minute average.

| Export | Load | CPU seconds, base → after | Wall seconds, base → after | Peak RSS, base → after |
|---|---|---:|---:|---:|
| Mathlib, first 100,000 declarations | 33.92–66.18 | 310.81 → 289.06 | 308.74 → 286.94 | 778,800 → 780,824 |
| Mathlib prefix, CPU sets swapped | 44.91–67.06 | 298.52 → 283.98 | 296.99 → 282.83 | 777,700 → 779,744 |
| Init | 32.51–34.83 | 77.08 → 70.89 | 74.87 → 68.70 | 415,620 → 412,572 |
| Init, CPU sets swapped | 37.66–64.85 | 90.12 → 85.58 | 87.76 → 83.34 | 416,784 → 415,900 |

On the prefix, the checker collected 100.9 million spines, down from 113.0 million. Substitution
visits, intern probe steps and reduction steps were identical. The 269 small Arena cases matched
the baseline test by test, including both timeouts. Init accepted 57,938 checked declarations
and matched the same 604 recursors by identity, with three more matching by definitional equality.

### Compact application records

The Mathlib prefix contains 12.9 million application records in the compact form emitted by
`lean4export`. The reader can recognize that exact layout and parse the three indices in one
pass. It resolves the references and defines the expression index with the same validation as
the general reader. Other layouts, including differing property order, spacing and escaped
property names, continue through the general parser.

The base for these pairs already caches application heads. The first two pairs used `--show`
to measure loading apart from checking and printed identical results. The Init pair checked
the whole export and retained identical declaration and recursor counts.

| Export | Load | CPU seconds, base → after | Wall seconds, base → after | Peak RSS, base → after |
|---|---|---:|---:|---:|
| Mathlib prefix, loading | 44.46–58.75 | 41.12 → 26.23 | 41.59 → 26.48 | 713,200 → 731,160 |
| Mathlib prefix, loading, CPU sets swapped | 61.93–62.33 | 38.56 → 18.73 | 37.79 → 17.83 | 712,012 → 749,964 |
| Full Mathlib, loading | 37.89–60.69 | 213.00 → 129.11 | 212.26 → 130.70 | 4,812,092 → 5,029,968 |
| Init, loading and checking | 56.19–66.33 | 85.12 → 78.46 | 82.99 → 75.98 | 414,584 → 422,092 |

On that Init pair, loading took 13.5 s before and 8.2 s after. The 269 Arena cases matched the
baseline test by test.

### Experiments dropped

- Skipping inert subtrees before consulting the substitution memo took 82.95 s CPU on Init
  against 82.51 s with the original memo path.
- Collecting spines in one walk and indexing the collected arguments in reverse took 283.42 s
  CPU on the Mathlib prefix against 284.11 s. The small difference was within run variation.
- Probing the scratch intern table first saved 2–3% CPU in two Init pairs, but took 273.17 s
  CPU on the Mathlib prefix against 269.47 s with the main table first.

## 11 December 2026 — third pass

Base `b75b20b`. Fresh `dotnet-trace` profiles of the base on the Mathlib prefix, `Init` and cedar.
On the prefix, substitution's own traversal was 25.8% of the samples, intern probes 15.4%,
interning outside the probes 8.5%, and universe substitution 21.4% inclusive: 8.1% unfolding
definitions, 7.3% instantiating the types of constants, 4.2% the constructor type in the
inference of a projection. On the 17,974-declaration closure of five slow Mathlib declarations,
which Lean's kernel had checked in 62.4 s, the base took 50.6 s wall clock, so the slowest
declarations show no algorithmic gap against Lean; the time is spread over many declarations.

Pairs were run as in the previous section: each side on eight physical cores of one NUMA node
(CPUs 0–7 and 8–15, or 16–23 and 24–31), memory bound to that node, a 16 GiB cgroup cap, the two
started together on the same input. CPU is user plus system seconds.

| Commit | Change | Paired measurement (CPU seconds, base → after) |
|---|---|---|
| `7c69cfe` | The check that a declaration's universe parameters are declared enters only subterms flagged as holding a universe parameter, a universe metavariable or a metavariable, and keeps its visited set (stamped) and stacks from one declaration to the next | against the base: cedar 117.73 → 114.35, Mathlib prefix 196.39 → 192.82; with a since-dropped change on both sides: cedar 118.61 → 115.84, 126.97 → 121.93, and 145.62 → 139.02 with the sides swapped. Counters identical |
| `fc0b77f` | Universe substitution that gives every parameter as itself returns the term without rebuilding it (a declaration with parameters `u v` using a constant declared with the same names at `.{u, v}`) | cedar 108.24 → 106.80 and, sides swapped, 117.71 → 115.43; Mathlib prefix 203.37 → 201.24. On the prefix, 366,344 substitutions skipped and universe-substitution steps 177.1 M → 157.8 M; other counters identical |
| `3587732` | The inference of a projection takes the constructor's type at the structure's universes from the constant-type cache instead of instantiating it each time, and instance types that involve terms made since the open mark are kept for the rest of the declaration | Mathlib prefix 249.17 → 231.17 and, sides swapped, 261.56 → 256.51 (load 41–94); cedar 142.57 → 131.39; `Init`, sides swapped, 69.31 → 68.07. On the prefix, universe-substitution steps 157.8 M → 125.4 M; other counters identical |
| (this commit) | The checked types of compound closed terms older than the open mark, and the pairs of such terms found definitionally equal, are kept from one declaration to the next (only positive answers; only types found by checking) | `Init` 97.35 → 90.50 and, sides swapped, 99.68 → 90.07; cedar 189.77 → 181.27; Mathlib prefix 350.09 → 330.50 and, sides swapped, 330.21 → 330.50 (load 128–167 throughout). Peak RSS within the pairs' spread (prefix 801 → 788 MiB, 799 → 821 MiB). Verdicts and `Init` counts identical |

How much of the work repeats across declarations was measured with a throwaway instrumented
build before the last change. Of the inferences, reductions and comparisons of closed terms
older than the open mark that missed the per-declaration caches, the ones repeating a query
answered in an earlier declaration took 27 s of 113 s spent checking `Init` and 39 s of 419 s
on the Mathlib prefix, inference the largest part. Keyed by content instead of id, so that
closed terms rebuilt in every declaration count too, the bound is 73 of 131 s on `Init` (58 s of
it definitional equality inside about 760 generated `_proof_` lemmas over arrays and vectors)
and 66 of 416 s on the prefix. No caching of this kind can give an order of magnitude: the
rest of the time is spent on terms under binders, whose free variables belong to one
declaration. A content-keyed cache would need its keys kept outside the rolled-back scratch
and compared structurally on a hit, and is not attempted here.

Tried in this pass and dropped, each below the noise of the pairs or worse:

- Array-backed work and result stacks for the substitution traversal (8 bytes a work item
  instead of 12): Mathlib prefix −1.4%, +1.3%, −0.4% over three pairs.
- Keeping instantiated constant values (the unfold cache) across declarations when the value
  is older than the open mark: 10.8 million hits on the prefix saved 7.8 million of 1.4 billion
  traversal steps, and the pair was 1.6% slower with 30 MiB more.
- Keeping the types of every closed term, constants included (the last change without the
  restriction to compound terms): `Init` gained as much or more, but the prefix none, with
  56 MiB more peak memory in its pair.
- Emptying the per-declaration caches by capacity instead of by `Dictionary.Clear`, which the
  sampler put at 3.5% of `Init` and cedar: no change (60.06 → 60.30, 63.57 → 61.35 swapped),
  the sampler's known over-weighting of native memset.
- Memoising multi-argument substitution only after a visit count, as single-argument
  substitution does: `Init` traversal steps 414 M → 500 M and probe steps 247 M → 280 M.

## 11 December 2026 — checking on several threads

*Correction: the runs of this section were not confined to the cores it names. The processes
could use every CPU of the machine. See the section "the runs that were not pinned" below
for what that leaves standing.*

Base `334b12d`. Everything before this section made one thread do less. On all of Mathlib that
thread spends 3,398 s checking declarations whose checks do not depend on each other's
*results*, only on each other's *statements*, so this change checks them on several threads
(`--jobs N`, [design](design.md), section 11): one thread admits the inductive types, the
quotient and the built-in constants in file order and registers every other declaration
unchecked; the terms and the environment are then frozen; and each thread checks registered
declarations, taken one at a time in file order, in its own fork of the term arena, seeing only
the constants that come before the declaration in the file. Several threads can only conclude
"accepted". Any other end is discarded and the file is checked again on one thread, which
remains the reference and the default. (The first pass described here admitted inductive
types against declarations that were only registered. That was a fault, repaired on
12 December: see "admissions that read only what was checked" below, which also replaces the
times of this section and the next ones for runs on several threads.)

Pairs as before: the base on one thread against this change on N threads, each side on N
physical cores of one NUMA node (node 0, memory bound to it, a 16 GiB cgroup each), started
together on the same input. The machine's one-minute load was between 110 and 168 throughout.
Check is the time from the end of reading to the verdict; wall and CPU are the whole run,
reading included (reading is not changed here: 21 s of the prefix, 11 s of `Init`).

| Export | Threads | Check s, base → after | Wall s, base → after | CPU s, base → after | Peak RSS KiB, base → after |
|---|---:|---:|---:|---:|---:|
| Mathlib, first 100,000 declarations | 8 | 313.6 → 50.1 (6.3×) | 335.1 → 72.1 (4.6×) | 336.1 → 358.4 | 817,912 → 1,277,860 |
| | 4 | 330.3 → 96.9 (3.4×) | 355.7 → 121.4 (2.9×) | 354.3 → 383.6 | 810,124 → 1,035,732 |
| | 2 | 325.7 → 193.2 (1.7×) | 351.4 → 216.3 (1.6×) | 350.6 → 394.2 | 848,572 → 992,388 |
| | 1 | 306.3 → 304.1 | 329.1 → 326.6 | 329.7 → 327.6 | 842,196 → 891,056 |
| `Init` | 8 | 65.6 → 12.5 (5.2×) | 75.5 → 24.7 (3.1×) | 77.6 → 94.3 | 418,612 → 547,052 |
| | 4 | 76.1 → 22.8 (3.3×) | 87.1 → 37.2 (2.3×) | 88.9 → 98.9 | 450,868 → 456,016 |
| | 2 | 68.9 → 47.7 (1.4×) | 80.3 → 58.4 (1.4×) | 81.8 → 105.2 | 414,900 → 438,048 |
| | 1 | 74.8 → 75.5 | 84.7 → 86.5 | 86.6 → 88.4 | 413,224 → 410,140 |

With one thread the new build takes the old path, and it is the old speed: a second pair on the
prefix, with the sides swapped, gave 323.9 → 325.8 s and 324.1 → 326.4 s of checking, and
every work counter on `Init` is the base's.

What limits the gain. Reading the file is one thread's work and is a third of the wall time
of the prefix at eight threads. The first pass (the inductive types and the registering) is
also one thread: 4.3 s on the prefix and 1.4 s on `Init` in these runs. The threads then do a little more work between them than
one thread does, because each keeps its own carried-over types and equalities: at eight
threads the prefix burned 1.2% more fuel and made 7.4% more intern probe steps. And the memory
each thread adds is its fork's scratch terms and its own caches, about 60 MiB a thread on the
prefix.

What is the same on several threads and what is not. The verdict and every count about the
file are the same: declarations checked, assumed and failed, inductive types, recursors
identical and equal by definitional equality, rules, structures, built-in constants. The
counts of work (fuel, traversal steps, probe steps, cache hits, the deepest recursion, the
slowest declarations) are sums or maxima over the threads; they differ from one thread's and,
because the threads take declarations as they become free, from one run to the next.

Tried and dropped while building it:

- Per-thread counters for the substitution traversal as twenty-three `[ThreadStatic]` fields.
  The count of nodes visited is written once a node, and a per-thread field written there
  made the one-thread path 5 to 10% slower (`Init` 79.2 → 89.9 s CPU for the same tree with
  shared and with per-thread fields). The counters are now fields of one per-thread object
  read once where a traversal starts, which costs nothing measurable.

### Reading the common records directly

*Correction: the runs of this section were not confined to the cores it names. The processes
could use every CPU of the machine. See the section "the runs that were not pinned" below
for what that leaves standing.*

Reading is one thread's work and, once checking is spread over eight threads, a quarter of the
wall time of Mathlib. Its 721,845 declarations are 107 million term records and 4.3 million
name records, and all but about 1% of the lines of an export are of six kinds: an application
(78.5% of the prefix's lines), a lambda (8.0%), a function type (5.6%), a string name and a
number name (4.9% together) and a constant (2.0%). The application already had a reader of its
own; the other five went through the general JSON reader. Each of the six is now read straight
from its bytes when the line has exactly the layout `lean4export` writes (property order,
no spaces, digits without a sign or a leading zero, a name of printable ASCII with nothing
escaped). Any other line goes to the general reader as before, so a record written another
way is read as it always was, and the direct readers resolve references and report errors in
the same order with the same codes.

Loading only (the file is read, one declaration is checked, the run stops), base against this
change, one core each on NUMA node 0, started together:

| Export | Load | Read s, base → after | CPU s, base → after | Peak RSS KiB, base → after |
|---|---|---:|---:|---:|
| Full Mathlib | 107–116 | 195.5 → 162.6 | 188.8 → 155.1 | 5,038,376 → 4,784,088 |
| Full Mathlib, sides swapped | 113–127 | 178.0 → 147.9 | 181.1 → 134.5 | 5,196,276 → 4,784,140 |
| Mathlib prefix | — | 22.1 → 18.9 | | |
| Mathlib prefix, sides swapped | — | 23.8 → 14.9 | | |

The counts of terms, names and levels and the intern probe steps (311,077,249 on Mathlib) are
identical. A first version of the binder readers consumed one brace too many and so never
matched; every lambda and function type fell through to the general reader, correctly and
with no gain (23.8 → 22.0 s and, swapped, 20.6 → 21.6 s). A test now requires that more than
95% of the lines of Lean's core prelude are read directly.

Where the rest of the reading goes was measured with throwaway builds on the prefix, whose
reading took 22.8 s in that run: splitting the file into lines alone 1.6 s; splitting and
parsing every record 3.2 s; everything except making the application, lambda, function-type
and constant terms 12.9 s. So parsing is a seventh of the reading and making terms most of
it: the hash-consing table and the index tables, at addresses memory cannot predict. Parsing
on other threads could save little, and was not built.

## 12 December 2026 — comparing arguments before unfolding

*Correction: the runs of this section were not confined to the cores it names. The processes
could use every CPU of the machine. See the section "the runs that were not pinned" below
for what that leaves standing.*

Base `f384f9b`. Several threads divide the work; this change removes some of it, on one thread
as on many.

**Where the time was.** A throwaway build timed the proof-irrelevance test (rule 4 of
[design](design.md), section 3) on the first 100,000 declarations of Mathlib. Of 335 s of
checking, 134 s were inside it, and 113 s of those on 459,063 pairs of terms that really are
proofs, of which 458,292 were equal. The test infers the two types and compares them, and for
two proofs `thm a b` and `thm a' b'` that means instantiating the theorem's statement twice
and comparing the two statements. Most such pairs have the same theorem at the head and
arguments that are equal one by one. Deciding before any inference that a term cannot be a
proof was tried first and is among the dropped experiments below: it settles most tests and
saves almost no time, because the time is in the pairs that are proofs.

**The change.** Straight after the quick cases, two applications of the very same constant
(same name, same levels, same number of arguments) have their arguments compared, if the
constant is one the checker can unfold: a definition or a theorem. Equal arguments make the
terms equal, by congruence; anything else concludes nothing and the rules go on in Lean's
order. Lean makes this comparison only during lazy unfolding and only for definitions of
ordinary reducibility.

**Which heads.** One build with a switch, on the prefix, one core for each run (these builds
also carried the dropped proof test; without the comparison 329.6 s and 288.0 M steps):

| Arguments compared first for | Check s | Steps |
|---|---:|---:|
| every pair with the same head, of any kind | 238.4 | |
| definitions and theorems (kept) | 219.4 | 184.5 M |
| everything unfoldable but definitions of ordinary reducibility | 221.9 | |
| all definitions, no theorems | 227.7 | |
| reducible definitions only | 229.9 | 187.6 M |
| theorems only | 263.0 | 237.6 M |

With every head, one declaration went from under 2 s to 11.9 s and peak memory rose by 30%:
for a constructor, an axiom, a recursor or a local variable the arguments are compared in the
end anyway, and comparing them first only repeats work.

**Why it needs an allowance.** With no bound, the prefix went from 336.5 to 214.8 s of
checking (330.8 → 214.9 with the sides swapped), all of Mathlib was accepted on eight threads
in 504 s, and con-leche was not accepted at all: `ConLeche.defeqProjPair_shift`, under a
second before, ran for 294 s and out of stack. Its terms apply a reducible definition that
throws most of an argument away to two large arguments that differ; comparing those first
unfolds everything in them, which Lean's order never starts. The cases that go wrong are all
reducible definitions (theorems alone are safe there), and reducible definitions are also
where most of the gain is, so the comparison is kept for them and bounded.

Three ways of bounding it were measured.

*An allowance of steps for each comparison.* con-leche is accepted again. But a hard
comparison that many others lead to is started afresh and given up each time:
`LinearMap.lTensor_tensor` in cslib went from under 2 s to 9.3 s with 2,048 steps for each
comparison and to 55.4 s with 16,384, and a declaration of Mathlib took 175 s with 2,048.
Dropped.

*An allowance of steps for each declaration* (kept). Comparisons that do not end in "equal"
draw on one allowance; when it is spent the declaration is checked in Lean's order alone. On
the prefix, one core each, the four values side by side (297.4 M steps and about 330 s without
the comparison):

| Allowance, steps | Steps | Check s | Comparisons given up | Slowest declaration, s |
|---:|---:|---:|---:|---:|
| 2,048 | 230.1 M | 248.4 | 3,398 | 3.9 |
| 16,384 | 198.7 M | 215.3 | 195 | 3.5 |
| 131,072 (kept) | 190.7 M | 205.1 | 9 | 1.9 |
| 1,048,576 | 192.3 M | 204.4 | 0 | 1.3 |

All of Mathlib on eight threads, the two middle values side by side on eight cores each of one
NUMA node (load 120 to 197): 475.9 s with 16,384 (320.4 s of it checking, 2,226 s CPU) and
459.0 s with 131,072 (303.5 s, 2,103 s CPU); both accepted with the base's results. The seven
smaller libraries gave the same results at both values, and the problem range of con-leche
finishes at every value in the table.

*An allowance in proportion to the declaration's other work*, so that no number is chosen:
the comparisons that settle nothing may use as many steps as everything else in the
declaration has. Fewer steps than any fixed value (188.8 M on the prefix, 1,548 M against
1,592 M on Mathlib) and more time: 225.5 s against 214.4 s on the prefix side by side, 2,289 s
against 2,206 s of CPU on Mathlib, with 41,326 and 333,444 comparisons given up, each an
exception thrown and caught. And a declaration can take twice as long, which one does: the
slowest of reachability took 40.7 s against 18 to 21 s. Dropped.

**The pair for the change as kept**, this change against its base on one core each, started
together (load 139 to 215):

| Export | Check s, base → after | CPU s, base → after | Steps, base → after | Peak RSS KiB, base → after |
|---|---:|---:|---:|---:|
| Mathlib, first 100,000 declarations | 335.6 → 231.8 | 346.8 → 244.5 | 297.4 M → 190.7 M | 820,688 → 842,904 |
| the same, sides swapped | 340.5 → 228.6 | 350.0 → 241.9 | | 834,828 → 859,464 |
| `Init` | 84.7 → 77.0 | 90.3 → 81.8 | 59.5 M → 55.6 M | 436,556 → 434,240 |
| the same, sides swapped | 85.9 → 80.0 | 90.0 → 85.6 | | 443,620 → 443,124 |

On the prefix the comparison is made 1,935,723 times, finds the arguments equal 1,710,343
times and is given up 9 times; the proof-irrelevance tests fall from 9,043,269 to 3,691,999
and the substitution visits from 1,367 M to 920 M. The prefix's slowest declaration went from
4.9 s to 1.6 s.

`DIESIS_EARLY_ARGUMENT_STEPS` sets the allowance, and 0 makes no early comparison.

Dropped with it:

- Deciding from a term's shape that it cannot be a proof (a sort, a function type, a literal,
  a constructor or type former applied) before the proof-irrelevance test infers anything. It
  settles 1,106,624 of the 1,547,724 tests on `Init` and the time does not move. In CPU
  seconds, `Init` 87.7 → 81.0 and, with the sides swapped, 84.4 → 87.3 the other way; the
  prefix 341.9 → 338.9 and, swapped, 357.4 → 367.7. The tests it settles were the cheap ones.

### Sizing the term table from the file

*Correction: the runs of this section were not confined to the cores it names. The processes
could use every CPU of the machine. See the section "the runs that were not pinned" below
for what that leaves standing.*

Base `58714df`. The hash-consing table doubled each time it was 70% full: sixteen times over
Mathlib's 107 million terms, each time reading every term back and writing its slot again, and
running near its fullest, where probes are longest, for much of the load. The reader knows the
length of its file. Each time the table is about to double it now projects the terms the whole
file should hold from those read so far and the share of the file read (Mathlib has 59.1 bytes
of export for each term, the prefix 57.1, `Init` 56.7), and the table goes straight to the size
for that. A projection that is off costs one more doubling or some empty slots; no id and no
answer depends on it, and an input of unknown length is read as before.

Loading only, base against this change, one core each on NUMA node 0, started together (load
147 to 215):

| Export | Read s, base → after | CPU s, base → after | Table rebuilt | Probe steps | Peak RSS KiB, base → after |
|---|---:|---:|---:|---:|---:|
| Full Mathlib | 212.4 → 195.0 | 192.2 → 166.4 | 16 → 2 times | 311.1 M → 226.8 M | 5,218,920 → 5,133,520 |
| Full Mathlib, sides swapped | 212.3 → 194.9 | 192.5 → 162.1 | | | 5,176,728 → 5,176,316 |
| Mathlib prefix | 15.7 → 13.5 | | 13 → 2 times | 2.80 → 2.11 a call | |
| Mathlib prefix, sides swapped | 16.5 → 15.3 | | | | |

The table ends at the same size, 1,024 MiB for Mathlib, so peak memory is unchanged.

## 12 December 2026 — where the four changes leave it

*Correction: the runs of this section were not confined to the cores it names. The processes
could use every CPU of the machine. See the section "the runs that were not pinned" below
for what that leaves standing.*

Head `870c528`: several threads, the direct record readers, the early comparison of arguments
and the sized term table, against the base `334b12d`.

**All of Mathlib** (721,845 declarations, 714,712 checked, a 6.3 GB export), each run on that
many physical cores of NUMA node 0 with its memory bound there and a 16 GiB cgroup. The runs on
four, two and one thread and the base were started together; the run on eight threads ran
beside the seven smaller libraries and the run on sixteen by itself, half an hour and an hour
earlier. The machine's one-minute load was between 104 and 199 throughout. Every run is
accepted and every line of its report about the file is the base's.

| Build, threads | Wall s | Read s | Check s | CPU s | Peak RSS KiB | Against the base |
|---|---:|---:|---:|---:|---:|---:|
| Base, 1 | 3,802 | 213.3 | 3,587.7 | 3,706 | 6,694,144 | |
| Head, 1 | 2,223 | 137.3 | 2,084.7 | 2,193 | 5,474,288 | 1.7× |
| Head, 2 | 1,198 | 137.8 | 1,058.3 | 2,168 | 5,449,260 | 3.2× |
| Head, 4 | 682 | 137.7 | 542.1 | 2,139 | 5,392,268 | 5.6× |
| Head, 8 (the Arena's shape) | 435 | 122.6 | 311.2 | 2,120 | 5,822,684 | 8.7× |
| Head, 16 | 331 | 145.9 | 183.5 | 2,239 | 6,473,264 | 11.5× |

The base took 3,667 s (268 s reading, 3,398 s checking) in the run its results were recorded
from, eleven hours earlier; against that the eight threads are 8.4× and the sixteen 11.1×. Checking alone is 11.5× faster on eight threads (10.9× against the earlier run). So an
order of magnitude end to end is reached on sixteen cores and not on the Arena's eight, and
what stands between is reading, which is one thread's work and 28% of the wall time on eight
threads and 44% on sixteen. Memory does not grow with the threads: the terms of the file are
shared, and a thread adds its scratch terms and caches.

The work: 2,928 M steps at the base, 1,576 M at the head on one thread and 1,592 M on eight;
substitution visits 15,103 M, 8,703 M and 8,812 M. The slowest declaration went from 70.4 s
(`AlgebraicGeometry.Proj.awayι_comp_map`) to between 7.7 and 12.5 s in the five runs. On one thread the comparison of
arguments is made early 14.9 million times, finds them equal 13.1 million times and is given up
134 times; the count given up was 134 on eight and on sixteen threads too.

**The seven smaller libraries**, the head on eight threads (eight cores, 16 GiB, one after
another, load 147 to 192) and on one thread (one core each, the seven started together, load
131 to 219) against the base's recorded run. The base's column is its reading plus its
checking. These are not pairs: the base's runs were made at another time, so a difference of
a tenth either way on one thread says nothing (cedar's 163 s of checking against 150 is such
a one).

| Library | Base, 1 thread, s | Head, 1 thread, s | Head, 8 threads, s | Peak RSS KiB, 1 → 8 threads |
|---|---:|---:|---:|---:|
| `Init` | 94.6 | 85.4 | 24.3 | 393,048 → 509,660 |
| std | 155.6 | 144.0 | 33.6 | 515,668 → 677,904 |
| cslib | 903.0 | 716.6 | 172.3 | 1,850,328 → 2,062,524 |
| cedar | 181.5 | 178.2 | 42.6 | 879,996 → 1,034,440 |
| con-leche | 198.3 | 168.2 | 45.2 | 839,552 → 1,254,340 |
| navier-stokes-euler | 994.0 | 430.0 | 104.9 | 1,209,836 → 1,464,800 |
| reachability | 61.3 | 59.9 | 24.1 | 624,268 → 1,677,748 |

All fourteen runs are accepted with the base's results, line for line. Two libraries gain
little from threads because one declaration is most of their checking: 19 s of reachability's
58 and 10 to 16 s of con-leche's.

**The Arena's tests.** The 269 tests have the base's status test for test on one thread and
with `DIESIS_JOBS=4` (time limit 900 s, eight and four tests at a time on sixteen cores). With
four threads 113 of them are not accepted on the first attempt and are checked again on one
thread, as designed.

What is left, in the order the numbers above suggest: reading (122 to 146 s of Mathlib, most
of it making 107 million terms in one hash-consing table; reading and checking do not yet
overlap); the first pass on one thread (16.4 s); and the per-core work itself, where the
fastest checkers of the Arena use an order of magnitude fewer instructions than Lean's kernel
or this one.

## 12 December 2026 — admissions that read only what was checked

*Correction: the runs of this section were not confined to the cores it names. The processes
could use every CPU of the machine. See the section "the runs that were not pinned" below
for what that leaves standing.*

Head `9b3731f` had a fault on several threads, found after the results above were recorded.
The first pass admitted
inductive types, quotient constants and built-ins in full while the definitions before them
were only registered, and a check against a declaration that is not well typed need not end.
With `loop : Type := (fun x : Type => x x) (fun x : Type => x x)` followed by
`inductive I : loop`, one thread rejects `loop`, never unfolds it and answers "rejected: 2
declaration(s) are not valid"; two threads asked whether `loop` is a sort and unfolded it for
ever. The same file with `Quot : loop` or with `Nat.add : loop := Type` in place of the
inductive type did the same. It was never a wrong acceptance: several threads can only
conclude "accepted", and these runs concluded nothing.

**The repair** ([design](design.md), section 11). Before anything is admitted in full, the
registered declarations it can read are checked, in a round: on the threads when there are at
least as many declarations as threads, otherwise by the first thread itself. The lookup of a
constant refuses one that was registered and not checked, so the property does not rest on
finding the right declarations; finding them only keeps the lookup from refusing on a valid
file. The three files above are now rejected at once on any number of threads, with the
single-threaded report, and three tests that run them in a process of their own fail on
`870c528` (each waits five minutes and reports that the check did not end).

**What it costs.** The declarations checked before an admission are 100,915 of Mathlib's
714,690 (14.1%; in the first 100,000 declarations 53%), in 470 rounds on the threads and
1,603 small ones on the first thread. A round ends when its slowest thread ends, and nothing
is admitted meanwhile, so threads wait where they did not before. All of Mathlib on 8 threads,
`870c528` against the repair, the two started together on eight physical cores each of one
NUMA node with a 16 GiB cgroup: on node 1, again with the cores exchanged, a third time on
node 0, and a fourth on node 1 with the build of the commit itself. The machine's one-minute
load was between 156 and 244. Every run is accepted with the base's report about the file.

| Pair | Check s, before → after | Wall s, before → after | CPU s, before → after | Peak RSS KiB, before → after |
|---|---:|---:|---:|---:|
| Node 1 | 331.8 → 395.2 (+19%) | 484.9 → 548.3 (+13%) | 2,156 → 2,203 | 6,435,592 → 5,677,212 |
| Node 1, cores exchanged | 305.3 → 355.2 (+16%) | 435.4 → 485.2 (+11%) | 2,176 → 2,212 | 6,356,760 → 5,515,336 |
| Node 0 | 348.0 → 415.6 (+19%) | 543.7 → 606.9 (+12%) | 2,177 → 2,250 | 5,912,740 → 5,340,252 |
| Node 1, the commit's build | 339.8 → 370.8 (+9%) | 495.9 → 527.0 (+6%) | 2,342 → 2,295 | 6,435,028 → 5,521,312 |

So the repair makes Mathlib on 8 threads 6 to 13% slower end to end, and its checking 9 to
19% slower: 485, 527, 548 and 607 s where `870c528` took 435, 496, 485 and 544 s beside them.
Against the base's 3,802 s those are 7.8×, 7.2×, 6.9× and 6.3×, where the faulty build's were
8.7×, 7.7×, 7.8× and 7.0×. The CPU time is within 3% either way; the loss is waiting. In the second pair the first pass took
68.8 s where it had taken 16.2 s: 53.5 s in the rounds on the threads, 2.5 s in the small
rounds, 1.1 s finding what to check, and the admissions as before. The declarations checked in
those rounds are about 9% of the checking work, which eight busy threads would do in under
30 s; they are not all busy, because most rounds are short and end with one thread still
working (in 109 of the 173 rounds of the prefix the slowest declaration took more than half
the round), and on a machine this loaded a thread that loses its core holds up its whole
round. Peak memory was 0.6 to 0.9 GB lower with the repair in all four pairs; the reason is
not known. (The fourth pair's "after" is this commit; the third's and the second's are it but
for comments. The first's is the build before two last changes that are not on the path of an accepted
file: memory running out on several threads, and what a fork that was given up still holds.)

**How it got there.** The first build of the repair was much slower than this: 577.7 s of
checking against 337.1 s in a pair, with 4,644 s of CPU against 2,333 s. A probe showed that
the threads spent 1,098 of their 1,834 seconds in rounds making forks. Until then a fork had
been made once a run for each thread, and it copied the level table and the tables of universe
lists and literals, two of them hash tables: 22 MB a fork on Mathlib, 82 GB over the 470
rounds. Three changes, each measured on the first 100,000 declarations (173 rounds on the
threads; sums over the eight threads):

| | Level fork s | Arena fork s | Allocated in rounds GB | Collector pauses s | Check s |
|---|---:|---:|---:|---:|---:|
| Forks copy the tables | 25.5 | 37.9 | 13.2 | | 62.7 |
| Forks share the lookup tables | 19.0 | 15.1 | 11.2 | | 63.7 |
| Forks share the lists too | 0.09 to 0.35 | 2.3 to 5.9 | 8.7 to 9.0 | 5.9 | 58.6 to 61.6 |
| A fork takes the node block of the thread's last fork | 0.01 to 0.02 | 0.3 to 0.7 | 1.6 | 1.0 to 1.1 | 48.6 to 49.7 |

`870c528` took 43.1 and 42.9 s beside a run of each of the last two rows. A fork now shares the levels, the
universe lists and the literals of the arena it is made from, read and never written, with
tables of its own for what it adds, numbered on from the shared ones; the arena, its levels
and the environment refuse every write while frozen, and a fork refuses to check once the
environment was thawed. The 5 MB node block is what a fresh fork allocated when it made its
first term.

**Simulated** from the base's time for each declaration and its dependencies, with threads
that are never interrupted: checking only what an admission can read costs 3.0% at 8 threads
(444.2 s against 431.1 s for the faulty order) and 8.3% at 16 (239.4 against 221.1). The
measured cost is several times that, for the reasons above.

Tried and dropped:

- Giving idle threads of a round other pending declarations to check while the round's own
  finish. Simulated only: no gain at 8 threads (444.7 s) and a loss at 16 (352.7 s), because a
  heavy declaration taken as filler holds the round and every other thread until it ends.
- Putting everything that is pending into each round. Simulated only: 561.3 s at 8 threads,
  for the same reason. It would make the declaration that decides a round the first invalid
  one of the file in every round, which is so only in the last round as built (design,
  section 11).
- Checking a declaration only when the ones it depends on have been checked, so that no
  thread ever reads a declaration that another thread may yet reject. Simulated on the first
  100,000 declarations: 6.3× against 7.2× at 8 threads. Not built: a round is already stopped
  by the check of its earliest invalid declaration, and what it leaves open is memory (design,
  section 11).

What is left here: fewer and larger rounds. A theorem's statement could be checked before an
admission and its proof left for the last round, since an admission reads statements and
almost never proofs; that takes most of what is checked early out of the rounds, and it needs
the lookup to tell a statement from a proof. Not built and not measured.

## 12 December 2026 — instantiating the type of one projected field

Base `ffe132f`, one checking thread. A fresh `dotnet-trace` profile on the first 100,000
declarations of Mathlib, excluding samples in the reader, put 45.1% of sampled time in
`Subst.TraverseCore` including callees. Of that, 21.9 percentage points came from inference
in `InferCore`, 17.2 from `WhnfCore` and 3.5 from `InferProj`. A separate build counted
98,006,294 substitution visits for constructor parameters in `InferProj` and 7,856,362 for
earlier fields. Each parameter went through the entire remaining constructor type, including
fields after the projection and the constructor's conclusion.

Outside `Prop`, the checker now walks to the selected domain and substitutes its universes
and then its term arguments there alone ([design](design.md), section 3). A scratch build
computed both types on the prefix and compared their term ids. All 230,929 comparisons
agreed. In `Prop` the dependency checks still use the whole remaining constructor type.

Each pair started together on two physical cores of one NUMA node, one core per process,
memory bound to that node, 16 GiB per process. The core numbers are in base, candidate order.
Check excludes reading. CPU is user plus system time for the whole process. Steps are fuel
burned, excluding the separately reported universe level steps.

| Input | Cores | Check s, base → after | CPU s, base → after | Steps, base → after | Peak RSS KiB, base → after |
|---|---|---:|---:|---:|---:|
| Mathlib prefix | 2, 5 | 188.3 → 188.3 | 209.80 → 207.97 | 190,716,471 → 187,768,180 | 855,524 → 858,052 |
| Mathlib prefix | 5, 2 | 200.2 → 178.2 | 217.32 → 199.10 | 190,716,471 → 187,768,180 | 858,180 → 857,272 |
| Mathlib prefix | 17, 24 | 199.0 → 189.6 | 221.00 → 211.44 | 190,716,471 → 187,768,180 | 856,216 → 859,564 |
| Mathlib prefix | 24, 17 | 191.7 → 183.2 | 213.69 → 205.19 | 190,716,471 → 187,768,180 | 856,588 → 857,904 |
| `Init` | 9, 13 | 70.5 → 72.9 | 84.59 → 86.13 | 55,617,187 → 55,312,675 | 443,268 → 439,092 |
| `Init` | 13, 9 | 73.5 → 73.7 | 86.01 → 86.73 | 55,617,187 → 55,312,675 | 437,160 → 439,400 |
| `Init` | 26, 30 | 75.8 → 76.6 | 89.19 → 90.40 | 55,617,187 → 55,312,675 | 437,712 → 436,336 |
| `Init` | 30, 26 | 80.7 → 77.2 | 94.62 → 91.38 | 55,617,187 → 55,312,675 | 436,032 → 438,120 |

Summing the four pairs on each input, prefix checking fell 5.1% and CPU fell 4.4%.
Substitution visits fell from 920,462,991 to 818,667,583 and intern probe steps from
635,506,799 to 589,832,999. The existing allowance depends on steps. Early argument
comparisons changed from 1,935,723 to 1,935,734, with nine given up in both runs.
On `Init` visits fell only from 349,627,205 to 347,417,552 and checking was unchanged
in aggregate (300.5 → 300.4 seconds). All eight pairs agreed on the results.

All of Mathlib on one thread, twice, each pair started together on two cores of NUMA node 0
(cores 2 and 5, then exchanged), 16 GiB each. Both builds are accepted with the base's report
both times, and each build's work counters are the same in its two runs.

| Pair | Check s, base → after | CPU s, base → after | Peak RSS KiB, base → after |
|---|---:|---:|---:|
| Cores 2, 5 | 1,772.8 → 1,869.0 | 1,899.8 → 1,932.7 | 5,794,360 → 5,777,152 |
| Cores 5, 2 | 1,919.3 → 1,757.9 | 1,949.1 → 1,776.5 | 5,792,724 → 5,704,076 |

The two pairs point opposite ways, so they show which core was the faster and little else.
The work is not in doubt: steps 1,575.7 M → 1,564.2 M, substitution visits 8,702.6 M →
7,483.8 M (14.0% fewer), probe steps 5,367.6 M → 4,892.5 M (8.9% fewer). The comparisons of
arguments made early went from 14,902,588 to 14,893,057 and the ones given up from 134 to 139,
because the allowance is counted in steps and the steps changed ([design](design.md), section
3). A third pair is in the next section.

## 12 December 2026 — where it stands after the projection change

*Correction: the runs of this section were not confined to the cores it names. The processes
could use every CPU of the machine. See the section "the runs that were not pinned" below
for what that leaves standing.*

Head `11cb8eb`. All of Mathlib, started together at 12:02: the head on one, two, four and eight
threads, the build before the projection change (`ffe132f`) on one thread and on eight, and the
base `334b12d` on one thread. Each run has that many physical cores (one thread: one core) and
a 16 GiB cgroup; the runs on eight threads are on NUMA node 1 and the rest on node 0. The run
on sixteen threads was started on node 1 when the two on eight had ended, beside the others.
The machine's one-minute load was between 285 and 388 for the first ten minutes, above 197 for
the first twenty and down to 57 by the end, so the short runs had the worst of it (the run on
sixteen threads: 209 to 366). Every run is accepted and every line of
its report about the file is the base's.

| Build, threads | Wall s | Read s | Check s | CPU s | Peak RSS KiB | Wall against the base | Checking against the base |
|---|---:|---:|---:|---:|---:|---:|---:|
| Base `334b12d`, 1 | 4,074 | 208.6 | 3,864.7 | 3,987 | 6,670,648 | | |
| `ffe132f`, 1 | 2,405 | 159.6 | 2,243.8 | 2,325 | 5,205,940 | 1.69× | 1.72× |
| Head, 1 | 2,299 | 158.3 | 2,139.3 | 2,222 | 5,328,564 | 1.77× | 1.81× |
| Head, 2 | 1,296 | 154.7 | 1,139.4 | 2,246 | 5,603,096 | 3.1× | 3.4× |
| Head, 4 | 787 | 152.3 | 632.4 | 2,103 | 5,716,820 | 5.2× | 6.1× |
| `ffe132f`, 8 | 623 | 153.0 | 468.1 | 2,202 | 5,814,052 | 6.5× | 8.3× |
| Head, 8 (the Arena's shape) | 586 | 152.3 | 432.6 | 2,087 | 5,627,044 | 7.0× | 8.9× |
| Head, 16 | 441 | 155.7 | 283.0 | 2,295 | 6,531,492 | 9.2× | 13.7× |

The projection change is 4.7% of the checking on one thread in this pair (2,243.8 → 2,139.3 s,
CPU 2,325 → 2,222 s) and 7.6% on eight (468.1 → 432.6 s, CPU 2,202 → 2,087 s). These are one
pair each without the cores exchanged; with the two pairs above, the direction on one thread is
two against one and the size is a few per cent. The slowest declaration took 80.6 s at the
base and 8.7 to 8.8 s on one thread since.

Against the tables above: the eight threads took 586 s here where the repair's four pairs gave
485 to 607 s at a lower load, and the base took 4,074 s where it had taken 3,802 s. An order
of magnitude end to end is still not reached on eight cores (7.0×) and is nearly reached on
sixteen (9.2×); in checking alone it is 8.9× on eight and 13.7× on sixteen. Reading is 152 to
160 s of every run of the head, a quarter of the wall time on eight threads and a third on
sixteen. On eight threads the first pass, with its rounds, took 92.5 s (97.5 s before the
projection change).

**The seven smaller libraries** at the head: on one thread (one core each on node 0, started
with the runs above, load 285 to 388) and on eight threads (eight cores of node 1, one after
another, load 200 to 235). Reading plus checking; the base's column is its recorded run of the
day before, so these are not pairs.

| Library | Base, 1 thread, s | Head, 1 thread, s | Head, 8 threads, s | Peak RSS KiB, 1 → 8 threads |
|---|---:|---:|---:|---:|
| `Init` | 94.6 | 87.4 | 33.1 | 394,644 → 527,172 |
| std | 155.6 | 142.3 | 50.0 | 522,156 → 666,828 |
| cslib | 903.0 | 704.0 | 221.3 | 1,854,184 → 1,977,448 |
| cedar | 181.5 | 171.3 | 62.2 | 837,452 → 956,380 |
| con-leche | 198.3 | 178.0 | 71.2 | 840,948 → 1,192,088 |
| navier-stokes-euler | 994.0 | 422.3 | 156.0 | 1,209,488 → 1,332,748 |
| reachability | 61.3 | 68.6 | 38.7 | 613,700 → 1,623,360 |

All fourteen runs are accepted with the base's results, line for line. The times on eight
threads are above those recorded at `870c528` (24 to 172 s). The rounds of the repair are in
them now and the load was higher, and the two sets were not run together, so the difference
is not a measurement of either. The same holds for reachability on one thread against its
base.

## 12 December 2026 — a binder keeps its variable

*Correction: the runs of this section were not confined to the cores it names. The processes
could use every CPU of the machine. See the section "the runs that were not pinned" below
for what that leaves standing.*

Base `67966fb`, one checking thread. A separate pass, started from the question of what the
fastest sound checker would do, not from the profile: it would never build a term it does not
have to look at, and would never compute the same judgment twice. The public checkers that
retire a twentieth to a thirtieth of the instructions of Lean's own kernel on Mathlib do both:
they reduce with closures instead of substituting, and they keep what they have computed for
as long as the terms it is about exist. Diesis substitutes, and it forgot almost everything
at the end of each declaration and, under a binder, at every entry. This section and the next
are about the forgetting.

**Where the substitution visits are.** A throwaway build counted the visits by the place that
asked for the substitution, on the base, one thread:

| Substitution for | `Init`, M visits | Mathlib prefix, M visits |
|---|---:|---:|
| Beta reduction in weak head normal form | 232.6 | 301.7 |
| The result type of an application (inference) | 24.5 | 152.8 |
| The domain an argument is checked against (inference) | 30.0 | 112.7 |
| Opening the body of a `fun` (inference) | 37.7 | 83.7 |
| Abstracting the type of a `fun`'s body | 4.9 | 49.9 |
| Opening the two sides of a comparison of binders | 5.8 | 40.1 |
| Opening the body and domains of a function type | 4.8 | 30.5 |
| Opening and abstracting the domains of a `fun` | 4.3 | 25.0 |
| `let` (reduction and inference) | 1.9 | 10.6 |
| The field type of a projection | 0.1 | 2.8 |
| Elsewhere (inductive checks, eta, recursor rules) | 0.8 | 8.9 |
| All | 347.4 | 818.7 |

On the prefix 28% of the visits open a binder or close one again, and the comparison
of binders alone entered 1.11 million binders, 0.53 million of them at a depth and with a
type it had entered before. Each entry made a new free variable, so the opened body was a term
the checker had never seen, and so was everything in it: no memo could answer, and the work
under the binder was done again in full.

**The change.** A binder entered by inference (a `fun`, a function type) or by the comparison
of two binders is given the variable it had the last time it was entered in the same place
with the same type: under the same outer variable, with the same term as its domain
([design](design.md), section 2, with the argument for why no two open binders share a
variable and why a memo's answer holds for every later entry). The opened body is then the
same term as before, and the memos of types, weak head normal forms and equalities answer for
it. `DIESIS_SCOPEDLOCALS=0` gives the old behaviour.

Each pair started together on two physical cores of NUMA node 1, one core for each process,
memory bound to the node, 16 GiB each; core numbers in base, candidate order. Check excludes
reading. CPU is user plus system time of the whole process. The one-minute load was 58 to 94.

| Input | Cores | Check s, base → after | Read s | CPU s, base → after | Steps, base → after | Substitution visits, base → after | Peak RSS KiB, base → after |
|---|---|---:|---:|---:|---:|---:|---:|
| Mathlib prefix | 24, 28 | 215.4 → 184.5 | 16.4, 16.3 | 234.5 → 203.8 | 187,768,180 → 171,041,925 | 818,667,583 → 699,725,188 | 748,752 → 750,596 |
| Mathlib prefix | 28, 24 | 209.3 → 184.9 | 15.0, 12.3 | 227.5 → 200.7 | the same | the same | 870,972 → 867,472 |
| `Init` | 17, 31 | 76.8 → 75.7 | 7.1, 7.3 | 86.7 → 86.0 | 55,312,675 → 53,855,252 | 347,417,552 → 337,742,967 | 396,484 → 395,560 |
| `Init` | 31, 17 | 70.9 → 72.5 | 6.2, 6.2 | 79.9 → 81.6 | the same | the same | 396,776 → 395,680 |

On the prefix checking fell 13.0% over the two pairs (424.7 → 369.4 s) and CPU 12.4%; steps
fell 8.9%, substitution visits 14.5% and intern probe steps 10.2% (589.8 M → 529.9 M).
1,925,208 binders were entered with the variable of an earlier entry. The early comparisons
of arguments went from 1,935,734 to 1,468,520 and the ones given up from 9 to 3: the
comparisons that are no longer made were of terms now found in a memo. On `Init` the work fell
by 2.6 to 2.8% and the time did not move (147.7 → 148.2 s over the two pairs): 510,932 binders
reused a variable, but `Init`'s visits are in beta reduction, which this does not touch. All
eight runs are accepted with the base's results, and `Init` with the counts of the reference
run (57,938 checked, 0 failed, 604 recursors identical and 3 definitionally equal, 24 of 24
built-ins).

## 12 December 2026 — runs of declarations

*Correction: the runs of this section were not confined to the cores it names. The processes
could use every CPU of the machine. See the section "the runs that were not pinned" below
for what that leaves standing.*

Base `2f9f427` (the binder variables above), one checking thread. Every declaration started
with an arena holding only what was loaded and with empty memos, and ended by throwing away
every term its check had made. The types and equalities of closed loaded terms have been kept
from one declaration to the next since `1d305ef`; everything about a term with a free variable,
and every reduct, unfolded value and instantiated type that is not itself a loaded term, was
made again by the next declaration that needed it. Consecutive declarations need the same
ones: a lemma and the lemmas after it are about the same structures and unfold the same
instances.

**The change.** Consecutive accepted declarations form a run. The arena is marked when the run
opens and rolled back when it ends, not after each declaration, and the memos live as long
([design](design.md), section 2: why an answer found in one declaration holds in a later one,
what ends a run, and what happens when the caller makes or looks up a term in between). A "not
equal" still answers only in the declaration that found it. `DIESIS_RUN_TERMS=0` gives the old
behaviour.

**How many terms a run may keep.** A run ends at the first inductive type, structure or
built-in after it began; with nothing else to end it, it would keep every term made between
two of those. The bound is on memory. One build, the first 100,000 declarations of Mathlib and
`Init`, every value started together on one core each of NUMA node 1 (load 45 to 67):

| Terms a run may keep | Prefix: check s | Steps | Substitution visits | Runs | Peak RSS KiB | `Init`: check s | Steps | Peak RSS KiB |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 (no runs) | 155.1 | 171,041,925 | 699,725,188 | 0 | 876,348 | 68.9 | 53,855,252 | 396,496 |
| 65,536 | 126.0 | 117,460,290 | 609,804,434 | 2,635 | 757,924 | | | |
| 1,048,576 (kept) | 114.5 | 99,350,775 | 574,273,008 | 1,617 | 863,692 | 48.7 | 26,214,204 | 436,956 |
| 16,777,216 | 111.7 | 98,715,827 | 572,593,163 | 1,609 | 894,136 | | | |
| no bound | 115.2 | 98,715,827 | 572,593,163 | 1,609 | 823,524 | 51.0 | 25,028,335 | 520,752 |

On the prefix no run reaches 16,777,216 terms, so the last two rows did the same work: 1,609
runs, each ended by an inductive type, a structure or a built-in. The bound of 1,048,576 terms
makes them 1,617. On `Init`
with no bound the arena ended at 9.6 million terms against 7.2 million and the peak was 84 MB
higher, for 4.5% fewer steps and no less time. 1,048,576 is kept: the work is within 1% of
what no bound gives on the prefix, and a file with few inductive types cannot grow a run
without end. The peak RSS on the prefix moves by more between two runs of one build (748,752
and 870,972 KiB for the base in the pairs above) than between these rows.

**The pair for the change with the one before it**, base `67966fb` (`bin-z30`) against this
commit, started together on two physical cores of NUMA node 0, one core for each process,
16 GiB each; core numbers in base, candidate order. The machine's one-minute load was 187 to
259, and a process did not always have its core to itself: CPU is user plus system time.

| Input | Cores | Check s, base → after | Read s | CPU s, base → after | Steps, base → after | Substitution visits, base → after | Peak RSS KiB, base → after |
|---|---|---:|---:|---:|---:|---:|---:|
| Mathlib prefix | 5, 7 | 253.0 → 166.7 | 13.9, 17.5 | 250.3 → 173.2 | 187,768,180 → 99,350,775 | 818,667,583 → 574,273,008 | 822,252 → 808,976 |
| Mathlib prefix | 7, 5 | 280.2 → 196.9 | 17.2, 20.1 | 274.7 → 200.4 | the same | the same | 818,936 → 814,060 |
| `Init` | 1, 11 | 87.0 → 55.7 | 6.5, 6.7 | 92.2 → 61.1 | 55,312,675 → 26,214,204 | 347,417,552 → 229,005,527 | 401,960 → 433,956 |
| `Init` | 11, 1 | 101.2 → 69.4 | 10.3, 8.8 | 99.9 → 72.3 | the same | the same | 398,744 → 435,956 |

Over the two pairs checking fell 31.8% on the prefix (533.2 → 363.6 s) and 33.5% on `Init`
(188.2 → 125.1 s); CPU 28.9% and 30.6%. The steps fell 47.1% and 52.6%, the substitution
visits 29.9% and 34.1%, the intern probe steps 30.2% (589.8 M → 411.8 M) and 31.3% (201.9 M →
138.7 M). Of this the runs alone, against the binder variables without them (the first and
third rows of the table above, one batch): 155.1 → 114.5 s on the prefix and 68.9 → 48.7 s on
`Init`. On the prefix 96,241 of the 97,880 declarations that are not inductive types were checked
with the terms and memos of the ones before them, in 1,617 runs; universe levels were substituted into a constant's
type or value 1,459,882 times where it was 3,346,480 (54.4 M steps against 101.8 M), the weak
head normal form memo answered 81.0% of the time against 65.8%, and the proof-irrelevance test
ran 2,163,614 times against 2,872,714. `Init` gained 36 MB of peak memory. All runs are
accepted with the base's results, and `Init` with the counts of the reference run (57,938
checked, 0 failed, 604 recursors identical and 3 definitionally equal, 24 of 24 built-ins).

**Where the time is after it.** A sampled profile of this commit on the prefix, reading
included: `Subst.TraverseCore` 39.0% by itself (it was 40.5% at the base, of more time),
`InstantiateLevelsCore` 10.1% by itself and 19.1% with what it calls, `ExprArena.Mk` 5.7%,
the reader's `ApplyPlain` 3.4%, `CheckLevelParamsDeclared` 2.5%. Definitional equality is
48.9% inclusive, of which the early comparison of arguments 23.4% and the comparison of
binders 20.0%; weak head normal form 31.3%.

## 12 December 2026 — where it stands after binder variables and runs

*Correction: the runs of this section were not confined to the cores it names. The processes
could use every CPU of the machine. See the section "the runs that were not pinned" below
for what that leaves standing.*

Head `3bb78fb`, against `67966fb` (the build `bin-z30`), the commit both changes start from.

**All of Mathlib on one thread**, the two builds started together on two physical cores of
NUMA node 0 (15 for the base, 4 for the head), memory bound to the node, 16 GiB each. One
pair, the cores not exchanged; the machine's one-minute load was 126 to 288. Both are accepted
and every result line of both is that of the reference run.

| Build | Wall s | Read s | Check s | CPU s | Steps | Substitution visits | Probe steps | Peak RSS KiB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `67966fb` | 2,660 | 140.9 | 2,518.1 | 2,154.4 | 1,564,200,244 | 7,483,801,020 | 4,892,530,670 | 5,193,608 |
| `3bb78fb` | 1,885 | 143.0 | 1,740.7 | 1,602.4 | 954,304,198 | 5,388,265,037 | 3,550,500,056 | 5,309,596 |

Checking fell 30.9% (1.45 times as fast), CPU 25.6%, wall time 29.1%, the steps 39.0%, the
substitution visits 28.0% and the probe steps 27.4%; peak memory rose 2.2%. 708,773 of the
714,716 declarations checked were checked with the terms and memos of the ones before them, in
5,921 runs; 14,981,765 binders were entered with the variable of an earlier entry. Universe
levels were substituted into a constant 12,968,880 times against 24,176,134 (533.0 M steps
against 827.5 M), the proof-irrelevance test ran 19,282,805 times against 32,034,772, and the
early comparisons of arguments were 9,297,590 against 14,893,057, with 64 given up against 139.
The slowest declaration took 11.2 s against 9.9 s. Against the base `334b12d`, one thread was
1.77 times as fast in wall time at `11cb8eb` (the table of the section before the last two);
this pair makes it about 2.5 times, which is a product of two pairs and not a measurement.

**The seven smaller libraries** at the head, one after another: on one thread (one core of
node 0, load 126 to 289) and with `DIESIS_JOBS=8` (eight cores of node 0, load 137 to 288).
All fourteen runs are accepted with the reference run's result lines. These are not pairs; the
two pairs that were run follow the table. On eight threads a declaration is registered and
checked in a round, not admitted one after another, so there are no runs there: eight threads
have the binder variables and nothing else of this section.

| Library | 1 thread: check s | CPU s | Steps | Peak RSS KiB | 8 threads: check s | Peak RSS KiB |
|---|---:|---:|---:|---:|---:|---:|
| `Init` | 55.8 | 60.3 | 26,214,204 | 434,740 | 49.0 | 522,812 |
| std | 106.3 | 108.2 | 42,527,203 | 600,204 | 49.1 | 725,608 |
| cslib | 622.0 | 596.9 | 330,675,622 | 2,141,852 | 172.4 | 1,969,444 |
| cedar | 164.3 | 150.0 | 56,443,347 | 901,148 | 30.2 | 1,035,236 |
| con-leche | 118.9 | 112.0 | 36,236,304 | 794,924 | 37.2 | 935,868 |
| navier-stokes-euler | 309.2 | 272.7 | 130,046,179 | 1,252,588 | 88.6 | 1,362,212 |
| reachability | 65.6 | 58.2 | 19,464,776 | 645,396 | 26.2 | 1,734,744 |

Two of them as pairs on one thread, base → head, cores 5 and 7 of node 0 and then exchanged:

| Library | Check s, base → after | CPU s, base → after | Steps, base → after | Peak RSS KiB, base → after |
|---|---:|---:|---:|---:|
| cedar | 198.5 → 156.4 | 187.0 → 147.2 | 107,765,710 → 56,443,347 | 854,692 → 902,704 |
| cedar, cores exchanged | 193.1 → 137.4 | 182.7 → 140.6 | | 844,272 → 909,548 |
| reachability | 91.4 → 88.0 | 59.1 → 61.6 | 20,169,774 → 19,464,776 | 646,812 → 624,516 |
| reachability, cores exchanged | 92.5 → 97.4 | 59.6 → 62.1 | | 645,512 → 626,740 |

reachability gains nothing and pays 4% more CPU: its time is in a few declarations of 6 to 23
seconds, each a run by itself as far as its own work goes, and its probe steps rose from
240.5 M to 262.6 M, since a heavy declaration now starts with the terms of the run in its
table.

**The Arena's tests**, 238 and the 31 corner cases, six at a time with 900 seconds each: the
same status as the reference run test for test (152 accepted, 115 rejected, and the two that
do not end, `corner-cases/eta-struct-major-no-whnf` and
`corner-cases/eta-struct-major-and-no-whnf`).

### Tried and dropped

- **Either change without the other.** A first build with both behind switches, one batch on
  one core each, not exchanged. `Init`: neither 75.6 s; binder variables alone 74.3 s; runs
  alone 57.9 s; both 51.7 s. Mathlib prefix: binder variables alone 195.0 s (171.0 M steps);
  runs alone 203.9 s (127.5 M steps, 779.5 M substitution visits); both 147.5 s (99.4 M steps,
  574.5 M visits). On the prefix runs alone save steps and little time: without the binder
  variables a term under a binder is new in each declaration, and the run's memos hold it
  without ever answering for it. Both are kept, as two commits.

- **Runs in the forks of a check on several threads.** A thread takes the declarations of its
  round in increasing file order, so the argument for runs carries over (a run goes on only to
  a declaration at a later place, and ends where the trusted built-ins change). Built with
  three tests, and measured on the prefix with eight threads against the head, started
  together on eight cores each and again with the cores exchanged. The work fell and the time
  rose: steps 177.2 M → 126.6 M, checking 73.5 → 171.2 s and 79.5 → 140.0 s, CPU 216 → 1,729 s
  and 233 → 645 s, peak RSS 989 → 1,538 MB and 910 → 1,567 MB. The run with runs allocated
  6.9 GB against 3.1 GB, made 44 full collections against 22 and 534,529 voluntary context
  switches against 9,053. Eight threads that each grow and drop memos of a million terms
  spend their time waiting for one another in the allocator; that is the suspicion, not a
  finding. Dropped, and the first thing to take up again: the steps say what is there.

- **Keeping a constant's instantiated type and value for good once it is asked for a second
  time**, so that later runs find them. A throwaway build counted, on the prefix at the head:
  869,557 instantiations of types (28.6 M steps) for 362,264 distinct instances, and 644,452 of
  values (25.4 M steps) for 185,439. An instance asked for a third time or later accounts for
  8.6 M and 9.1 M of those steps, a third of the 54.4 M, and making the second-time ones
  permanent would add 3.1 million terms to an arena of 15.2 million. That is 3 to 4% of the
  time for a fifth more terms. Not built: most of the work is on instances that are asked for
  once or twice, and no memo helps with those.

### What is left

One thread is about 2.5 times as fast as the base `334b12d` and an order of magnitude is
still far off. What this pass did was stop the checker forgetting; what it did not touch is
how the work itself is done. In the order of what the evidence says each is worth:

1. *Reduction without substitution.* `Subst.TraverseCore` is 39% of the time at the head, and
   beta reduction was 37% of the substitution visits on the prefix and 67% on `Init` at the
   base. An abstract machine for weak head normal form (a term, an environment of delayed
   arguments, a stack) visits only the part of a body that the head reaches, and reads back a
   term only when one is stored or compared. The reducts it reads back are the ids
   substitution gives, so memos, runs and binder variables keep working around it. This is
   what the checkers that retire a twentieth of the instructions of Lean's kernel on Mathlib
   do. An estimate, not a measurement: 20 to 35% of the time on one thread.
2. *Universe levels carried, not substituted.* `InstantiateLevelsCore` is 19.1% of the time
   with what it calls. The counts above show that it is not repetition: two thirds of the
   steps are for instances seen once or twice. Carrying the universe arguments beside the term
   and substituting only what reduction or comparison reaches is the same idea as the first
   point, for levels. Estimate: 10 to 15%.
3. *Runs on several threads*, once it is known where the time went in the experiment above.
   The steps fell 29% on eight threads.
4. *Typing an application without instantiating the domain.* The domains an argument is
   checked against were 14% of the substitution visits at the base. Most arguments have
   exactly the type the domain asks for: comparing the argument's type with the domain under
   the arguments so far, node by node and by id wherever the domain is closed, builds nothing
   and falls back to today's route on the first difference. Estimate: 3 to 6%.
5. *Runs that outlive an inductive type.* 1,609 of the 1,617 runs on the prefix end at one. Its
   recursor types must persist, and today that means above nothing that will be rolled back.
   Not measured.
6. The profile's small items: `CheckLevelParamsDeclared` 2.5% (a walk over every declaration's
   whole type and value), reading the clock 0.7%.

## 12 December 2026 — the same two changes, measured again

*Correction: the runs of this section were not confined to the cores it names. The processes
could use every CPU of the machine. See the section "the runs that were not pinned" below
for what that leaves standing.*

Head `6b4a63d` (the code of `3bb78fb`; the build `bin-z31`) beside `67966fb` (`bin-z30`) and
the base `334b12d`, all of Mathlib. Started together at 16:20: on one thread two pairs of the
two builds on four cores of NUMA node 0, the builds on opposite sides in the second pair, and
the base on a fifth core; on eight threads one pair on node 1. When that pair had ended, the
same with the cores exchanged, and then the head on sixteen threads; the runs on one thread
went on beside all of them. 16 GiB each. Every run is accepted and every line of its report
about the file is the base's.

The machine was more than busy: a one-minute load of 135 to 241, and the cores themselves
shared with other work. A run on one thread got its core for about 63% of the time (2,123 s
of CPU in 3,408 s), so the wall times are far above those of the sections before, and wall
time is compared here only within a pair. CPU time is the steadier figure on one thread.

| Build, threads | Wall s | Read s | Check s | CPU s | Peak RSS KiB |
|---|---:|---:|---:|---:|---:|
| Base `334b12d`, 1 | 5,822 | 265.1 | 5,555.3 | 3,903 | 6,882,952 |
| `67966fb`, 1 | 3,408 | 146.4 | 3,257.2 | 2,123 | 5,235,696 |
| `67966fb`, 1, the other pair | 3,437 | 128.8 | 3,305.8 | 2,125 | 5,229,812 |
| Head, 1 | 2,483 | 177.3 | 2,303.3 | 1,574 | 5,249,908 |
| Head, 1, the other pair | 2,482 | 154.8 | 2,325.2 | 1,593 | 5,303,524 |
| `67966fb`, 8 | 1,088 | 178.5 | 907.1 | 2,160 | 5,825,484 |
| Head, 8 | 844 | 139.3 | 702.8 | 2,520 | 5,867,096 |
| `67966fb`, 8, cores exchanged | 1,176 | 204.3 | 969.1 | 4,287 | 6,243,328 |
| Head, 8, cores exchanged | 1,004 | 199.4 | 798.0 | 2,563 | 5,999,880 |
| Head, 16 | 758 | 169.9 | 584.9 | 3,852 | 6,440,132 |

**One thread.** Checking fell 29.3% and 29.7% in the two pairs, wall time 27.1% and 27.8%, CPU
25.9% and 25.0%. With the pair of the section before (30.9%, CPU 25.6%) that is three pairs,
the builds on either side, that agree: a quarter of the CPU time, and somewhat more of the
checking time. The work counters are the ones recorded there in every run (substitution visits
7,483.8 M → 5,388.3 M, probe steps 4,892.5 M → 3,550.5 M; 5,921 runs, 708,773 declarations
continuing one; early comparisons given up 139 → 64). Against the base `334b12d` beside it the
head on one thread is 2.35 times as fast in wall time and 2.46 times in CPU time (`67966fb`:
1.70 and 1.84 times). Peak memory is within 1.5% either way.

**Eight threads**, where only the binder variables apply (4 runs of declarations, none
continued): checking fell 22.5% in the first pair and 17.7% with the cores exchanged, wall
time 22.4% and 14.6%; substitution visits 7,606 M → 6,331 M (16.8% fewer) and probe steps
5,189 M → 4,517 M. The first pass took 133.4 and 138.2 s against 164.8 and 165.4 s. The CPU
times of these four runs do not say anything: 2,160 and 4,287 s for the same build doing the
same work, and the head's 2,520 s above the first of them with a sixth less work. Voluntary
context switches went the same way (66,459 and 767,285 for `67966fb`; 548,416 and 300,559 for
the head). Threads that wait for one another on a machine this loaded are counted as busy;
what they wait for was not found out. Against the base beside them the head on eight threads
is 6.9 times as fast end to end in the first pair and 5.8 times with the cores exchanged,
`67966fb` 5.4 and 5.0 times, and the head on sixteen threads 7.7 times. The earlier table had
7.0 times for `11cb8eb` on eight threads on a machine that left the short runs more of their
cores, so these ratios are not to be set beside that one: the pairs are what was measured.

The Arena's 269 tests on the head's build have the base's status test for test, on one thread
and with `DIESIS_JOBS=4` (four and one at a time on four cores, 900 seconds each).

## 12 December 2026 — advancing the mark when freezing the arena

A regression test on `6b4a63d` looked up a freshly sealed application while the arena was
frozen. The lookup missed and attempted a forbidden write. Advancing the scratch boundary
when the entries move fixes that lookup and lets rollback find them in the main table.
This is a correctness fix. One thread does not freeze its arena. The control on `Init`,
base and fix started together on cores 8 and 13 and then exchanged, gave 68.1 → 67.7 and
72.9 → 71.4 seconds checking, 69.69 → 67.72 and 69.96 → 69.90 seconds of process CPU.
All four runs accepted, with 26.214 million steps and 229.006 million substitution visits.

## 12 December 2026 — filtering collisions in the term tables

The index in a slot does not need all 32 bits. Keeping the unused part of the hash in the
same word lets most collisions pass without a random node read. The key still has to match
in full ([design](design.md), section 2). Tests include two different bound variables with
the same 32-bit hash. Four faults were injected separately. The tests caught ignoring an
operand on a hit, losing the fork's scratch origin, copying a slot unchanged through growth
and omitting the hash on sealing.

One thread, both sides started together, explicit CPU affinity and memory on node 0, 16 GiB
per process. CPU is user plus system for the whole process. The loading pairs used
`DIESIS_LIMIT=1` and deliberately stopped after one declaration, so they give no verdict on
Mathlib. The prefix pairs checked all 100,000 declarations. Neither path freezes the arena,
so the preceding boundary fix has no effect here. The baseline was the build of `6b4a63d`.

| Input | Cores | Read s | Check s | CPU s | Peak MiB |
|---|---|---:|---:|---:|---:|
| Full Mathlib, loading | 3, 4 | 157.5 → 140.4 | — | 106.25 → 92.22 | 5,099 → 5,099 |
| Full Mathlib, loading | 4, 3 | 139.6 → 139.5 | — | 106.80 → 96.65 | 5,097 → 5,098 |
| Mathlib prefix | 0, 1 | 29.4 → 24.4 | 265.9 → 178.4 | 160.66 → 153.19 | 941 → 941 |
| Mathlib prefix | 1, 0 | 25.0 → 27.8 | 164.4 → 182.9 | 161.43 → 152.99 | 941 → 940 |

The core mattered more than the change for wall time. Summed process CPU fell 11.4% in
the loading runs and 4.9% in the prefix pairs. The probe counts were unchanged, 226.799 M
in the loading runs and 411.811 M on the prefix. All four prefix checks accepted with
99.351 M steps and 574.273 M substitution visits.

## 12 December 2026 — one stack of unfinished parents in substitution

The interpreter can run a child immediately and deliver its result to its parent. A
parent is pushed once. It stores the depth to restore and any child results needed for
rebuilding. This removes the queue of visits to siblings and the stack of results,
including the writes and reads for children that need no work. Merely changing the
backing storage of the old stacks had been tried before. The order and the number
of visits and rebuilds are the same. A skipped node needs no memo access. A lifted
argument can still take a whole traversal, so its result is memoised.

Mathlib prefix, one thread, the preceding change to the intern slots on both sides.
Both processes started together, memory on node 0. CPU includes loading.

| Cores | Read s | Check s | CPU s | Peak MiB |
|---|---:|---:|---:|---:|
| 8, 13 | 28.2 → 29.3 | 189.7 → 175.0 | 163.00 → 152.51 | 942 → 959 |
| 13, 8 | 26.4 → 32.2 | 213.7 → 193.0 | 165.82 → 155.45 | 940 → 959 |

All four accepted with 99.351 M steps, 574.273 M visits and 411.811 M probes.
Summed CPU fell 6.3%. The optional sharing diagnostic now counts a revisit even
when the memo answers it. The tests caught all five separate faults tried here,
swapping application children, using the wrong depth after a binder, reusing filled
slots, failing to memoise the lifted argument and omitting the depth increment in
a product body.

### Other ways to avoid the traversal

A fresh sample of the starting build put 45.68% of samples in substitution including
callees, 41.40% in its own code. On the same denominator 26.27 points came through
inference and 16.86 through weak head reduction. Level instantiation accounted for
19.11% including callees. The goal was to interpret an open expression once and
supply many substitutions, ideally evaluating only the parts demanded by inference
or head reduction.

These prototypes are **discarded**. The timed tests are separate changes against
the starting build on the Mathlib prefix, one pinned core each on node 0, started
together then exchanged. CPU includes loading. Each pair accepted. Work counters
alone are given for two instrumentation runs that had no simultaneous control.

| Prototype | Check s, first pair | CPU s | Check s, exchanged | CPU s |
|---|---:|---:|---:|---:|
| Compile a substitution program on second use | 187.7 → 163.5 | 160.54 → 156.00 | 172.0 → 160.1 | 157.24 → 153.70 |
| Share level substitutions within a run | 171.4 → 184.6 | 155.09 → 162.13 | 198.2 → 186.3 | 156.85 → 165.72 |
| Match open domains against actual types | 183.1 → 169.2 | 159.25 → 152.76 | 181.4 → 163.3 | 155.39 → 148.71 |
| Keep a separate result stack, omit leaf memo | 231.0 → 153.5 | 157.54 → 147.94 | 187.1 → 209.5 | 155.05 → 144.38 |
| One stack, omit leaf memo | 179.7 → 155.5 | 159.54 → 149.58 | 170.5 → 150.2 | 162.00 → 148.51 |

- A program for a root stored one instruction per open node and binder depth,
  referring to closed children by id and open ones by register. It expired at the next
  rollback. Recorded visits fell from 574.273 M to 431.142 M, but replay counts one
  instruction per node and omits compilation. The 2.5% CPU saving did not pay for
  a second substitution implementation. In a separate instrumented run, by 14.5 M
  nontrivial instantiations 204.2 M visits had gone to first uses of a body and 160.2 M
  to fifth or later uses. A first-use interpreter matters even with a good compiler.
- Sharing level substitutions keyed by the node and an interned sequence of parameter
  and level pairs cut level steps from 54.427 M to 40.407 M and total steps from
  99.351 M to 85.346 M. The larger tables cost time and space. Peak MiB went from
  942 to 1,272 and 941 to 1,226. Delaying the substitution would avoid constructing
  parts that reduction never inspects, even for an instance seen only once.
- An application-only structural comparison used the spine as the substitution, falling
  back to ordinary instantiation and comparison at the first mismatch. It cut visits
  to 528.650 M and probes to 392.860 M. Saving 4.2% CPU came with 47 to 49 MiB
  extra peak memory and another path that could accept an argument. A separate attempt
  checked lambdas directly against products with identical domains. Visits fell to
  519.985 M (abstraction 69.597 M → 11.977 M), probes to 376.414 M, but steps rose
  to 99.604 M. Neither additional checking path is in the kernel.
- Reusing binder variables by type and the number of live variables of that type
  reduced steps to 95.137 M and visits to 566.392 M. It lost the ordering of ids
  that lets abstraction skip subtrees, raising abstraction visits to 92.344 M.
- Both traversals without a leaf memo increased visits to 590.290 M. A shared variable
  below a binder can require lifting a large open argument for each occurrence.
  Keeping these results in the single stack version restored 574.273 M visits.
  Before the change to intern slots, that version took 190.2 → 169.0 and
  175.2 → 159.6 s checking, 162.18 → 153.88 and 160.11 → 144.96 s CPU.

### Rechecking runs in the workers

The earlier eight-worker trial of runs reported 913% CPU for one process. Eight
pinned CPUs cannot supply that. On this host the user service cgroup exposed
`cpu memory pids` and lacked the cpuset controller. A profiling process started
with only the unit's CPU setting had 64 server GC threads. The repeat used
`taskset` before runtime startup and bound memory to the same NUMA node on both
sides. The eight-worker processes then had eight server GC threads each, one per
assigned CPU, verified in `/proc`. This was reason to rerun the earlier discarded
build. In each pair the control was the starting build of this pass.

| Workers | Prefix check s | Process CPU s | Steps M | Peak MiB | Voluntary context switches |
|---|---:|---:|---:|---:|---:|
| 3 | 178.1 → 154.3 | 208.30 → 196.80 | 174.46 → 112.07 | 854 → 1,029 | 3,824 → 3,573 |
| 3, exchanged | 169.7 → 212.0 | 215.20 → 198.54 | 174.37 → 109.55 | 834 → 987 | 2,951 → 3,907 |
| 8 | 149.0 → 181.2 | 245.54 → 254.54 | 177.25 → 124.68 | 872 → 1,313 | 7,362 → 16,178 |
| 8, exchanged | 121.0 → 122.5 | 238.04 → 253.16 | 177.31 → 126.91 | 858 → 1,426 | 9,524 → 17,061 |

The extreme slowdown disappeared. At eight workers allocation still rose from
3.0 and 3.1 GB to 6.8 and 6.9 GB. Full collections rose from 23 and 22 to 47
each time. Probes rose from 587.0 to 642.3 M and 588.6 to 654.6 M despite fewer
steps. Runs alone lost CPU in both orders.

A separate diagnostic used the same discarded worker binary on both sides,
four workers on four CPUs each, on `Init`. GC thread affinity was disabled inside
both CPU sets. The controls used four server GC threads and finished in 70.35
and 68.13 s of process CPU. Forcing the runtime processor and GC heap counts
to 64 reproduced a stall. The 64 GC threads alone accumulated 172.95 and 147.20
CPU seconds before the diagnostics were stopped, measured from per-thread user
and system ticks. In the first order, the checking threads stayed at 16.56 CPU
seconds while the GC threads went from zero to 172.95. These are lower bounds
for GC cost, with no verdict or completion time for the forced cases. Excess
GC threads can account for such a stall. No thread-level trace of the earlier
913% run is available to attribute its exact cost.

A second prototype let a worker take consecutive groups, with the group size
given by the integer square root of the average number of declarations per
worker in that round. This aims to share more local definitions while keeping
several groups available for load balancing. On eight cores per side, then
exchanged, steps fell from 177.24 to 108.08 M and 177.09 to 108.40 M. Process
CPU fell from 227.28 to 213.72 and 237.45 to 223.96 s. Checking took
133.3 → 161.3 and 164.2 → 136.1 s, essentially unchanged in sum, and peak
memory rose from 822 to 1,285 and 877 to 1,333 MiB. Dropped. To make this
pay, the next experiment should reuse empty private memo storage across
rounds and measure collection time and time spent waiting for the last worker.
No cached answer could cross the round boundary.

## 12 December 2026 — scratch boundary, packed slots and substitution together

The starting build (`6b4a63d`) against `46fa74f`. Each row is a pair started
together, the second row of each input with cores exchanged. CPU is process user
plus system time, including loading. Each process had a 16 GiB memory limit. CPU
affinity was set explicitly before starting the runtime. Memory was bound to
node 0 for one thread and node 1 for eight. Steps, visits and probes are in
millions. The several-thread counts vary with the assignment of work to forks.

| Input | Threads | Cores, base / changed | Read s | Check s | CPU s | Steps | Substitution visits | Intern probes | Peak MiB |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|
| Init | 1 | 0 / 1 | 19.8 → 16.8 | 87.7 → 60.9 | 74.82 → 62.83 | 26.214 → 26.214 | 229.006 → 229.006 | 138.716 → 138.716 | 540 → 578 |
| Init | 1 | 1 / 0 | 19.3 → 19.4 | 77.6 → 80.2 | 69.99 → 65.21 | 26.214 → 26.214 | 229.006 → 229.006 | 138.716 → 138.716 | 581 → 536 |
| Prefix | 1 | 0 / 1 | 34.3 → 32.3 | 234.9 → 167.7 | 173.43 → 152.88 | 99.351 → 99.351 | 574.273 → 574.273 | 411.811 → 411.811 | 942 → 959 |
| Prefix | 1 | 1 / 0 | 38.0 → 38.1 | 236.3 → 237.2 | 179.65 → 157.45 | 99.351 → 99.351 | 574.273 → 574.273 | 411.811 → 411.811 | 944 → 958 |
| Mathlib | 1 | 3 / 4 | 172.8 → 201.3 | 1846.9 → 1705.2 | 1457.17 → 1291.63 | 954.304 → 954.304 | 5388.265 → 5388.265 | 3550.500 → 3550.500 | 8925 → 7610 |
| Mathlib | 1 | 4 / 3 | 151.9 → 151.9 | 1806.7 → 1623.2 | 1392.21 → 1242.68 | 954.304 → 954.304 | 5388.265 → 5388.265 | 3550.500 → 3550.500 | 8954 → 7568 |
| Init | 8 | 16–23 / 24–31 | 9.3 → 9.5 | 38.5 → 38.6 | 93.59 → 86.19 | 57.427 → 57.497 | 357.940 → 358.262 | 220.861 → 219.627 | 536 → 532 |
| Init | 8 | 24–31 / 16–23 | 9.1 → 9.1 | 41.4 → 38.6 | 92.56 → 85.17 | 57.435 → 57.329 | 358.007 → 357.393 | 220.308 → 219.687 | 507 → 548 |
| Prefix | 8 | 16–23 / 24–31 | 13.8 → 13.3 | 40.4 → 40.7 | 198.66 → 174.44 | 177.385 → 177.228 | 716.913 → 716.695 | 588.627 → 580.448 | 861 → 871 |
| Prefix | 8 | 24–31 / 16–23 | 16.0 → 12.8 | 52.0 → 47.3 | 209.85 → 183.32 | 177.330 → 177.224 | 716.887 → 716.499 | 587.532 → 579.707 | 964 → 893 |
| Mathlib | 8 | 16–23 / 24–31 | 167.5 → 143.8 | 1241.3 → 1323.2 | 1975.38 → 1780.34 | 1427.120 → 1426.313 | 6331.213 → 6329.018 | 4523.617 → 4485.579 | 5119 → 4977 |
| Mathlib | 8 | 24–31 / 16–23 | 140.8 → 130.7 | 638.7 → 590.7 | 1726.67 → 1570.61 | 1426.788 → 1426.826 | 6329.859 → 6330.116 | 4519.403 → 4490.491 | 4987 → 4927 |

On full Mathlib with one thread, summed checking time fell 8.9%, process CPU
11.1% and reading plus checking 7.5%. Reading alone took longer in one pair
and tied in the other. The one-thread process used workstation GC, with peak
memory well above the earlier measurements using server GC. With eight workers,
summed process CPU fell 9.5% and checking time rose 1.8%. Reading plus checking
was effectively unchanged at 2,188.3 → 2,188.4 s. The machine was shared.
Even with the same binary and eight pinned cores, checking took nearly twice as
long in one pair as in the other. Neither configuration reached a 25% saving.

All eight full Mathlib runs accepted with the reference counts, including
714,712 checked, 0 failures, 0 budget refusals, 7,246 recursors identical
and 37 by definitional equality. All seven smaller libraries matched the
reference on one and eight threads. All 269 Arena statuses matched on one
and four threads, including two timeouts. The suite passed all 953 tests.

The next target is the work shared by inference and head reduction. In the
starting profile even eliminating all the substitution samples reached through
head reduction would save at most 16.86 points directly. A larger gain needs
to avoid opening terms in inference too. One possible first step is to carry a
function body, its universe arguments and the spine supplying its bound variables
until the next product or lambda is demanded. Compare each materialised result
against eager substitution before using the new representation for equality.
Keep suspended terms local to that operation until their identity and lifetime
can be proved across a rollback. The tests above give no performance result
for that design.

## 12 December 2026 — the runs that were not pinned

**What was wrong.** From "checking on several threads" to "the same two changes, measured
again", every run was started as a systemd user unit with `AllowedCPUs=` naming its cores. On
this machine that property does nothing for a user unit: the cpuset controller is not delegated
to the user's units (their `cgroup.controllers` lists `cpu memory pids`), and `nproc` inside
such a unit answers 64. So each of those processes could run on any of the machine's 64 CPUs,
the runtime saw 64 processors, and the server collector was sized for them. `MemoryMax=16G` and
the binding of memory to one NUMA node did apply. The sections concerned carry a note. The
pairs of "instantiating the type of one projected field" and everything from "advancing the
mark when freezing the arena" on were pinned with `taskset` and are not concerned.

**What that leaves standing.**

- Every verdict and every count of those sections: they do not depend on where a process runs.
  So do the work counters on one thread (steps, substitution visits, probe steps), which are
  the same in the pinned runs below.
- The comparisons within a pair, as comparisons on this machine with all of its CPUs
  available: both sides of a pair were started the same way.
- Not standing: that a run had the cores its section names, and with it "cores exchanged",
  which exchanged nothing; the times by number of threads as times on that many CPUs; every
  ratio against the base given as the Arena's shape (8 CPUs), among them 7.0 times for
  `11cb8eb` and 6.9, 5.8 and 7.7 times in "the same two changes, measured again"; and the peak
  memory of one thread, about 5.2 GiB there, which was measured with the server collector on 64
  processors. On one CPU the runtime uses the workstation collector and the peak is higher
  (below).

**Measured again, pinned.** `taskset -c` before the runtime starts, so that the runtime sees
only those CPUs; each process's `Cpus_allowed_list` was read from `/proc` while it ran and was
the list given, and `nproc` under the same mask was 1, 8 or 16. All of Mathlib, 16 GiB each,
memory bound to the NUMA node of the CPUs. The base is `334b12d`; `6b4a63d` is the build before
the three changes of the sections above (scratch boundary, packed slots, substitution); the
head is `c320b64`. Started together at 19:01: the three builds on one CPU each (0, 1, 2), the
base on 8–15, and the pair on eight threads on 16–23 and 24–31. When the pair had ended, the
pair again with the CPUs exchanged, then the head on one thread on 16–23, then the head on
sixteen threads on 16–31. The machine's one-minute load was 112 to 181 throughout, so the CPUs
a run was confined to were shared with other work. All ten runs are accepted and every result
line of each is the reference run's.

| Build, checking threads | CPUs | Wall s | Read s | Check s | CPU s | Peak RSS KiB |
|---|---|---:|---:|---:|---:|---:|
| Base `334b12d`, 1 | 0 | 4,266.0 | 198.0 | 4,065.7 | 3,436.2 | 10,861,348 |
| `6b4a63d`, 1 | 1 | 1,657.2 | 132.1 | 1,523.1 | 1,433.7 | 9,166,256 |
| Head, 1 | 2 | 1,473.9 | 110.8 | 1,361.5 | 1,254.5 | 7,747,240 |
| Base `334b12d`, 1 | 8–15 | 3,906.0 | 178.4 | 3,726.3 | 3,309.9 | 6,704,000 |
| Head, 1 | 16–23 | 1,818.8 | 156.1 | 1,661.2 | 1,334.7 | 5,079,984 |
| `6b4a63d`, 8 | 24–31 | 825.8 | 169.4 | 654.5 | 2,020.6 | 5,942,772 |
| Head, 8 | 16–23 | 743.2 | 142.7 | 598.8 | 1,774.5 | 5,549,556 |
| `6b4a63d`, 8, CPUs exchanged | 16–23 | 937.0 | 193.6 | 741.8 | 1,959.5 | 5,395,084 |
| Head, 8, CPUs exchanged | 24–31 | 1,181.7 | 182.6 | 994.8 | 1,748.9 | 5,656,740 |
| Head, 16 | 16–31 | 617.7 | 121.4 | 494.5 | 1,620.3 | 6,146,880 |

**One CPU.** Against the base the head is 2.89 times as fast in wall time, 2.99 times in
checking time and 2.74 times in CPU time; `6b4a63d` was 2.57 and 2.40 times in wall and CPU
time. From `6b4a63d` to the head checking fell 10.6%, CPU 12.5% and peak memory 15.5%, close to
what the pinned pairs of the section before found (8.9% and 11.1%). A process confined to one
CPU has the workstation collector, and its peak is well above that of the same build on eight
CPUs: 7.4 GiB against 4.8 GiB at the head, 10.4 GiB against 6.4 GiB at the base.

**Eight CPUs, the Arena's shape.** The base takes 3,906 s. The head on eight threads took
743 s in one run and 1,182 s in the other: 5.3 and 3.3 times as fast end to end. `6b4a63d`
took 826 and 937 s: 4.7 and 4.2 times. The head on one checking thread took 1,819 s, 2.1
times. The two runs of the head did the same work with the same CPU time (1,775 and 1,749 s),
so the 440 s between them is time in which its eight CPUs were given to other work; the run of
1,182 s had 874,296 involuntary context switches and used 1.6 CPUs on average while checking,
the run of 743 s used 2.7. From `6b4a63d` to the head, CPU time fell 12.2% and 10.7%; wall
time fell 10.0% in the first pair and rose 26.1% in the second, which says which side had the
busier CPUs and nothing about the builds. What the machine leaves a run is the larger part of
the spread, and the wall times on eight threads are to be read as a range. Eight threads on
eight CPUs do not use eight CPUs: in the better run the checking part used a third of them.

**Sixteen CPUs.** The head on sixteen threads took 618 s, 6.3 times as fast as the base on
eight CPUs, with 3.0 CPUs used on average while checking.

**Memory.** With eight threads the peak was 5.1 to 5.7 GiB, with sixteen 5.9 GiB, against
4.8 GiB for the head on one thread and 6.4 GiB for the base, both on eight CPUs. The state of
a thread does not multiply the total, and every run is far inside 16 GiB.

**The seven smaller libraries**, pinned the same way and started when the runs above had
ended: the base on 8–15, the head with `DIESIS_JOBS=8` on 16–23 and the head on one thread on
24–31, each sequence one library after another, the three sequences side by side under one
48 GiB limit. All twenty-one runs are accepted with the reference run's result lines. The
one-minute load was 95 to 233 and the CPUs of each sequence were shared with other work: the
head on one thread got 479.5 s of CPU in 1,111.2 s on cslib. So the wall times say little, and
CPU time on one thread is the figure to compare.

| Library | Base, 1 thread: wall s | CPU s | Head, 1 thread: wall s | CPU s | Head, 8 threads: wall s | CPU s | Peak RSS KiB, base / head 1 / head 8 |
|---|---:|---:|---:|---:|---:|---:|---|
| `Init` | 107.6 | 80.4 | 109.3 | 53.3 | 84.2 | 85.7 | 423,356 / 442,008 / 557,936 |
| std | 244.1 | 137.6 | 243.8 | 87.0 | 211.3 | 130.6 | 618,908 / 608,140 / 665,676 |
| cslib | 1,421.8 | 791.8 | 1,111.2 | 479.5 | 681.1 | 611.6 | 2,090,484 / 2,068,588 / 1,948,024 |
| cedar | 201.5 | 172.7 | 241.2 | 139.4 | 108.2 | 170.7 | 909,524 / 930,292 / 1,063,696 |
| con-leche | 190.2 | 156.6 | 128.6 | 101.4 | 125.9 | 152.6 | 890,300 / 793,800 / 942,512 |
| navier-stokes-euler | 933.3 | 834.8 | 486.2 | 253.4 | 464.3 | 410.0 | 1,358,760 / 1,269,920 / 1,305,200 |
| reachability | 56.3 | 52.4 | 73.0 | 46.2 | 26.7 | 54.5 | 720,932 / 653,956 / 1,640,084 |

Over the seven, CPU time on one thread fell from 2,226.3 to 1,160.2 s, 1.92 times; wall time
with eight threads was 1,701.7 s against the base's 3,154.8 s, on CPUs this busy.

**The Arena's tests** on the head's build, confined to two CPUs, two at a time with 900 seconds
each: the 238 tests and the 31 corner cases have the base's status test for test, on one thread
and with `DIESIS_JOBS=4`.

**Where that leaves the aim.** An order of magnitude in wall time has not been reached in any
pinned shape: 2.9 times on one CPU, 3.3 to 5.3 times on eight, 6.3 times on sixteen.

## 12 December 2026 — closure machine, lazy inference and worker runs

Base `c320b64` (`bin-z32`), five implementation commits (`7e64cd7` through `88e1614`).
A fresh `dotnet-trace` sample of the base on the Mathlib prefix attributed 45.7% of
checking samples to `Subst.TraverseCore` with callees, 19.1% to `InstantiateLevelsCore`
with callees, and 2.5% to `CheckLevelParamsDeclared`. On eight threads, worker runs had
previously been dropped twice because Gen2 dictionary churn doubled allocation and full
collections.

All pairs below were started simultaneously with explicit `taskset` CPU affinity before
runtime start, memory bound to the same NUMA node (`numactl --membind`), verified via
`/proc/<pid>/status` (`Cpus_allowed_list`), and a 16 GiB cgroup limit (`MemoryMax=16G`),
then repeated with the core sets exchanged. CPU is process user plus system seconds
including reading. Steps, substitution visits, intern probes and level-substitution steps
are in millions.

### Step-by-step commits

1. **`7e64cd7` — Evaluate weak head reduction on a closure machine.** Replaces eager
   substitution in `Whnf`, `WhnfCore` and `UnfoldAndReduce` with a Krivine-style closure
   machine carrying delayed bound-variable frames (`_envVals`, `_envFrames`), delayed
   universe-parameter environments (`_lEnvs`, `_lArgs`) and a flat argument stack
   (`_argStack`). Call-by-need thunk reuse (`WhnfPlus1`) caches full-WHNF bindings without
   changing any rule or rule order. All 959 tests pass and 7 separate injected faults are
   caught by `WhnfMachineTests`.
   - Prefix (1 thread, node 1, cores 22/23 & 23/22 vs `c320b64`): check 224.0 → 196.6 s
     and 224.2 → 205.4 s, CPU 153.11 → 140.10 s (−8.5%) and 151.76 → 139.21 s (−8.3%),
     steps 99.351 → 80.094 M, visits 574.273 → 563.968 M, probes 411.811 → 367.648 M,
     level steps 54.427 → 37.837 M, peak RSS 955 → 840 MiB.
   - `Init` (1 thread, node 1, cores 20/21 & 21/20 vs `c320b64`): check 87.9 → 86.9 s
     and 78.6 → 70.4 s, CPU 63.44 → 63.44 s and 63.34 → 61.08 s, probes 138.7 → 123.9 M,
     level steps 3.382 → 2.747 M, peak RSS 580 → 521 MiB, accepted with `y1` counts.

2. **`1493f7c` — Check applications and binders lazily without eager instantiation.**
   Walks visible `ForallE` binders of polymorphic constants on the level-environment stack
   in `InferApp`, matches arguments against unmaterialised domain closures via
   `ClosuresEqual`, and checks uncached theorem/bare applications, `Lam`-against-`ForallE`
   and `LetE` telescopes bidirectionally (recording verified terms in `_verifiedTerms` so
   shared subterms reuse `InferOnly`). Adds `TryIsVisiblyProp` in `IsProp` and reuses raw
   `Lam` binder domains when allocated free-variable ids strictly increase. All 966 tests
   pass and 7 injected faults are caught by `LazyInferTests`.
   - Prefix vs `7e64cd7` (1 thread, node 1, cores 18/19 & 19/18): check 157.5 → 149.7 s
     and 159.4 → 149.4 s, CPU 140.42 → 131.01 s (−6.7%) and 138.38 → 130.83 s (−5.5%),
     steps 80.094 → 59.657 M, visits 563.968 → 412.324 M, probes 367.648 → 268.481 M,
     level steps 37.837 → 19.656 M.
   - `Init` vs `7e64cd7` (1 thread, node 1, cores 16/17 & 17/16): CPU 63.89 → 61.23 s and
     61.73 → 63.32 s, visits 227.76 → 192.60 M, probes 123.90 → 108.99 M, peak RSS
     528 → 449 MiB, accepted with `y1` counts.

3. **`30740b3` — Eliminate redundant node lookups, projections and delta materialisations.**
   Passes `in Node` through `Subst.INodeMap` so `TraverseCore` reads each node once and
   short-circuits unchanged rebuilds; evaluates first full projections lazily on the
   closure stack without materialising sibling fields while caching repeated projections;
   chains strictly higher-priority single-side delta unfolds in `WhnfCoreUnfoldedChain`;
   and retains `CheckLevelParamsDeclared`'s visited set across consecutive declarations
   with matching universe parameters and arena epoch. All 969 tests pass and 5 injected
   faults are caught by `LevelParamCheckTests` and `WhnfMachineTests`.
   - Prefix vs `1493f7c` (1 thread, node 1): CPU 136.78 → 126.86 s (−7.3%) and
     133.76 → 128.00 s (−4.3%).
   - Cumulative `30740b3` vs `c320b64` on Prefix (1 thread, node 1): check 384.6 → 300.3 s
     (−21.9% summed), CPU 156.43 → 127.70 s and 145.67 → 123.18 s (−17.0% summed), steps
     99.351 → 66.721 M, visits 574.273 → 390.400 M, probes 411.811 → 265.441 M, level
     steps 54.427 → 23.022 M, peak RSS 954 → 856 MiB.

4. **`a4ae53b` — Reuse cleared fork storage and run bounded contiguous worker runs.**
   Clears and transfers empty `ExprArena._scratchSlots` (`<= 1 << 20`) and all 28 empty
   `TypeChecker` memo/stack containers across parallel rounds (`TakeStorageOf`, permanently
   disabling the spent fork), raises fork `EmptyCache` retention to 65,536, and runs
   bounded contiguous per-worker runs (`ForkRunTerms = RunTerms / jobs`,
   `DefaultForkChunk = 16`, strictly increasing `info.Order`, fixed `BuiltinsMaskAsOf`,
   per-declaration `_declaration`/`_argumentFailures`/`_earlyStepsSpent` reset). All 975
   tests pass and 5 injected faults are caught by `ParallelCheckTests`.
   - Parameter sweep on Prefix (`DIESIS_JOBS=8`, node 1, chunk 16):
     - `ForkRunTerms` 0 / 32k / 64k / 128k (kept) / 256k: CPU 161.26 / 145.13 / 145.49 /
       142.62 / 140.98 s, steps 100.54 / 83.87 / 80.97 / 78.75 / 77.26 M, alloc 1.8 / 1.7
       / 1.7 / 1.7 / 2.7 GB, Gen2 GCs 18 / 18 / 18 / 19 / 22, peak RSS 782 / 799 / 847 /
       938 / 1,073 MiB. 128k (`RunTerms / jobs`) sits at the knee before allocation and
       Gen2 collections jump at 256k.
     - `ForkChunk` 1 / 8 / 16 (kept) / 32 at 128k: steps 85.18 / 80.76 / 78.75 / 77.92 M,
       visits 441.55 / 426.52 / 420.29 / 418.30 M, CPU 146.05 / 136.80 / 142.62 / 137.21 s.
   - Prefix vs `30740b3` (`DIESIS_JOBS=8`, node 1, 16–23 vs 24–31 & swapped): CPU
     148.86 → 138.31 s (−7.1%) and 161.10 → 144.09 s (−10.6%), summed −8.9%; steps
     100.4 → 78.9 M (−21.4%), visits 475.3 → 420.7 M (−11.5%), alloc 2.1 → 1.7 GB,
     Gen2 GCs 20 → 18–19, peak RSS 888/891 → 827/824 MiB.
   - `Init` 1-thread control vs `30740b3` (node 0, cores 2/3 & 3/2): CPU 52.70 → 51.56 s
     and 53.43 → 52.97 s, identical work counters, accepted with `y1` counts.

5. **`88e1614` — Raise polymorphic lazy threshold and cache alternating level checks.**
   Replaces the one-use gates (`_unfoldedOnce`, `_constTypeSeenOnce`) with hit counters
   governed by `PolyCacheThreshold` (default 7, `DIESIS_POLY_CACHE`), keeping cold
   polymorphic constant types and applied definitions lazy on the level-environment stack
   while still caching hot instances; expands `CheckLevelParamsDeclared` to an 8-slot ring
   cache keyed by `(declared level parameter list, arena epoch)`. All 977 tests pass (0
   warnings, no suppressions) and 3 injected faults are caught by `LazyInferTests` and
   `LevelParamCheckTests`.
   - Simultaneous 8-point `DIESIS_POLY_CACHE` sweep on Prefix (1 thread, node 1, CPUs 24–31):

| `DIESIS_POLY_CACHE` | Check s | CPU s | Steps M | Visits M | Probes M | Level M | Peak MiB |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 175.9 | 137.70 | 95.163 | 389.639 | 301.355 | 51.222 | 880 |
| 1 | 175.5 | 128.55 | 66.721 | 390.400 | 265.441 | 23.022 | 917 |
| 2 | 150.2 | 123.83 | 57.205 | 390.732 | 253.823 | 13.634 | 858 |
| 3 | 158.4 | 122.71 | 53.994 | 390.958 | 250.788 | 10.492 | 849 |
| 5 | 140.6 | 120.99 | 50.364 | 391.194 | 247.071 | 6.958 | 842 |
| 7 (kept) | 143.3 | 121.56 | 48.863 | 391.366 | 246.103 | 5.515 | 843 |
| 15 | 148.3 | 120.09 | 46.991 | 391.690 | 248.669 | 3.768 | 840 |
| 255 | 155.6 | 122.07 | 46.306 | 392.404 | 252.851 | 3.563 | 857 |

   - Prefix vs `a4ae53b` (1 thread, node 1, cores 18/19 & 19/18): CPU 129.38 → 123.26 s
     (−4.7%) and 114.86 → 113.10 s (−1.5%), summed −3.2%; steps 66.721 → 48.863 M (−26.8%),
     probes 265.441 → 246.103 M (−7.3%), level steps 23.022 → 5.515 M (−76.0%), peak RSS
     855/858 → 841/840 MiB.

### Final paired results (`c320b64` → `88e1614`)

| Input | Threads | Cores, base / after | Read s | Check s | CPU s | Steps M | Visits M | Probes M | Level M | Peak MiB |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `Init` | 1 | 20 / 21 | 22.9 → 20.3 | 74.8 → 69.3 | 63.90 → 60.57 | 26.214 → 33.226 | 229.006 → 186.196 | 138.716 → 107.294 | 3.382 → 0.772 | 573 → 455 |
| `Init` | 1 | 21 / 20 | 24.1 → 17.7 | 71.3 → 74.7 | 63.18 → 58.03 | 26.214 → 33.226 | 229.006 → 186.196 | 138.716 → 107.294 | 3.382 → 0.772 | 578 → 466 |
| Prefix | 1 | 22 / 23 | 33.9 → 39.3 | 211.1 → 176.9 | 150.20 → 121.21 | 99.351 → 48.863 | 574.273 → 391.366 | 411.811 → 246.103 | 54.427 → 5.515 | 959 → 843 |
| Prefix | 1 | 23 / 22 | 39.8 → 28.7 | 178.9 → 138.0 | 140.75 → 110.37 | 99.351 → 48.863 | 574.273 → 391.366 | 411.811 → 246.103 | 54.427 → 5.515 | 960 → 848 |
| Mathlib | 1 | 3 / 4 | 138.7 → 138.7 | 1,332.9 → 998.3 | 1,207.99 → 890.07 | 954.304 → 457.106 | 5,388.265 → 3,653.799 | 3,550.500 → 2,093.803 | 533.045 → 52.464 | 7,562 → 6,070 |
| Mathlib | 1 | 4 / 3 | 109.8 → 111.8 | 1,222.7 → 893.3 | 1,190.63 → 893.39 | 954.304 → 457.106 | 5,388.265 → 3,653.799 | 3,550.500 → 2,093.803 | 533.045 → 52.464 | 7,579 → 6,038 |
| `Init` | 8 | 16–23 / 24–31 | 7.4 → 7.4 | 18.9 → 18.9 | 80.33 → 62.66 | 57.498 → 39.959 | 358.326 → 214.083 | 220.238 → 137.191 | 13.095 → 0.841 | 529 → 522 |
| `Init` | 8 | 24–31 / 16–23 | 7.1 → 7.1 | 21.9 → 17.3 | 84.54 → 58.46 | 57.432 → 38.932 | 357.825 → 210.089 | 220.198 → 135.268 | 13.090 → 0.838 | 546 → 546 |
| Prefix | 8 | 16–23 / 24–31 | 14.4 → 14.3 | 55.9 → 46.6 | 180.05 → 127.70 | 177.162 → 56.885 | 716.434 → 422.535 | 580.086 → 310.320 | 104.256 → 6.399 | 879 → 976 |
| Prefix | 8 | 24–31 / 16–23 | 17.7 → 17.3 | 56.4 → 39.2 | 195.85 → 133.99 | 177.231 → 56.743 | 716.492 → 422.427 | 580.436 → 310.551 | 104.303 → 6.399 | 817 → 913 |
| Mathlib | 8 | 16–23 / 24–31 | 159.2 → 191.1 | 830.1 → 461.5 | 1,697.37 → 1,069.70 | 1,426.561 → 504.407 | 6,329.114 → 3,855.481 | 4,486.370 → 2,380.378 | 832.842 → 58.039 | 4,982 → 4,965 |
| Mathlib | 8 | 24–31 / 16–23 | 134.9 → 134.9 | 386.7 → 242.6 | 1,623.76 → 1,043.90 | 1,426.975 → 504.575 | 6,331.063 → 3,857.423 | 4,486.578 → 2,406.053 | 832.979 → 57.983 | 5,713 → 4,949 |

Summed over both core orders on full Mathlib:
- **One thread**: checking fell 26.0% (2,555.6 → 1,891.6 s), process CPU 25.6%
  (2,398.62 → 1,783.46 s), steps 52.1%, substitution visits 32.2%, intern probes 41.0%,
  level-substitution steps 90.2%, allocation 38.3% (31.1 → 19.2 GB), and peak RSS 20.0%
  (7,571 → 6,054 MiB).
- **Eight threads (`DIESIS_JOBS=8`)**: checking fell 42.1% (1,216.8 → 704.1 s; 242.6 s in
  the less-contended core order, 377.5 s reading plus checking), process CPU 36.4%
  (3,321.13 → 2,113.60 s), steps 64.6%, visits 39.1%, probes 46.7%, level steps 93.0%,
  allocation 38.6% (21.1 → 12.95 GB), Gen2 collections 31 → 29, and 705,718–705,739 of
  714,716 declarations ran inside worker runs across 5,506–5,527 runs.

All eight full Mathlib runs accepted with result lines identical to `y1/mathlib.out`
(714,712 checked, 4 assumed, 0 failed, 0 budget, 7,162 inductives, 7,246 identical and
37 definitionally equal recursors, 24 of 24 built-ins). All 269 Arena tests matched `y1`
test for test on one thread and with `DIESIS_JOBS=4` (`269 tests, 0 differences. Status
counts {0: 152, 1: 115, 124: 2}`).

**The seven smaller libraries** on `88e1614` (one thread on CPUs 24–30 in parallel, and
`DIESIS_JOBS=8` on CPUs 16–23 sequentially, node 1), all 14 runs `exit 0` with result
lines identical to `y1`:

| Library | 1 thread: check s (`y1`) | User s | Peak RSS KiB | 8 threads: check s | User s | Peak RSS KiB |
|---|---:|---:|---:|---:|---:|---:|
| `Init` | 62.1 (81.4) | 58.39 | 466,180 | 22.2 | 61.54 | 533,568 |
| `std` | 85.1 (135.9) | 81.70 | 585,392 | 35.2 | 96.10 | 748,588 |
| `cslib` | 332.5 (804.2) | 319.94 | 2,288,140 | 83.4 | 357.85 | 2,342,780 |
| `cedar` | 115.9 (149.5) | 111.46 | 1,018,560 | 36.6 | 131.37 | 1,110,612 |
| `con-leche` | 97.3 (169.5) | 90.10 | 812,680 | 32.5 | 107.15 | 957,760 |
| `navier-stokes-euler` | 179.1 (931.9) | 178.43 | 1,982,580 | 57.5 | 236.09 | 1,360,312 |
| `reachability` | 729.5 (59.4) | 635.97 | 801,540 | 381.5 | 699.80 | 819,520 |

Note the regression on `reachability` (59.4 → 729.5 s on 1 thread, 381.5 s on 8 threads;
four computation-heavy proofs including `Bench.Arena.dag_reachable._proof_1` at 331.1 s
and `path_reachable._proof_1` at 178.2 s, plus ~4–5× slowdowns on the `magma-list-deep`
and `unfold-before-literal` Arena perf tests). Bisecting showed this enters in `7e64cd7`:
`ReduceClos` reduces deep recursive/numeral closures in place without populating
`_whnfCache` for open intermediate applications (`Whnf` nesting 910 → 18, fuel burned
20.3 M → 994.9 M, `Instantiate` 0.00% productive over 13.2 B visits in `TryIotaClos`
materialisation). Fixing memoisation of open recursive closures in `WhnfMachine` is the
highest-priority follow-up.

### Tried and dropped

- **Early `WhnfMachine` prototypes (v1/v2)** without call-by-need `WhnfPlus1` thunk
  updates, bare-term `_whnfCache` routing and `_unfoldedOnce`: `Init` blew up to 3.7 GB
  peak RSS and 16× `InternLevelList` calls because shared let/lambda bindings re-evaluated
  exponentially. Solved in `7e64cd7`.
- **Omitting `_inferCache` for non-theorem applications and omitting `_constTypeCache`
  population on second use (`c2v2`)**: lowered prefix visits to 407.3 M and probes to
  259.4 M, but collapsed `InferOnly` hit rate on `Init` from 74.1% to 46.3% and kept
  constant types on Prefix from 355k to 72k, regressing `Init` CPU (58.75 → 66.72 s in
  Pair B). Replaced by `1493f7c`.
- **Zero-instantiation open-body bidirectional checking for theorems
  (`CheckOpenBodyAgainstClosure` / `TryCheckOpenConstApp`)**: kept open `Lam`/`LetE`
  theorem bodies unmaterialised against `_openLocalBuf` and stored open compound
  arguments lazily under `_bidirOrigins`. Bypassing canonical `FVar` opening broke
  intra-body `Subst` DAG sharing for dependent arguments and bypassed cross-declaration
  run memos (`_inferCache`, `_verifiedTerms`, `_keptTypes`), doubling prefix substitution
  visits (390.4 → 868.3 M), nearly doubling intern probes (265.4 → 483.8 M), and
  regressing prefix CPU (~125 → 154 s). Dropped before `88e1614`.
- **Applied-`BVar` thunk memoisation and iota major-redex `Whnf` caching** (two scratch
  probes against `reachability`): neither resolved `path_reachable._proof_1` on its own;
  the blowup also involves `WhnfFromClos` / `TryIotaClos` prefix materialisation on open
  recursive calls and was left for a dedicated follow-up.

## 13 December 2026 — soundness audit and closure-sharing regression repair

Measured on 13 December 2026 on the same two-socket Xeon Gold 6130 host, strictly pinned
with `taskset -c` and `numactl --membind` (verified via `/proc/<pid>/status`) inside
`systemd-run --user -p MemoryMax=16G` units on CPUs `8–15` (node 0) and `24–31` (node 1).
The baseline was `c320b64` (build `bin-z32`). The final code commit was `cedb69c` on top of
`27c1ba7` / `88e1614`.

### The repair commits

1. **`cfcd1b6` — Clear verified terms and closure heuristics in Withdraw.**
   Empties `_verifiedTerms`, `_constTypeHits`, `_unfoldHits` and `_projSeenOnce` in
   `Withdraw` (`TypeChecker.Inductive.cs`) so a term verified against a provisionally
   admitted inductive constant cannot take the `InferOnly` shortcut if the name is
   re-admitted with an incompatible type. Adds
   `InductiveConformanceTests.A_withdrawn_declaration_clears_verified_terms` (fails before
   the fix, passes after) and documents the `Withdraw`, rollback and fork-transfer lifetime
   of every state field added since `c320b64` in `docs/design.md`. (978/978 unit tests, 0
   warnings, no suppressions.)

2. **`dfb98da` — Cache exact inferred type in CheckLamAgainstClosure.**
   `CheckLamAgainstClosure` previously recorded checked lambdas only in `_verifiedTerms`,
   forcing `InferOnly` re-instantiation on DAG-shared lambdas and doubling substitution
   visits on `good/perf/app-lam` (121.7 M → 243.4 M). When `rawForall` is already bare and
   inert (no loose `BVar`s from `prevArgs` and no level parameters from `lenv`), all binder
   domains match syntactically under `MatchesUnderSubst`, and `CheckBodyAgainstClosure`
   confirms the body's inferred type matches `curForall` syntactically, `rawForall` is
   cached directly in `_inferCache` (and in `_keptTypes` only when `!_a.HasFVar(rawForall)`).
   Adds 2 tests in `LazyInferTests` catching all 3 injected faults.
   - `good/perf/app-lam` vs `c320b64` (1 thread, CPUs 8/9 & 9/8): visits 243.42 M
     (`88e1614`) → 121.71 M (`c320b64` 121.73 M), probes 228.77 M → 114.39 M (parity),
     steps 16,785 (`c320b64` 17,335), user CPU 23.08 vs 22.71 s and 23.67 vs 22.53 s.
   - `Init` 1 thread: steps 33.226 M → 32.71 M, visits 186.2 M → 184.3 M, probes 107.3 M →
     106.0 M, accepted with exact `y1/init.out` counts (980/980 unit tests).

3. **`cedb69c` — Preserve closure sharing and memoise closed recursors and projections.**
   Repairs five sharing and memoisation losses in `TypeChecker.WhnfMachine.cs`:
   - Keep closure environment on `BVar` lookup whenever `ev.Value.Env >= 0` so materialising
     a closure into a recursor prefix never replaces an outer-environment closure with a
     flattened `MaterializedPlus1` copy that discards call-by-need `WhnfPlus1` sharing
     (`good/perf/gf3-matrix-product` allocation 6.0 → 3.7 GB, BigInteger `add` 9,379 →
     4,693, `mul` 24,212 → 14,059).
   - Route closed projected fields, closed iota results, bare `BVar` projections already in
     `_whnfCache`/`_projSeenOnce`, and repeated applied projections (`TryBuildBareApp` with
     arbitrary-depth `TryUnwrapBareArg`, no arity cap) through `Whnf`, restricting applied
     routing to `App | Proj | LetE` (never `Const`, preserving accelerated `Nat` arithmetic).
   - Consult `_whnfCache`/`_whnfCoreCache` on closed recursor sub-applications during spine
     unwinding and route exact-arity closed recursor sub-applications through
     `Whnf`/`WhnfCore` (returning immediately if stuck or if no trailing arguments remain,
     continuing when a cached reduct makes progress with trailing arguments).
   - Skip `recPrefix` materialisation and recursive call construction in `TryIotaClos` when
     `MinorUsesAnyIh` confirms the minor peels `numFields + numRecs` lambdas and never
     references any IH binder (scanning all subterms including binder domains and let types
     with an unbounded `HashSet<(uint, uint)>` visited set), keeping the `InferOnly(field)`
     inductive-head guard intact.
   - Restore `_envFrameTop`, `_envValTop`, `_lEnvTop`, `_lArgTop` in `WhnfFromClos` and
     trim/clear `_bvarScanStack`/`_bvarScanVisited` in `TrimMachineStacks`.
   Adds 4 tests in `WhnfMachineTests` catching all 5 injected faults (stuck-recursor loop,
   `Const` Peano blowup, ignored binder domain in `MentionsBVarRange`, skipped
   `InferOnly(field)` guard, and `ev.Value.Env < 0` sharing loss). Clean Release
   `-warnaserror` build, 984/984 unit tests, no warning suppressions.

### Arena performance tests and `reachability` (`c320b64` → `cedb69c`)

Simultaneous pinned pairs in both core orders on node 0 (CPUs `8–15`, four pairs per batch):

| Test | Exit | CPU s (Order A: base → after) | CPU s (Order B: base → after) | CPU Δ | Check s (A / B: base → after) | Steps M (base → after) | Visits M (base → after) | Probes M (base → after) | Peak MiB (base → after) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `good/tutorial/038_twoBool` | 0→0 | 0.33 → 0.38 | 0.38 → 0.35 | +2.8% | 0.3→0.2 / 0.1→0.3 | 0.000 → 0.000 | 0.000 → 0.000 | 0.000 → 0.000 | 39 → 39 |
| `good/perf/discarded-argument-match` | 0→0 | 0.64 → 0.74 | 0.65 → 0.66 | +8.5% | 0.8→0.7 / 0.5→0.9 | 0.071 → 0.090 | 0.285 → 0.308 | 0.353 → 0.262 | 42 → 42 |
| `good/perf/let-ladder` | 0→0 | 5.48 → 5.70 | 6.35 → 5.86 | −2.3% | 10.8→14.2 / 12.3→14.3 | 0.007 → 0.007 | 20.029 → 20.020 | 16.036 → 16.042 | 389 → 388 |
| `good/perf/magma-list-deep-n21` | 0→0 | 7.15 → 3.77 | 7.12 → 3.26 | −50.7% | 16.4→4.9 / 15.4→5.6 | 2.033 → 1.369 | 32.901 → 0.776 | 28.603 → 1.361 | 204 → 63 |
| `good/perf/grind-ring-5` | 0→0 | 7.60 → 6.46 | 6.74 → 7.46 | −2.9% | 12.0→10.8 / 17.4→22.0 | 1.259 → 3.148 | 15.810 → 3.808 | 14.619 → 3.372 | 164 → 79 |
| `bad/perf/proj-applied-struct-bad` | 1→1 | 18.82 → 13.17 | 18.90 → 12.25 | −32.6% | 44.8→29.2 / 44.4→25.1 | 8.394 → 4.198 | 14.176 → 0.013 | 49.812 → 2.696 | 874 → 1,332 |
| `bad/perf/unfold-before-literal-bad` | 1→1 | 17.72 → 15.29 | 17.51 → 15.23 | −13.4% | 48.8→36.6 / 33.0→37.9 | 8.392 → 4.196 | 14.165 → 0.007 | 47.337 → 2.210 | 872 → 1,346 |
| `good/perf/gf3-matrix-product` | 0→0 | 21.70 → 21.00 | 20.44 → 21.18 | +0.1% | 45.6→36.6 / 43.7→41.4 | 0.209 → 0.150 | 1.029 → 0.298 | 1.374 → 0.615 | 3,585 → 3,611 |
| `good/perf/app-lam` | 0→0 | 30.45 → 31.92 | 30.57 → 30.72 | +2.7% | 82.8→77.7 / 84.8→74.7 | 0.017 → 0.017 | 121.734 → 121.705 | 114.390 → 114.387 | 1,684 → 1,688 |
| `good/perf/ite-taken-branch` | 0→0 | 39.06 → 16.51 | 39.40 → 15.72 | −58.9% | 110.6→37.1 / 87.5→35.9 | 15.244 → 12.917 | 262.994 → 31.528 | 239.258 → 33.419 | 904 → 303 |
| `good/perf/unfold-before-literal` | 0→0 | 51.22 → 29.50 | 47.56 → 22.95 | −46.9% | 115.6→65.4 / 103.6→48.8 | 25.170 → 12.585 | 42.480 → 0.008 | 143.924 → 6.612 | 1,514 → 1,703 |
| `good/perf/unfold-before-literal-fallback` | 0→0 | 50.87 → 29.92 | 50.70 → 23.99 | −46.9% | 117.5→67.2 / 102.3→56.1 | 25.171 → 12.585 | 42.480 → 0.008 | 143.294 → 6.642 | 1,506 → 1,702 |
| `bad/perf/proj-applied-struct-arg-bad` | 1→1 | 46.82 → 25.65 | 47.64 → 25.21 | −46.2% | 102.5→50.7 / 100.9→46.9 | 25.172 → 12.587 | 42.491 → 0.015 | 145.150 → 8.216 | 1,532 → 1,850 |
| `good/perf/magma-list-deep-n36` | 0→0 | 68.49 → 11.69 | 61.29 → 11.53 | −82.1% | 151.0→21.5 / 99.4→18.7 | 29.094 → 17.267 | 431.998 → 2.922 | 362.258 → 8.019 | 1,571 → 144 |
| `lib/reachability` | 0→0 | 43.74 → 28.55 | 41.56 → 26.46 | −35.5% | 104.1→64.8 / 91.7→45.0 | 19.465 → 36.014 | 244.708 → 80.470 | 262.562 → 63.560 | 876 → 282 |

**`Init` steps and what a fuel step (`Burn()`) counts.**
- `Init` 1-thread steps rose from 26.214 M (`c320b64`) to 33.226 M (`88e1614`) for the same
  root causes fixed in `dfb98da` (→ 32.71 M) and `cedb69c` (→ **25.565 M**, below `c320b64`):
  dead-IH `recPrefix` materialisation, uncached closed projected fields/`brecOn` calls, and
  uncached DAG-shared lambda types.
- On `grind-ring-5` (1.259 → 3.148 M), `reachability` (19.465 → 36.014 M) and
  `discarded-argument-match` (0.071 → 0.090 M), fuel burned is higher than `c320b64` even
  though real work dropped sharply (`grind-ring-5` visits −75.9%, probes −76.9%, RSS −52%,
  CPU −2.9%; `reachability` visits −67.1%, probes −75.8%, RSS −68%, CPU −35.5%;
  `discarded-argument-match` probes −25.8%). At `c320b64`, `WhnfCore` burned once per outer
  loop iteration; under the closure machine, `ReduceClos` burns once on entry plus once on
  each reduction rule (`LetE`, `Lam`, `Proj`, `Iota`, `Quot`, `Delta`), and nested
  `Whnf`/`ReduceClos` calls on projected fields and recursors burn again on entry. Fuel
  accounting was kept strict rather than weakened, so computation-heavy open-closure proofs
  consume ~1.3–2.5× more fuel per CPU second while polymorphic Mathlib declarations consume
  ~2.2× less (because `InstantiateLevelsCore` node visits dropped >90%).

### Final paired results (`c320b64` → `cedb69c`)

| Input | Threads | Cores, base / after | Read s | Check s | CPU s | Steps M | Visits M | Probes M | Level M | Peak MiB |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `Init` | 1 | 8 / 9 | 19.7 → 19.4 | 66.5 → 57.9 | 57.59 → 51.48 | 26.214 → 25.565 | 229.006 → 110.366 | 138.716 → 69.938 | 3.382 → 0.735 | 579 → 494 |
| `Init` | 1 | 9 / 8 | 16.4 → 19.6 | 70.3 → 60.3 | 60.57 → 52.37 | 26.214 → 25.565 | 229.006 → 110.366 | 138.716 → 69.938 | 3.382 → 0.735 | 583 → 438 |
| Prefix | 1 | 10 / 11 | 31.9 → 31.0 | 178.7 → 132.9 | 140.84 → 111.27 | 99.351 → 45.667 | 574.273 → 373.690 | 411.811 → 236.159 | 54.427 → 4.966 | 957 → 847 |
| Prefix | 1 | 11 / 10 | 32.7 → 32.7 | 195.3 → 146.9 | 146.62 → 114.31 | 99.351 → 45.667 | 574.273 → 373.690 | 411.811 → 236.159 | 54.427 → 4.966 | 955 → 848 |
| Mathlib | 1 | 8 / 9 | 178.6 → 178.4 | 1,605.1 → 1,133.6 | 1,221.82 → 885.53 | 954.304 → 427.273 | 5,388.265 → 3,439.035 | 3,550.500 → 2,091.959 | 533.045 → 45.946 | 7,582 → 6,003 |
| Mathlib | 1 | 9 / 8 | 129.1 → 129.2 | 1,271.8 → 923.3 | 1,172.75 → 860.15 | 954.304 → 427.273 | 5,388.265 → 3,439.035 | 3,550.500 → 2,091.959 | 533.045 → 45.946 | 7,574 → 6,118 |
| Mathlib | 8 | 8–15 / 24–31 | 119.6 → 119.4 | 395.1 → 728.0 | 1,457.99 → 1,047.49 | 1,426.972 → 469.575 | 6,331.931 → 3,619.438 | 4,486.766 → 2,237.595 | 832.890 → 50.515 | 5,431 → 5,172 |
| Mathlib | 8 | 24–31 / 8–15 | 119.5 → 88.9 | 1,111.0 → 194.5 | 1,577.39 → 954.13 | 1,426.686 → 471.718 | 6,329.327 → 3,628.849 | 4,484.876 → 2,295.828 | 832.840 → 50.717 | 5,301 → 5,576 |

Summed over both core orders:
- **`Init` (1 thread)**: CPU 118.16 → 103.85 s (**−12.1%**), check 136.8 → 118.2 s
  (**−13.6%**), steps 26.214 → 25.565 M (**−2.5%**), visits −51.8%, probes −49.6%,
  level steps −78.3%, allocation 1.5 → 0.9 GB (−40.0%), peak RSS 581 → 466 MiB (−19.8%).
- **Prefix (1 thread)**: CPU 287.46 → 225.58 s (**−21.5%**), check 374.0 → 279.8 s
  (**−25.2%**), steps 99.351 → 45.667 M (**−54.0%**), visits −34.9%, probes −42.7%,
  level steps −90.9%, allocation 3.1 → 2.1 GB (−32.3%), peak RSS 956 → 848 MiB (−11.3%).
- **Mathlib (1 thread)**: CPU 2,394.57 → 1,745.68 s (**−27.1%**, improving further on
  `88e1614`'s −25.6%), check 2,876.9 → 2,056.9 s (**−28.5%**), steps 954.304 → 427.273 M
  (**−55.2%**), visits 5,388.265 → 3,439.035 M (**−36.2%**), probes 3,550.500 →
  2,091.959 M (**−41.1%**), level steps 533.045 → 45.946 M (**−91.4%**), allocation
  31.1 → 19.2 GB (**−38.3%**), peak RSS 7,578 → 6,061 MiB (**−20.0%**).
- **Mathlib (8 threads, `DIESIS_JOBS=8`, cross-NUMA swapped)**: CPU 3,035.38 → 2,001.62 s
  (**−34.1%**; 194.5 s checking / 283.4 s total wall on the less-contended node 0), check
  1,506.1 → 922.5 s (**−38.7%**), steps 1,426.8 → 470.6 M (**−67.0%**), visits 6,330.6 →
  3,624.1 M (**−42.8%**), probes 4,485.8 → 2,266.7 M (**−49.5%**), level steps 832.9 →
  50.6 M (**−93.9%**), allocation 21.1 → 12.7 GB (**−39.8%**), Gen2 collections 32/29 →
  29/28, 705,661–705,714 of 714,716 declarations inside worker runs across 5,531–5,584
  runs.

All eight full Mathlib runs accepted with result lines identical to `y1/mathlib.out`. All
269 Arena tests matched `y1` test for test on one thread and with `DIESIS_JOBS=4`
(`269 tests, 0 differences. Status counts {0: 152, 1: 115, 124: 2}`).

**The seven smaller libraries** on `cedb69c` (one thread on CPUs `8–14` in parallel, and
`DIESIS_JOBS=8` on CPUs `24–31` sequentially), all 14 runs `exit 0` with result lines
identical to `y1`:

| Library | 1 thread: check s (`y1`) | CPU s | Steps M | Peak RSS MiB | 8 threads: check s | CPU s | Peak RSS MiB |
|---|---:|---:|---:|---:|---:|---:|---:|
| `init` | 50.5 (81.4) | 52.46 | 25.565 | 438 | 35.8 | 58.38 | 533 |
| `std` | 73.7 (135.9) | 74.14 | 37.318 | 563 | 43.5 | 82.39 | 661 |
| `cslib` | 399.3 (804.2) | 320.33 | 146.813 | 2,471 | 172.1 | 368.17 | 1,952 |
| `cedar` | 113.5 (149.5) | 98.45 | 50.084 | 839 | 60.8 | 119.59 | 1,070 |
| `con-leche` | 97.3 (169.5) | 82.62 | 37.431 | 954 | 47.6 | 95.14 | 946 |
| `navier-stokes-euler` | 206.1 (931.9) | 185.15 | 68.344 | 1,932 | 145.4 | 246.19 | 1,348 |
| `reachability` | 36.8 (59.4) | 28.66 | 36.014 | 283 | 39.6 | 35.21 | 331 |

### Tried and dropped (repair pass)

- **Unconditional applied `BVar`/projected-field `Whnf` routing including `ExprKind.Const`**
  (`f2`/`f3`): unfolding a `Const` head (such as `Nat.add` projected from an instance)
  before checking its arguments prevented `TryNatOpClos` from seeing the arguments and
  expanded numeral arithmetic to Peano recursion. Restricted to `App | Proj | LetE` and
  locked with `Projected_nat_op_does_not_unfold_before_accelerated_arithmetic`.
- **Outer-only `env < 0` recursor caching (`f6`)**: checking `_whnfCache` only when the
  enclosing `env < 0` missed closed recursor sub-applications appearing inside open outer
  applications (e.g. odd recursion levels in `unfold-before-literal`). Replaced by checking
  `_a.LooseBVars(cur) == 0` on the sub-application itself.
- **Fixed 1-hop `BVar` unwrap (`f14`) and 1-argument-only `fieldClos` app caching (`f15`)**:
  replaced by unbounded `TryUnwrapBareArg` and arbitrary-arity `TryBuildBareApp` (`cedb69c`)
  so no arbitrary depth or arity limit exists in the kernel.

## 13 December 2026 — the merged head, measured again by itself

The two sections above are the measurements of the pass that built the closure machine. This
one is a second measurement on the merged tree, `3bb100b` (the build `bin-z34`), beside
`844594a` (`bin-z33`, the head before the merge: the code of `c320b64` and the correction to
withdrawal) and the base `334b12d`. Pinned with `taskset` before the runtime starts, each
process's CPU list read from `/proc`, 16 GiB each, memory bound to the node of the CPUs. All of
Mathlib. Started together at 04:03: the three builds on one CPU each (2, 0, 1) and the pair on
eight threads on 8–15 and 24–31, which are on different NUMA nodes; then the pair with the CPUs
exchanged; then the base on 8–15 with its one checking thread, the pair on one CPU exchanged,
and the merged head on sixteen threads on 16–31. The one-minute load was 61 to 165. All eleven
runs are accepted and every result line of each is the reference run's.

| Build, checking threads | CPUs | Wall s | Read s | Check s | CPU s | Peak RSS KiB |
|---|---|---:|---:|---:|---:|---:|
| Base `334b12d`, 1 | 2 | 4,025.0 | 159.2 | 3,863.8 | 3,432.5 | 11,555,944 |
| `844594a`, 1 | 0 | 1,413.8 | 126.2 | 1,286.2 | 1,213.7 | 7,752,720 |
| Merged, 1 | 1 | 1,010.6 | 117.6 | 892.0 | 893.0 | 6,242,760 |
| `844594a`, 1, CPUs exchanged | 1 | 1,546.3 | 138.0 | 1,404.7 | 1,261.0 | 7,737,460 |
| Merged, 1, CPUs exchanged | 0 | 1,202.3 | 139.1 | 1,061.7 | 922.5 | 6,220,264 |
| Base `334b12d`, 1 | 8–15 | 3,900.0 | 230.5 | 3,668.1 | 3,283.2 | 6,661,888 |
| `844594a`, 8 | 8–15 | 449.1 | 84.6 | 363.5 | 1,550.6 | 5,996,612 |
| Merged, 8 | 24–31 | 450.5 | 86.2 | 363.0 | 985.8 | 5,430,724 |
| `844594a`, 8, CPUs exchanged | 24–31 | 1,061.7 | 123.0 | 937.3 | 1,685.3 | 5,465,228 |
| Merged, 8, CPUs exchanged | 8–15 | 384.2 | 92.8 | 289.9 | 1,007.1 | 5,517,416 |
| Merged, 16 | 16–31 | 377.6 | 147.6 | 229.0 | 1,031.3 | 5,172,564 |

**One CPU.** From `844594a` to the merged head CPU time fell 26.4% and 26.8%, wall time 28.5%
and 22.2%, peak memory 19.5%. That is what the pass's own pairs found (27.5% and 26.7% of the
CPU time). Against the base beside it the merged head is 4.0 and 3.3 times as fast in wall
time and 3.8 and 3.7 times in CPU time.

**Eight CPUs, the Arena's shape.** CPU time fell 36.4% and 40.2%. Wall time did not move in
the first pair (449.1 and 450.5 s) and fell from 1,061.7 to 384.2 s in the second, where the
build on 24–31 was the one that waited for its CPUs: the two runs of `844594a` did the same
work in 1,551 and 1,685 s of CPU time and took 449 and 1,062 s. So of wall time on eight
threads this says only that the merged head took 384 and 451 s where the base beside it took
3,900 s: 10.2 and 8.7 times as fast end to end, and `844594a` 8.7 times in its better run.
While checking, the merged head used 3.2 and 2.5 CPUs of its eight on average; reading, on one
thread, was 93 and 86 s of the 384 and 451.

**Sixteen CPUs.** 377.6 s, of which reading took 147.6 s on CPUs that were busy; checking took
229.0 s with 3.9 CPUs in use on average.

**Memory.** 5.2 and 5.3 GiB with eight threads, 4.9 GiB with sixteen, 5.9 GiB on one CPU
(where the runtime uses the workstation collector) against 7.4 GiB before the merge.

**The seven smaller libraries**, pinned: `844594a` and the merged head on one CPU each (0 and
1), one library after another, and with `DIESIS_JOBS=8` on 16–23 and 24–31. All twenty-eight
runs are accepted with the reference run's result lines. For part of the eight-thread sequence
of `844594a` its CPUs were also used by test builds, so its wall times there are too high and
CPU time is the figure to read.

| Library | 1 CPU: CPU s, before → merged | Check s | Peak RSS KiB | 8 threads: CPU s, before → merged | Wall s |
|---|---:|---:|---:|---:|---:|
| `Init` | 61.7 → 53.6 | 66.7 → 51.1 | 598,076 → 451,356 | 86.4 → 51.8 | 42.1 → 30.4 |
| std | 96.2 → 71.8 | 97.8 → 65.1 | 737,236 → 572,912 | 126.2 → 80.9 | 67.1 → 38.3 |
| cslib | 425.8 → 301.5 | 440.4 → 297.6 | 3,696,900 → 2,582,948 | 550.4 → 343.2 | 305.8 → 180.9 |
| cedar | 121.3 → 100.2 | 110.0 → 82.6 | 911,148 → 861,668 | 163.0 → 110.1 | 72.8 → 57.7 |
| con-leche | 91.8 → 81.4 | 78.4 → 70.9 | 971,128 → 818,372 | 148.9 → 92.8 | 71.4 → 54.5 |
| navier-stokes-euler | 207.1 → 178.6 | 185.1 → 154.5 | 2,109,636 → 1,977,740 | 368.1 → 228.4 | 200.4 → 145.9 |
| reachability | 44.0 → 24.8 | 46.0 → 24.8 | 895,324 → 289,304 | 54.5 → 34.8 | 42.2 → 27.0 |

Over the seven, CPU time fell 22.5% on one CPU (1,047.9 → 811.9 s) and 37.1% with eight
threads (1,497.5 → 942.0 s). No library is slower.

**The Arena's tests** on the merged build, confined to four CPUs, three at a time and then one
at a time with `DIESIS_JOBS=4`, 900 seconds each: the 238 tests and the 31 corner cases have
the base's status test for test.

**Faults put into the new code.** Ten single faults, one at a time in a scratch copy of
`cedb69c` with the comparison against the reference checker added: lifting left out where the
machine and where the lazy check put an argument under binders, the recursive calls of a
recursor never built, a universe environment not composed with the one around it, an
argument's and a let value's environment dropped, the arguments of a constant application not
checked, constants of different names taken for the same in the syntactic comparison, the
wrong field projected, and a lambda's domain not compared with the expected one. The suite
caught eight. The other two, the second and the eighth of that list, each have a test now
(`LazyInferTests`) that fails under the fault. The comparison against the reference checker
itself passes on the merged tree at twenty times its default count and on a second seed.

**Where that leaves the aim.** In the Arena's shape the merged head is 8.7 to 10.2 times as
fast as the base end to end, so an order of magnitude is reached in the better of two runs and
not in the other; on one CPU it is 3.3 to 4.0 times. What is left on eight threads is the
reading, on one thread, and the CPUs that stand idle while checking.

## 13 December 2026 — sample term density twice before reserving the main table

A fresh trace of `3bb100b` on the first 100,000 Mathlib declarations put 18.36% of samples
in reading. Of those, 6.12% were in rehashing alone, 20.96% in splitting lines including
refills and 40.26% in applying plain records including interning. The first 2,867 terms
used 75.7 bytes per term. The entire file used 59.1 and the prefix 57.1. Extrapolating
from the first sample put **both** estimates just below a table growth boundary.
Mathlib consequently rebuilt the main index with almost 94 million entries in it.

The reader now goes halfway in table doublings on the first estimate. On Mathlib that
means reserving for 489,390 terms, then projecting 109,300,609 at 734,003 terms. The
file had 107,036,513. The table still grows twice but the second rebuild is small.
This is only a reservation. Every record still goes through the same reader and interner.

The following are paired **loading** runs against `3bb100b`, started together on CPUs
3 and 35, then exchanged. Those logical CPUs share a core. Each process had a 16 GiB
limit and node 0 memory. `DIESIS_LIMIT=1` stopped checking after loading (exit 2).
CPU includes user and system time. The sweep used a diagnostic build with the first
reservation at different fractions of the logarithmic distance to the full estimate.
The midpoint balances the two growth factors and needs only a square root. It had the
lowest combined prefix CPU of the three fractions.

| Input and policy | Wall s | CPU s | Wall s exchanged | CPU s exchanged | Probes M |
|---|---:|---:|---:|---:|---:|
| Prefix, re-estimate after each doubling of observed terms | 23.05 → 20.97 | 21.67 → 19.66 | 25.09 → 22.31 | 22.45 → 19.42 | 31.930 → 21.397 |
| Prefix, quarter | 23.34 → 21.69 | 20.72 → 19.00 | 22.88 → 22.16 | 20.57 → 20.08 | 31.930 → 21.425 |
| Prefix, half | 24.07 → 22.77 | 21.70 → 19.13 | 23.60 → 22.66 | 21.22 → 19.07 | 31.930 → 21.612 |
| Prefix, three quarters | 25.24 → 21.66 | 22.39 → 18.77 | 25.82 → 21.88 | 22.37 → 19.83 | 31.930 → 23.070 |
| Mathlib, half | 120.74 → 100.13 | 102.74 → 82.03 | 118.55 → 98.51 | 104.42 → 81.16 | 226.799 → 143.389 |

Mathlib peak RSS fell from 5,095 and 5,098 MiB to 4,536 MiB both times.
Re-estimating at every doubling corrected the density early too but first reserved the
entire underestimated table. A sparse tail can also make that first allocation too large.

Other discarded reader experiments, same prefix loading protocol and unchanged probes:

| Change | Wall s | CPU s | Wall s exchanged | CPU s exchanged |
|---|---:|---:|---:|---:|
| Compress runs of consecutive expression ids in blocks of 1,024 | 26.78 → 26.72 | 19.69 → 19.81 | 29.52 → 27.63 | 23.17 → 20.69 |
| Decode batches of 8,192 on a task while applying the preceding batch | 31.11 → 30.91 | 22.11 → 24.66 | 27.49 → 33.25 | 21.02 → 26.28 |
| Direct application dispatch and scalar decimal reader | 24.82 → 23.67 | 20.50 → 19.05 | 26.71 → 26.88 | 21.95 → 20.73 |
| Parse eight digits in a word | 31.37 → 31.33 | 23.79 → 23.19 | 30.49 → 30.07 | 23.55 → 21.96 |

The compressed index saved 49 MiB but needed a separate representation for gaps.
The custom decimal readers added parsing code for little wall gain. The batch test
measured the extra CPU on one logical processor per process.

Both new sizing tests passed in the 994-test suite. In scratch copies the alias test
failed with the original full first reservation, and omitting offset 1 when rehashing
made the changing-density test return id 137,664 for the first application instead of 1.

With two physical cores per process the batching experiment also lost both orders.
Wall seconds were 15.59 → 18.01 and 14.70 → 14.87, CPU 14.66 → 16.19 and
14.83 → 14.95 on CPUs 27–28 and 29–30. There was no reason to add a second
thread or extend the reader's handling of exceptions and buffer ownership.

For the reader change alone on physical cores, Init (24 and 25) took 58.31 → 60.81
and 59.94 → 57.44 s wall, CPU 52.26 → 51.90 and 51.72 → 52.59. Its 25.565 M
steps and 110.366 M substitution visits held steady, probes fell 69.938 → 64.904 M.
The prefix on the same cores took 126.28 → 120.06 and 133.20 → 129.60 s wall,
CPU 118.46 → 113.89 and 115.09 → 113.56. Steps stayed at 45.667 M, visits
at 373.690 M and probes fell 236.159 → 225.841 M.

### Where the eight workers waited

An instrumented copy of `3bb100b` read Linux `/proc/thread-self/schedstat` before
fork creation and after finishing each fork. It measured the wall interval around
dispatch and join, each worker's own interval, CPU time and time **runnable** but
waiting for a CPU. This was one diagnostic run on full Mathlib on CPUs 8–15,
node 0, 16 GiB. It accepted. Times include the probes' own overhead.

| Phase | Declarations | Wall s | Eight times wall s | CPU s | Runnable wait s | Outside worker intervals s | Residual s | GC pause wall s |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 470 parallel rounds before admissions | 97,466 | 72.105 | 576.84 | 98.97 | 372.70 | 80.38 | 24.79 | 3.001 |
| Last round | 613,775 | 197.691 | 1,581.53 | 768.26 | 761.12 | 0.17 | 51.98 | 5.854 |

The four middle costs after eight times wall are worker-seconds. The residual is
time inside worker intervals unaccounted for by CPU or runnable wait. GC pause time
is the process-wide change in `GC.GetTotalPauseDuration` and overlaps those columns.
Registration, admissions and early checks together took 85.7 s, including the
72.1 s above. In the last round, just 0.10 worker-seconds went to starting and
0.07 to finishing. The missing CPU time on this host is chiefly run queue delay.
Changing the chunk allocator or adding workers to the same CPUs would not free
those CPUs.

### Checking experiments

The prefix trace put 46.92% of checking samples in substitution including callees,
27.96% in the loop itself and 9.91% in intern probing. Materialising closures
and application spines accounted for 10.36 and 6.69 points of traversal time
on that same denominator. A diagnostic table tracking the last result by source
node within an epoch found the same result in 46.73 M of 121.20 M compound
rewrites but only 2.70 M of 10.02 M roots. That observation alone cannot justify
a cache hit because substitutions differ.

All the following are discarded prototypes against `3bb100b`, full prefix check,
CPUs 3 and 35 as above. All accepted. Unless stated, steps, substitution visits
and probes held at 45.667, 373.690 and 236.159 million respectively.

| Change | Wall s | CPU s | Wall s exchanged | CPU s exchanged |
|---|---:|---:|---:|---:|
| Reuse application substitutions after comparing arguments, levels, depth and epoch | 131.45 → 145.76 | 112.91 → 122.65 | 140.00 → 152.77 | 114.70 → 125.41 |
| Remember checked application prefixes | 140.82 → 143.78 | 115.83 → 115.77 | 158.59 → 150.88 | 118.79 → 119.40 |
| Hint at a previous application id and compare the key again | 150.12 → 152.45 | 113.40 → 115.46 | 150.16 → 160.25 | 115.14 → 121.26 |
| Separate probe loop for applications | 141.11 → 136.59 | 115.49 → 113.21 | 137.82 → 143.14 | 117.19 → 113.88 |
| Group memo fields and specialise application frames | 137.05 → 138.11 | 113.81 → 109.12 | 132.66 → 129.38 | 111.03 → 107.61 |
| Specialise frames alone | 119.60 → 117.40 | 111.34 → 108.96 | 115.79 → 115.37 | 108.61 → 106.71 |
| Inline probing and node construction | 132.37 → 128.00 | 111.38 → 108.25 | 127.30 → 119.45 | 112.80 → 108.23 |
| Inline both, group memo fields and specialise frames | 123.21 → 115.99 | 110.98 → 103.89 | 114.75 → 110.30 | 107.55 → 102.97 |

Substitution reuse cut visits to 351.225 M and probes to 225.418 M. Prefix caching
cut steps to 45.477 M, visits to 371.174 M and probes to 234.999 M. The application
hint cut probes to 127.544 M. None saved CPU across both pairs. A separate probe
loop duplicated part of the interner. Specialised frames repurposed the sign of
the depth to store a tag for too little gain.

On physical cores 24 and 25, grouping memo fields and specialising frames took
55.68 → 49.84 and 50.48 → 51.90 CPU seconds on Init, 26.67 → 25.90 and
26.35 → 27.20 on reachability. With the reader change on both sides, inlining
both probing and construction on physical cores saved prefix CPU (116.82 → 113.64
and 117.24 → 112.04) but lost on Init (51.47 → 55.48 and 52.75 → 54.62)
and reachability (26.80 → 27.71 and 26.65 → 27.22).

On 27 and 28, grouping memo fields alone lost Init CPU 51.42 → 52.27 and
51.30 → 52.26 and prefix CPU 117.78 → 118.08 and 115.81 → 119.45.
An intermediate version with an extra wrapper and inlining just the probes on
29 and 30 took 52.36 → 53.34 and 51.41 → 51.03 CPU seconds on Init,
117.32 → 111.66 and 114.67 → 112.51 on the prefix and 27.32 → 28.87
and 27.67 → 27.64 on reachability. All three work counters were unchanged.

The last version called the existing interner directly without the extra wrapper and
asked the JIT to inline only hashing, probing, the scratch boundary check and the
interner itself. With the reader change on both sides, prefix CPU seconds fell
118.25 → 115.38 and 117.51 → 111.72 (26 and 27), reachability fell
28.08 → 27.07 and 29.47 → 27.99 (28 and 29), but Init rose 50.61 → 54.50
and 52.46 → 55.99 (24 and 25). Work was unchanged. The 44 Arena performance
cases with both changes against the original on CPUs 8–15, one CPU each, took
298.39 → 298.36 and 301.21 → 298.76 CPU seconds in total. The consistent
Init regression ruled this version out too.

The reader alone passed all 994 tests including both new sizing tests, all seven
differential tests at scale 20 and the suppression check. Both Arena runs (one
and four checking threads) matched all 269 statuses, including the two timeouts.
Init, std, cslib, cedar, con-leche, navier-stokes-euler and reachability matched
the reference result lines on one and eight threads.

A further test exercises two reservations followed by freezing, reading an application
through the shared table and recycling the private slots for the next fork. It passed
with the retained code. Dropping offset 2 during rehashing in a scratch build made the
fork return private id 256 in place of shared id 2.

## 13 December 2026 — the cross-check, with the reference's terms given back

`DIESIS_CROSSCHECK` re-checks every admitted constant with the reference checker after the
check. It had never finished a library: on `Init` the reference phase stopped out of memory at
37.7 GB under a 48 GB limit, on `reachability` at about 18 GB under 24 GB. A counter added to a
copy of the driver showed why. After 1,000 constants the arena held 7.67 M terms against 6.14 M
loaded, and the reference's list of free variables 106,112 entries, never emptied. Then
`Nat.gcd_rec` added 13.6 M terms and `Lean.Omega.IntList.dot_mod_gcd_left` alone 132.7 M in
470 s, and none was ever given back. `RefChecker.Recheck` now marks the arena on entry and rolls
back to the mark on exit, and forgets the free variables it opened (design, section 6).

The runs below are of `024ca3c`'s production kernel with the reference changes applied, one
checking thread (`DIESIS_JOBS=1`), one CPU of 17–20 each, memory on node 1, a 48 GB limit.
The production part of each printed the same counts as the reference runs of the same inputs,
and `Init` without `DIESIS_CROSSCHECK` the same lines and verdict, in 63 s and 472,624 kB peak.

A copy that forced a full collection every minute measured what is live. After
`_private.Init.Prelude.0.isValidChar_UInt32` (222 M terms, 7.7 GB of tables while it ran) the
first full collection left 771 MB, so between constants the reference phase is back near the
production run's memory. The resident size of a run is the high-water mark of its largest
constant: the server collector keeps what it has once committed.

Every library begins with constants of `Init`, though not in the same order:

| Input | Constants | Agreed | Differed | Stopped | Unfinished when the run was stopped from outside | CPU s | Peak RSS GiB |
|---|---:|---:|---:|---:|---|---:|---:|
| `Init` | 59,979 | at least 1,550 | 0 | 1 | a constant after index 1,551, for 70 minutes | 11,207 | 35.8 |
| `std` | 103,885 | at least 848 | 0 | 0 | a constant after index 848 | 1,655 | 20.1 |
| `con-leche` | 38,246 | at least 979 | 0 | 0 | a constant after index 979 | 1,077 | 14.2 |
| `reachability` | 4,846 | at least 1,620 | 0 | 0 | a constant after index 1,620 | 1,872 | 18.2 |

A count of at least so many is the index of the last constant named as slow, the
`isValidChar_UInt32` re-check, with no disagreement or stop printed after it; on `Init` the
instrumented copy named the next two constants, and the run printed the stop of the second. A
second `reachability` run, stopped in the same place, had 1,660 s and 15.1 GiB. CPU includes the
production check (53 s on `Init`). The re-checks of ten seconds or more before the stop were
`isValidChar_UInt32` in all four (360–429 s, 103 M steps); on `Init` and `reachability`
`Nat.gcd_rec` (50 and 91 s, 132 and 278 M steps), `Int.add_mul_ediv_right` (11 s) and
`dot_mod_gcd_left` (426 and 442 s, 1.16 and 1.24 G steps), and on `reachability` two more of
`Lean.Omega` (11 and 32 s); on `std` and `con-leche` `Nat.bitwise._unary.eq_def` (16 and 13 s).
`std`, `con-leche` and `reachability` were stopped from outside to keep node 1's memory for
`Init`, each in a constant it had not finished.

The one stopped is `Char.ofNatAux`, index 1,551 of `Init`. It ran for 7,968 s and 8.13 G steps
until the arena's two intern tables together reached the largest array the runtime allows, and
was counted as stopped, as such a constant always was: the arena's capacity exception is a budget
exception, and the rollback after it gave the terms back. Its live terms grew with its steps
throughout. The copy that forced collections, limited to 24 GB, ran out of memory in it after
1,220 s, 2.82 G steps and 377 M terms (13.9 GB live). The reference has no arithmetic, a numeral
meets an application one constructor at a time, and equating `2^k` with a product of two
`2^(k/2)` took it 6,585, 25,961 and 103,113 steps and made 1,784, 6,632 and 25,544 terms for
k = 8, 10 and 12, about 25 steps and 6 terms per unit of the number. That this is where
`Char.ofNatAux`, typed through `isValidChar_UInt32` and so a bound by `UInt32.size`, spends its
steps is likely and not traced.

So the cross-check now runs: nothing accumulates from one constant to the next, and what it
re-checked agreed. What stops it from covering a library is time, and the memory of single
constants. Of `Init`'s first 1,551 constants the first 1,000 took 1.3 s; of the reference
phase's 13,180 s of wall time, about 13,000 went to `Nat.gcd_rec`, `dot_mod_gcd_left`,
`isValidChar_UInt32`, `Char.ofNatAux` and the unfinished constant after it. `cslib`, `cedar`,
`navier-stokes-euler` and the Mathlib prefix were not run: they begin with the same constants,
and two such runs at a time were what node 1's memory allowed.

With lets at the head of an application now made by the generator everywhere, the randomized
comparison passed at its default size, at `DIESIS_DIFFERENTIAL_SCALE=20`, and on seeds 12345,
0xBEEF0001 and 987654321 (at scale 5), with no disagreement.

## 13 December 2026 — garbage at run boundaries, and the collector's adaptation

### The reader change measured again, and what it did to one-thread memory

The reader change above (`507f024`) was measured once more against `3bb100b` on all of
Mathlib, each process pinned with `taskset` before the runtime started, memory bound to the
node, 16 GiB limit, the two builds started together. All six runs accepted with the reference
counts.

| Run | CPUs | Wall s | Process CPU s | Reading s | Peak MiB | Collections gen0/1/2 |
|---|---|---:|---:|---:|---:|---|
| 8 threads | 0–7 → 8–15 | 395.5 → 378.8 | 996.4 → 977.2 | 110.9 → 94.9 | 5,356 → 5,015 | 146/34/28 → 151/34/28 |
| 8 threads, exchanged | 8–15 → 0–7 | 312.6 → 299.7 | 980.6 → 971.0 | 92.4 → 79.0 | 5,625 → 4,868 | 128/32/28 → 162/34/29 |
| 1 thread | 25 → 24 | 1,227.7 → 1,153.7 | 960.2 → 922.1 | 186.9 → 130.0 | 6,088 → 6,819 | 421/129/19 → 421/122/15 |

On eight threads it is the 4% its own measurement gave. On one thread peak memory **rose by
0.7 GiB**, and a second pair sampled every five seconds agreed (6.23 → 7.10 GB). What the
checker retains was identical (`ArenaMem` 3,236.8 MB in both). The difference was garbage. On
one processor the runtime uses the workstation collector, and every one of its full
collections in the checking phase was caused by a large allocation. The old reader left its
abandoned 512 MiB table behind as free space in the heap, which absorbed later allocations and
brought a few more full collections; without it the same garbage sat longer. A forced full
collection after reading made the peak worse (7.95 GB) and was dropped: the garbage is not the
reader's.

An allocation probe (an `EventListener` on the runtime's allocation ticks and collection
events, in a scratch build, never committed) put numbers to it. One thread, all of Mathlib,
18.7 GB allocated in total:

| Allocated on the large-object heap | MB |
|---|---:|
| entries of the reduction and inference memos (`Entry<uint, ExprId>[]`) | 2,216 |
| `uint[]` (stamp tables, bound arrays) | 1,181 |
| entries of the definitional equality memo | 1,162 |
| the reader's index of terms (`ExprId[]`) | 1,039 |
| `ulong[]` (stamp tables) | 689 |
| dictionary buckets (`int[]`) | 593 |
| all large allocations | 8,782 |

and 4,825 MB of pinned node blocks, 965 of them, where 430 hold the library. Three causes:

- **Memo dictionaries.** `DiscardAllTermCaches` replaced a dictionary holding more than 8,192
  entries with a new one. A run of declarations ends with a discard and the next begins with
  one; there are 5,695 runs, and each grew its tables again through every doubling.
- **Stamp tables.** A `TraversalMemo` over 32,768 slots was replaced likewise. The check for
  undeclared universe parameters kept one for each of its eight remembered parameter lists,
  taken in rotation, so a table grown by a list that visited most of a run's subterms was
  next given to one that visited a handful, and the other way round.
- **Node blocks.** A rollback kept one of the 5 MB blocks it released and dropped the others.
  On one thread a rollback releases up to four.

### The three changes

`aa981af` keeps a dictionary and clears it in place while a cost account covers the clearing
(sixteen bucket slots for each entry emptied out of any memo; tables of up to 16,384 slots,
131,072 in a worker that checks in runs, are always cleared; an empty one is not touched).
`d604396` keeps the blocks a rollback releases, up to an allowance that follows the largest
recent release and decays by a quarter with each rollback. `27b776a` keeps a stamp table that
its last period filled to a thirty-second and gives up a larger one once the entries recorded
in it reach its slot count, and gives the universe-parameter check one table for all its
lists, keyed by the subterm and a number issued to a list when it takes a slot.
`docs/design.md` sections 2 and 3 say why no entry can outlive its emptying and why a number
cannot be read by another list.

The same probe after the three (`27b776a`):

| | Before | After |
|---|---:|---:|
| Allocated in total, GB | 18.7 | 9.9 |
| Large allocations, MB | 8,782 | 3,193 |
| of which memo entries (`uint` key) | 2,216 | 223 |
| of which memo entries (pair key) | 1,162 | 112 |
| of which `uint[]` | 1,181 | 220 |
| of which `ulong[]` | 689 | 126 |
| of which `int[]` | 593 | 155 |
| Pinned node blocks allocated | 965 | 492 |
| Pinned node memory allocated, MB | 4,825 | 2,460 |

What is left of the large allocations is the reader's own tables.

All of Mathlib on one processor, `851b93a` → `27b776a`, started together, then exchanged; all
four runs accepted with the reference counts, 5,695 runs of declarations in each:

| CPUs | Wall s | Process CPU s | Peak MiB | Allocated GB | Collections gen0/1/2 |
|---|---:|---:|---:|---:|---|
| 24 → 25 | 1,313.4 → 1,286.9 | 972.1 → 957.3 | 6,803 → 5,283 | 18.7 → 9.9 | 423/124/15 → 323/79/11 |
| 25 → 24 | 1,197.0 → 1,152.4 | 949.4 → 918.3 | 6,884 → 5,286 | 18.7 → 9.9 | 421/117/15 → 323/80/11 |

Peak memory on one thread falls by 1.5 GiB, below what it was before the reader change, and
is the same in both runs. Time falls 2.0% and 3.7% on the wall and 1.5% and 3.3% in CPU.

The seven smaller libraries on one processor (26 → 27, not exchanged), result lines equal to
the reference in every run:

| Library | Process CPU s | Peak MiB |
|---|---:|---:|
| init | 56.8 → 55.2 | 424 → 422 |
| std | 76.7 → 76.1 | 588 → 610 |
| cslib | 333.4 → 327.6 | 2,274 → 2,070 |
| cedar | 104.3 → 106.7 | 839 → 845 |
| con-leche | 89.1 → 88.3 | 1,005 → 799 |
| navier-stokes-euler | 192.9 → 198.0 | 1,894 → 1,559 |
| reachability | 30.9 → 29.8 | 217 → 234 |

Rules tried first and dropped:

- *Keep a dictionary whose capacity is at most sixteen times the entries it holds.* Changed
  nothing: the second of the two discards at a run boundary finds the table empty and replaced
  it. With empty tables left alone it still changed little, because the single declarations
  checked between runs use the memos a little, and a rule that looks only at the entries just
  held gives the table up each time. Hence the account over all memos.
- *One stamp table for each slot of the universe-parameter check, with the new trimming.* The
  regrowth stayed; a stack trace of the growth showed it was these tables and not the
  universe-substitution memo.
- *Keep a stamp table by a need that halves at each emptying.* Worse than the start: four
  small periods in a row gave the large table up just before it was needed again. On the first
  100,000 declarations of Mathlib large `ulong[]` allocation went from 70 to 415 MB. Counting
  the entries an oversized table has served replaced it (22 MB).

### Eight threads: nothing gained, and a loss that was the collector's

On eight threads there was little of this garbage to begin with (12.2 → 11.4 GB allocated; a
rollback there releases one block) and peak memory did not move. Wall time did, the wrong way,
at unchanged CPU, in all four pairs:

| CPUs | Wall s | Checking s | Process CPU s | Peak MiB | Collections gen0/1/2 |
|---|---:|---:|---:|---:|---|
| 0–7 → 8–15 | 522.1 → 576.9 | 382.5 → 436.1 | 1,051.5 → 1,065.5 | 4,764 → 4,687 | 188/39/27 → 282/33/27 |
| 8–15 → 0–7 | 568.3 → 603.4 | 400.8 → 436.8 | 1,098.2 → 1,095.5 | 4,831 → 4,868 | 81/23/20 → 294/34/27 |
| even → odd of 0–15 | 450.9 → 479.2 | 341.5 → 370.2 | 1,023.8 → 1,045.5 | 4,941 → 4,700 | 159/37/28 → 338/40/26 |
| odd → even of 0–15 | 335.9 → 367.7 | 239.5 → 271.1 | 990.3 → 984.7 | 4,999 → 4,874 | 148/34/28 → 294/33/27 |

What changed with the build was the number of collections. Since .NET 9 the server collector
adapts to "application size" unless told not to, taking that size from what survives in the
small-object heap. Nearly all this checker keeps is in pinned blocks and large arrays; the
memo tables that used to be regrown from small sizes every run were most of what survived
there, and with them gone the adaptation gave a smaller young generation and collected twice
as often.

Two measurements said the pauses themselves were not the loss. A probe build of each side
recorded the runtime's suspension events: 195 pauses totalling 14.1 s in a check of 394.7 s,
and 330 totalling 19.3 s in a check of 487.9 s, at 1,057.8 and 1,058.2 s of CPU. And per-thread
scheduler statistics (`/proc/<pid>/task/*/schedstat`, sampled from outside) over the same 74 s
of the last round showed the eight workers of both builds runnable throughout, on a processor
43% of the time in the old build and 35% in the new, waiting for one 55% and 62%, asleep 2%
and 3%. The host was oversubscribed: each of these processes got two to four of its eight
processors. So the build with more collections was given less processor time by the kernel
while it wanted all of it. Why is not established. Thread migrations, sampled later, do not
follow the collection count (1,522 and 4,216 near the end of two runs with the adaptation,
1,624 and 2,880 without), so "the workers lose their processors at every stop" is not shown. (The message of
`834ddea` gives that as the reason. It was written before the migrations were counted, and
this paragraph corrects it.) What is shown is the dependence on the number of collections: with that number made equal the two
builds take the same time (below). On a quiet machine the pauses may be all there is; that
could not be measured here.

Turning the adaptation off (`834ddea`, `GarbageCollectionAdaptationMode` 0) leaves 10 or 11
collections in the whole run, 5 of them full. Pairs on interleaved processors of node 0,
exchanged, all accepted with the reference counts:

| Compared | CPUs | Wall s | Process CPU s | Peak MiB | Collections gen0/1/2 |
|---|---|---:|---:|---:|---|
| `27b776a`, adapting → not | even → odd | 309.7 → 281.3 | 925.9 → 936.5 | 4,672 → 5,883 | 288/36/27 → 10/6/5 |
| | odd → even | 257.3 → 243.6 | 929.8 → 933.3 | 4,874 → 6,524 | 286/34/27 → 10/6/5 |
| `851b93a`, adapting → not | even → odd | 406.8 → 319.2 | 1,011.8 → 1,004.6 | 5,039 → 6,217 | 142/30/27 → 11/6/5 |
| | odd → even | 441.0 → 402.3 | 1,041.2 → 1,025.7 | 4,915 → 6,480 | 137/34/29 → 11/6/5 |
| neither adapting, `851b93a` → `27b776a` | even → odd | 301.0 → 292.9 | 963.7 → 985.0 | 6,053 → 6,435 | 11/6/5 → 11/6/5 |
| | odd → even | 259.4 → 259.3 | 950.6 → 943.5 | 6,255 → 6,323 | 11/6/5 → 11/6/5 |
| `851b93a` adapting → `27b776a` not | even → odd | 280.9 → 259.0 | 926.6 → 949.8 | 4,916 → 6,329 | 154/35/28 → 11/7/5 |
| | odd → even | 310.4 → 298.2 | 967.6 → 966.1 | 4,991 → 6,265 | 161/34/29 → 10/6/5 |

With the adaptation off the three changes cost nothing on eight threads, and the collector
setting by itself is worth 5% to 22% of wall time on this loaded host. It cost 1.2 to 1.6 GiB
of peak memory. The pairs differ a great deal from one to the next because the load did; each
row's two figures were measured together.

### Where the memory went, and the young generation's budget

Without the adaptation a heap of the server collector may allocate 200 MB in its young
generation before a collection, 1.6 GB on eight processors, and full collections are few, so
large garbage waits longer. `0422e6b` sets `System.GC.Gen0MaxBudget` to 32 MB a heap. The
figure was chosen from three, all of Mathlib on eight threads, adaptation off on both sides,
interleaved processors, exchanged:

| Budget a heap | Wall s | Process CPU s | Peak MiB | Collections gen0/1/2 |
|---|---:|---:|---:|---|
| runtime's own (200 MB) against 64 MB | 285.5, 281.1 | 948.4, 950.9 | 6,306, 5,447 | 10/6/5, 25/10/6 |
| exchanged | 254.9, 256.7 | 928.0, 920.0 | 6,223, 5,819 | 10/6/5, 27/8/5 |
| 32 MB against 128 MB | 295.0, 288.3 | 970.1, 968.5 | 5,255, 5,976 | 35/12/6, 17/8/5 |
| exchanged | 282.6, 290.3 | 984.8, 975.0 | 5,811, 5,772 | 36/12/6, 16/7/6 |

Time does not separate the four. Peak memory falls with the budget on average and varies by
half a gigabyte between runs of one setting: the peak is set by where the five or six full
collections fall among the large allocations. Budgets under 32 MB were not measured. The
budget is no bound on what can be checked; reaching it starts a collection.

The seven smaller libraries on eight threads (interleaved processors, not exchanged), peak MiB
and collections; every run's result lines equal the reference:

| Library | Adapting (`851b93a`) | Not adapting | 64 MB | 32 MB |
|---|---:|---:|---:|---:|
| init | 492, 17/17/17 | 560, 3/3/3 | 583, 3/3/3 | 603, 3/3/3 |
| std | 714, 20/19/19 | 970, 3/3/3 | 999, 4/3/3 | 867, 4/3/3 |
| cslib | 2,120, 25/16/16 | 3,258, 5/4/3 | 2,708, 8/5/4 | 2,426, 12/7/4 |
| cedar | 1,043, 22/21/21 | 1,484, 4/4/4 | 1,362, 4/3/3 | 1,248, 6/4/4 |
| con-leche | 1,021, 34/24/24 | 1,269, 7/4/4 | 1,254, 8/5/4 | 1,221, 8/5/4 |
| navier-stokes-euler | 1,471, 27/23/21 | 1,916, 5/4/4 | 1,834, 6/4/4 | 1,705, 7/5/4 |
| reachability | 313, 13/13/12 | 402, 3/3/3 | 407, 3/3/3 | 404, 3/3/3 |

Under the adaptation nearly every collection of a small library was a full one, started by a
large allocation; that is where its lower memory came from, and its pauses.

Other settings tried:

- With the adaptation left on, on cslib with four threads (default 90/26/22 collections and
  2.11 GB; adaptation off 9/7/7 and 2.77 GB): `GCDTargetTCP` 10 and 30, `GCDGen0MaxBudget`
  256 MB, `GCDGen0GrowthPercent` and `GCDGen0GrowthMinFactor` 1,000, `GCConserveMemory` 0 gave
  94 to 131 collections, no fewer.
- `GCgen0size` 64 MB with the adaptation left on: all of Mathlib on eight threads had
  60/32/27 collections and the default's memory within 0.2 GiB (4,985 to 5,070 MiB). Against
  the default it took 270.9 for 292.3 s and 281.0 for 319.4 s; against the adaptation off,
  358.8 for 336.2 s and 292.4 for 291.4 s. It is read only from the environment of the
  process (`DOTNET_GCgen0size`, hexadecimal): a small allocation test showed
  `System.GC.Gen0Size` in the program's configuration changes nothing (578 collections for
  598, where the environment variable gave 115). So it is not something the build can carry.
  A launcher that must keep memory where it was under the adaptation can set
  `DOTNET_GCDynamicAdaptationMode=1` and `DOTNET_GCgen0size=4000000`.

### The final head against `851b93a`

`0422e6b` (the three changes, the collector without adaptation, 32 MB young budget) against
`851b93a` as it was. All of Mathlib, 16 GiB limit, memory on node 0, each pair started
together on the even and the odd processors of 0–15; every run accepted with the reference
result lines (714,712 checked, 4 assumed, 0 failed, 0 declined).

| Run | CPUs | Wall s | Process CPU s | Peak MiB | Collections gen0/1/2 |
|---|---|---:|---:|---:|---|
| 8 threads | even → odd | 363.6 → 328.7 | 966.4 → 974.6 | 5,153 → 5,209 | 89/24/20 → 36/12/6 |
| 8 threads | odd → even | 317.0 → 318.1 | 990.0 → 1,006.3 | 4,975 → 5,291 | 130/30/26 → 36/12/6 |
| 8 threads | even → odd | 347.6 → 323.2 | 1,002.4 → 1,008.4 | 4,877 → 5,310 | 160/35/28 → 36/14/6 |
| 8 threads | odd → even | 279.9 → 271.6 | 983.2 → 976.5 | 4,996 → 5,214 | 158/33/26 → 34/13/6 |
| 1 checking thread on 8 processors | odd, even (started 7 min apart) | 965.4 → 969.9 | 873.8 → 870.9 | 4,725 → 5,097 | 121/53/44 → 30/12/6 |

On eight threads wall time falls 9.6%, 7.0% and 3.0% in three pairs and is level in one
(+0.3%), on a host where each process was getting two to four of its processors; CPU is
within 2% either way; peak memory is 0.05 to 0.42 GiB higher. One checking thread on eight
processors takes the same time and 0.36 GiB more. On one processor, where the runtime uses the
workstation collector, the final head measured alone took 1,105.0 s wall and 959.3 s CPU with
a peak of 5,267 MiB and 321/76/11 collections, as `27b776a` did in the pairs above (5,283 and
5,286 MiB): the collector settings change nothing there, and the 1.5 GiB saved is the three
changes'.

The seven smaller libraries on the final head matched the reference result lines on one
processor and on eight threads. Peak MiB on eight threads, `851b93a` → `0422e6b` (measured at
different times): init 492 → 557, std 714 → 910, cslib 2,120 → 2,436, cedar 1,043 → 1,234,
con-leche 1,021 → 1,225, navier-stokes-euler 1,471 → 1,679, reachability 313 → 396. The
small libraries pay more in proportion than Mathlib does: under the adaptation nearly every
one of their collections was a full one, and now three or four are.

### Checks

The suite passes, 1,013 tests, with no warning (`-warnaserror`) and no suppression; the seven
differential tests pass at scale 20. Arena, final head: on one checking thread all 269
statuses equal the reference run's, including its two timeouts (`eta-struct-major-no-whnf`
and `eta-struct-major-and-no-whnf`), and on four checking threads likewise. The same two runs were made at `27b776a` and at
`834ddea` with the same result.

Faults put into scratch copies, with the tests that then fail: a kept dictionary not cleared
(14); a dictionary never given up (1); the old replace-when-grown rule (2); one block kept
(2); an allowance that never falls (1); a reused bounds array not cleared (2); a slot that
keeps its number (4); a walk that ignores the number (4); numbers restarted with the table
kept (1); a failed walk that keeps its slot (1); a whole term looked up under number 1 or
under the last number issued (1 each: this needed a test that was not there at first, two
lists remembered at once); a trim that does not empty (3); an oversized stamp table dropped at
once, its use not counted, a filled period that keeps the count, filling that does not
justify the table, the peak not recorded (1 or 2 each); the project file without the
adaptation setting or without the budget (1 each).

One test of the suite failed once in ten or so full runs during this work and passed alone
and in every other run: `SubstTests.Warm_two_argument_instantiation_has_no_argument_allocation`
(7,128 bytes allocated where none is expected). It exercises code these commits do not touch.
`Subst.MeasureSharing` is a switch for the whole process that the driver tests turn on while
this one may be measuring on another thread; that is the likely cause and was not confirmed.

## 13 December 2026 — an order of magnitude asked for; where the time is, and proofs not compared

The owner asked for ten times the speed of `2847a38` on one thread and on eight. This section
and the ones after it record what was reached, change by change. The base figures are the ones
above: all of Mathlib on one processor in 1,105 s wall and 959 s CPU, and on eight threads in
272 to 329 s wall and 975 to 1,008 s CPU.

### Where a check of Mathlib's first 100,000 declarations spends its time

Sampled with `dotnet-trace` at `2847a38` on one processor (`s-ml100k.ndjson`; 96.6 s of
samples in the check, 14.7 s in the reader). Shares of the check:

| Where | Share |
|---|---:|
| Substitution, self time (`Subst.TraverseCore`) | 28.1% |
| Interning what it builds (`ExprArena.Probe`, `Mk`, `AppendNew`) | 16.1% |
| Comparing a term with a type not yet built (`ClosuresEqual`) | 4.8% |
| The reduction machine, self time (`ReduceClos`) | 3.7% |
| The level-parameter walk over each declaration (`CheckLevelParamsDeclared`) | 3.6% |
| Dictionaries | 2.5% |
| `InferApp`, self time | 2.3% |
| `FindConstant` | 2.1% |

Substitution with everything under it is 48% of the check. By what asked for it: reading a
reduced term back out of the machine 18.4% (`Materialize` 10.9%, `MaterializeApp` 7.6%);
opening the body of a lambda that is checked against a type 9.9%, of which 7.2% is the one
body of a declaration's own value; `InferApp` 7.3%; `InferCore` 3.9%; an application checked
against a domain 5.6%. Over all of Mathlib the base makes 3.44 thousand million substitution
visits and 2.0 thousand million probe steps for 61.7 million inferences: 55 visits an
inference, and 32 for every term the file holds. A visit costs about 125 ns here, which is the
price of two or three reads that no cache holds (the node, the memo, the intern slot), not of
the instructions. Reading the file is 82 to 100 s of the 959.

So no one thing is a multiple of the whole. Half of the check is building terms that are
compared and thrown away, and the checkers that are several times faster do not build them:
they compare under an environment, or keep values as closures. That is a different checker
from this one, not a change to it; what follows are the changes that this one admits.

### Arguments that are proofs are not compared

`docs/design.md`, section 3. Where the arguments of two applications of one constant are
compared, a differing pair is skipped when the constant's type says the argument is a proof.
One binary (`2847a38` with the change), the switch off and on (`DIESIS_PROOF_ARGUMENTS=0`
against unset), each pair started together on two processors of node 0 and then exchanged;
every run accepted.

| Input | Processors | Steps | Check s | Process CPU s | Peak MiB |
|---|---|---:|---:|---:|---:|
| Init | 10 → 12 | 25,565,374 → 25,295,810 | 44.6 → 41.7 | 50.6 → 43.8 | 417 → 417 |
| Init | 12 → 10 | the same | 43.8 → 46.5 | 50.2 → 54.4 | 417 → 419 |
| Mathlib, first 100,000 | 6 → 8 | 45,667,088 → 39,516,986 | 90.6 → 81.6 | 100.8 → 92.8 | 750 → 736 |
| Mathlib, first 100,000 | 8 → 6 | the same | 105.0 → 97.4 | 101.3 → 95.8 | 753 → 736 |

On the prefix the steps fall 13.5%, the substitution visits 10.9% (373.7 to 332.9 million),
the probe steps 9.7%, the proof-irrelevance checks 19.1% (2,281,033 to 1,844,491) and the
early comparisons of arguments 29.9% (1,150,947 to 806,654, none given up where two were);
134,673 pairs are left uncompared. The check takes 7 to 10% less time and the process 5 to
8% less CPU. Init has little of this: 6,774 pairs, 1.1% of the steps, and times within the
noise of the host (the two orders disagree in sign).

Checks for this change: the suite, 1,029 tests, with no warning and no suppression; the
Arena's 269 statuses equal to the reference run's (`y1`), its two timeouts included; Init
accepted with the reference's result lines. Faults put into a scratch copy, each caught by at
least one test of `ProofArgumentTests`: every position marked; the position off by one where
two applications of a definition are compared, and where two others are; any sort taken for
`Prop`; the binders of the head not counted, or too few accepted; the binder a bound
predicate is read from off by one in either direction, read from the telescope when it is
bound in the domain, and the reverse; marks read past the 64th, on each of the two paths;
the marks on outside the check of a declaration, and left on after one; the marks kept when a
constant is withdrawn; a fork that does not take the switch; the switch not read.

### Dropped: a round on the threads that takes every registered declaration

On several threads the declarations an admission can read are checked in a round before it
(`docs/design.md`, section 11): on Mathlib 470 rounds on the threads, 97,466 declarations,
in which eight threads do the work of about three. The change tried: such a round takes
every declaration registered so far, since all of them must be checked in the end and the
admission waits for the round either way. Mathlib, eight threads on eight processors of node
1, the two binaries started together on the even and the odd processors and then exchanged;
all four runs accepted with the same counts.

| | Wall s | Check s | Process CPU s | Steps | Rounds on the threads | In them s | Peak MiB |
|---|---:|---:|---:|---:|---:|---:|---:|
| Rounds of what is read, even | 224.8 | 146.6 | 798.8 | 404,973,484 | 470 | 32.5 | 5,611 |
| Rounds of everything, odd | 261.2 | 183.3 | 818.7 | 422,214,569 | 271 | 146.8 | 5,631 |
| Rounds of everything, even | 215.1 | 139.5 | 803.5 | 423,053,255 | | | 5,202 |
| Rounds of what is read, odd | 203.7 | 127.9 | 782.7 | 405,996,946 | | | 5,389 |

Slower in both orders, by 16% and 6% of wall time, with 2.5% more CPU and 4% more steps.
A round is a barrier: it ends when its last declaration does, and the other seven threads
wait for that one. A round of everything is two thousand declarations with the long ones
anywhere among them, so each of the 271 ends in such a wait, and each ends the workers' runs
of declarations, which costs the memos. The rounds of what an admission reads are short for
the same reason they are narrow, and the last round, which has no barrier inside it, is
where eight threads are worth seven. Not kept.

### The proof arguments on all of Mathlib, one processor

The same pair as on the prefix: one binary at `1e3d387`, the switch off and on, started
together on processors 10 and 12 of node 0 and exchanged. All four runs accepted with the
reference result lines.

| Switch | Processor | Wall s | Check s | Process CPU s | Steps | Peak MiB |
|---|---|---:|---:|---:|---:|---:|
| off | 10 | 709.6 | 637.7 | 701.4 | 427,273,135 | 5,282 |
| on | 12 | 650.5 | 578.6 | 643.1 | 365,857,615 | 5,230 |
| on | 10 | 677.2 | 599.5 | 649.7 | 365,857,615 | 5,235 |
| off | 12 | 742.4 | 665.5 | 715.2 | 427,273,135 | 5,290 |

Steps fall 14.4%, process CPU 8.3% and 9.2%, wall time 8.3% and 8.8%, and the peak is 52 to
55 MiB lower. (These runs took 700 s where the base's reference run took 1,105 s: the host
was less loaded this evening. Only runs made together are compared.)

### Dropped: the universe parameters under a term kept in its node

Every declaration's type and value are walked to check that they name only declared universe
parameters. Timed directly on the prefix that walk is 3.8 s of a 76 s check, 5.0%: 18.6
million node visits, 13.5 million of them first visits, since 89% of the file's terms hold a
universe parameter. With the walk taken out altogether (not a checker; only to bound the
gain) the check took 3.6% less (80.6 → 77.6 s and 77.4 → 74.7 s in a pair), because the walk
also brings into the cache the nodes inference reads next.

The change tried kept, in the twelve unused bits of a node's flags, the number of the set of
parameter names under the node, worked out from the children's when the node is made, with
a table of sets and of unions beside the levels; a declaration whose root set is among its
declared names then needs no walk, and the walk stays for everything else. It passed the
suite and its own twelve tests. Measured on the prefix against the head without it: check
88.9 → 84.4 s (−5.1%) in one order and 64.0 → 64.8 s (+1.3%) in the other; process CPU 96.3 →
94.8 s and 80.0 → 80.8 s. And twelve bits are not enough: the 4,095 numbers were used up
within the first 100,000 declarations, because a declaration with *k* automatically named
universes has subterms over many of the 2^k subsets. Mathlib's 739,167 declared lists use 611
names in 2,680 distinct lists; a mask over the first eleven names seen would cover 82.6% of
the lists and over the first fifteen 90.2%, at the price of more bits taken from the node.
Not kept: at most 3.6% for a change to the node layout and to the levels in the trusted
base, and under 2% as measured.

### The lines decoded on a second thread when the check is on several

With eight threads the file is still read on one, and that was 68 to 77 of some 200 seconds
of wall time on Mathlib. A trace of the reader gives the splitting of the file into lines and
the reading of numbers out of them about two fifths of it; the rest is entering the records
into the tables, which is in file order by its nature. For a check on several threads the
reader now does the first part on a second thread, ahead of the thread that enters the
records ([design, section 11](design.md#11-checking-on-several-threads)). A check on one
thread reads as before.

Mathlib, eight threads on eight processors of node 1, the head before the change (`86f0012`)
and with it, started together and exchanged. All four runs accepted with the same result
lines.

| Binary | Processors | Wall s | Read s | Check s | Process CPU s | Peak MiB |
|---|---|---:|---:|---:|---:|---:|
| before | even | 200.8 | 72.5 | 127.5 | 814.1 | 5,617 |
| decoded ahead | odd | 187.9 | 61.5 | 125.5 | 827.2 | 5,804 |
| decoded ahead | even | 291.5 | 52.8 | 237.5 | 850.2 | 5,603 |
| before | odd | 313.8 | 67.9 | 245.1 | 891.2 | 5,346 |

Reading is 11.0 and 15.1 seconds shorter, 15% and 22%, and the wall time 6.4% and 7.1%.
(The second two runs met a busier machine: their checks took twice as long, in both
binaries alike.) Process CPU is 1.6% more in one order and 4.6% less in the other. The peak
is 187 and 257 MiB higher. The two runs of the head before differ from each other by 271
MiB, so this is not outside what two runs of one binary show, but it has the same sign in
both orders and is reported as a cost of 3% to 5% until it is shown otherwise. On the first
100,000 declarations the same pair gave 38.1 → 36.0 s and 37.7 → 34.3 s, with the peak 1,080
→ 1,116 MiB and 1,080 → 1,088 MiB.

It is less than two fifths of the reading because the thread that enters the records is
then the slower of the two: 107 million terms looked up in a table that does not fit in any
cache is where its time goes, and no second thread helps with that while the table has one
writer.

Checks on this change: build with no warnings; 1,074 tests pass; no suppressions; the 269
Arena tests have the reference statuses both on one thread and with `DIESIS_JOBS=8`, which
is where the change acts. Faults injected into a scratch copy, each caught by the tests of
`ReaderDecodeAheadTests`: batches taken last in, first out; a fault of the decoding thread
raised before the lines of its batch; that fault not raised; the text of a name taken one
byte off; empty lines not counted; the last batch not handed over; a batch handed back
without being emptied; the universe arguments of a batch dropped at every line; a line the
direct readers refuse not kept for the general reader. With the decoding thread not waited
for (stopped or not) the test run does not complete: that thread uses a queue the reader
has disposed of and the test process ends with that error.

### The head `43e56ed` against the base `2847a38`, and how far that is from ten times

What was asked was ten times, on one thread and on eight. What was reached is about 1.09
times on one processor and between 1.05 and 1.2 times on eight threads, with one of four
eight-thread comparisons showing nothing in wall time.

Mathlib, one processor, the two binaries started together on processors 10 and 12 of node 0
and exchanged:

| Binary | Processor | Wall s | Read s | Check s | Process CPU s | Steps | Peak MiB |
|---|---|---:|---:|---:|---:|---:|---:|
| base | 10 | 911.8 | 82.1 | 828.8 | 789.8 | 427,273,135 | 5,287 |
| head | 12 | 834.5 | 86.8 | 746.6 | 717.5 | 365,857,615 | 5,236 |
| head | 10 | 816.0 | 84.1 | 731.0 | 733.3 | 365,857,615 | 5,227 |
| base | 12 | 873.7 | 79.9 | 793.0 | 798.0 | 427,273,135 | 5,290 |

Wall time is 1.09 and 1.07 times shorter, process CPU 1.10 and 1.09 times, and the peak 51
and 63 MiB lower. An earlier pair of the base against `1e3d387`, which has the same code on
one thread, gave process CPU 751.0 → 690.0 s and 777.5 → 717.6 s.

Mathlib, eight threads on eight processors of node 1 (`DIESIS_JOBS=8`, each pair in a unit
with `MemoryMax=16G`), the two binaries started together on the even and the odd processors
and exchanged; the pair was run twice because the machine was carrying a load average of
140 during the first and about 75 during the second:

| Pair | Binary | Processors | Wall s | Read s | Check s | Process CPU s | Peak MiB |
|---|---|---|---:|---:|---:|---:|---:|
| first | base | even | 456.5 | 98.2 | 356.7 | 1,014.8 | 5,675 |
| first | head | odd | 379.4 | 94.3 | 283.2 | 925.8 | 5,572 |
| first | head | even | 606.8 | 104.5 | 500.7 | 959.1 | 5,828 |
| first | base | odd | 586.4 | 110.9 | 474.0 | 1,064.2 | 5,658 |
| second | base | even | 345.9 | 91.9 | 253.0 | 1,039.4 | 5,642 |
| second | head | odd | 329.1 | 82.0 | 243.5 | 973.2 | 5,739 |
| second | head | even | 228.7 | 62.1 | 165.3 | 856.7 | 5,556 |
| second | base | odd | 259.5 | 74.3 | 184.0 | 929.0 | 5,678 |

Wall time is 1.20, 0.97, 1.05 and 1.13 times shorter in the four comparisons, process CPU
1.10, 1.11, 1.07 and 1.08 times. The peak is 103 MiB lower, 170 higher, 97 higher and 122
lower: no direction. All twelve runs of the two tables accepted Mathlib with the result
lines of the reference. With the machine that busy a wall time on eight threads is mostly
the other work's; the process CPU is the steadier figure.

The seven smaller libraries on the head, one processor (14, node 0) and eight threads
(processors 0 to 7), each accepted with result lines identical to the reference outputs:

| Library | Wall s, one | CPU s, one | Peak MiB, one | Wall s, eight | CPU s, eight | Peak MiB, eight |
|---|---:|---:|---:|---:|---:|---:|
| Init | 60.4 | 51.5 | 421 | 16.6 | 48.0 | 609 |
| Std | 79.4 | 66.9 | 612 | 29.2 | 72.5 | 859 |
| Cslib | 296.7 | 262.0 | 2,070 | 88.1 | 282.2 | 2,293 |
| Cedar | 107.1 | 93.5 | 867 | 37.0 | 101.6 | 1,279 |
| con-leche | 93.7 | 76.5 | 802 | 40.4 | 83.8 | 1,242 |
| navier-stokes-euler | 181.4 | 153.7 | 1,553 | 85.0 | 192.6 | 1,672 |
| reachability | 26.7 | 25.4 | 231 | 20.5 | 31.5 | 413 |

Also on the binary built at `43e56ed`: build with no warnings, 1,074 tests, no suppressions,
and the 269 Arena tests with the reference statuses on one thread and with `DIESIS_JOBS=8`.

**What stands between this and ten times.** The two changes kept take work away at the
edges: comparisons of proofs that need not be made, and a part of reading that a second
thread can do. Nine tenths of the time is untouched by both. The table at the head of this
section says where it is: about half of a check builds terms by substitution and looks them
up in the table of all terms, a sixth reads the machine's values back into terms, a tenth
opens the bodies of binders with fresh variables, and a twentieth walks each declaration for
its universe parameters. Nearly all of what is built is compared once and never read again.
None of that is a slow loop that can be made fast where it stands; it is what a checker
whose values are terms has to do. Mathlib is 427 million steps of the machine on the base
and 366 million now, at about 1.8 microseconds of process CPU a step, and a step costs that
because it ends in several lookups in a table of two gigabytes. Ten times needs both far
fewer terms built and a step that does not touch that table:

- Values that are not terms: closures over an environment compared with each other
  directly, with a term built only when one is kept (a declaration's stored type, a memo
  key). That removes the substitution, the read-back and the opening of binders, which are
  three quarters of the check, and replaces them with work that stays in the cache.
- Memos held in the node or beside it by index, not found by hashing.
- Reading that enters records into a table laid out in file order, which needs no lookup
  for a record the exporter has already made unique, and so can overlap with the checking.

Each of the three replaces a structure the kernel's soundness argument is written against
(section 2 to 4 of the design), so each is a rewrite of part of the trusted base with its
own proof obligations and its own months of the cross-checks this record describes, not a
change of the size made here. On eight threads the further bound is the order of the file:
45 seconds of rounds before the admissions and the single-threaded part of reading do not
shrink with more threads.

## 14 December 2026 — dropped: conversion on paired closures

No speedup, and none of its code is in this tree. The experiment starts from `a82d078`
and is kept on the local branch `zj-values` (commit `caa654b`, subject beginning
`PROTOTYPE:`), where `DIESIS_VALUES=1` enters a conversion that compares two closures
with delayed term and universe substitutions and the ordinary checker stays the default.
It was an attempt at an order of magnitude; it was not validated on a full library and is
not for merging. The figures below are that branch's own.

Each row uses the same Mathlib prefix of 100,000 declarations, including reading
the NDJSON. Both builds started together on different physical cores of the same
node. The second pair exchanges the sets. Each cell gives **wall seconds / CPU
seconds / peak MiB** from GNU time. The base in every row is the same local
build. All the one-CPU experiments accepted the prefix. Only the last one is on
the branch.

| Experiment on one CPU | Base A | Experiment A | Base B | Experiment B |
|---|---:|---:|---:|---:|
| Declaration-local open inference | 105.85 / 103.46 / 735 | 213.62 / 208.86 / 782 | 107.83 / 102.50 / 731 | 214.53 / 202.51 / 739 |
| Keep environments across the run | 107.84 / 104.69 / 736 | 192.73 / 187.46 / 801 | 106.70 / 99.78 / 738 | 207.74 / 193.42 / 795 |
| Memoise structural comparisons on large DAGs | 136.79 / 108.60 / 737 | 184.13 / 146.87 / 791 | 149.72 / 110.42 / 738 | 209.59 / 149.15 / 794 |
| Share readback of open applications | 150.25 / 109.89 / 736 | 169.45 / 130.93 / 794 | 148.74 / 105.43 / 739 | 179.79 / 129.70 / 797 |
| Reduce in both environments during open inference | 149.39 / 111.27 / 734 | 212.84 / 162.32 / 793 | 127.32 / 103.53 / 733 | 176.97 / 146.48 / 789 |
| Compare after cheap reduction with ordinary inference | 110.61 / 100.11 / 733 | 119.79 / 108.79 / 717 | 107.23 / 97.64 / 737 | 117.34 / 106.48 / 720 |
| Compare at application type mismatches only | 104.90 / 96.67 / 735 | 109.01 / 99.46 / 724 | 104.20 / 96.62 / 738 | 107.82 / 100.97 / 721 |
| Group beta steps and fall back at the root | 106.77 / 97.85 / 741 | 108.18 / 100.31 / 720 | 99.69 / 95.29 / 737 | 102.94 / 98.88 / 720 |
| Cache level equality and also try non-theorems | 98.37 / 94.15 / 737 | 103.41 / 99.17 / 730 | 102.74 / 96.31 / 742 | 107.77 / 100.77 / 720 |
| Compare binders and delay argument lookup | 108.39 / 96.59 / 736 | 116.17 / 104.99 / 722 | 114.25 / 99.36 / 737 | 116.25 / 102.89 / 717 |

The last row ran on CPUs 10 and 12. With eight threads, the equivalent
comparison ran on even and odd CPUs from 0 through 15 under a 16 GiB memory
limit. All eight final outputs have the same result lines, including 97,877
checked, three assumed, zero failures and zero declines.

| Experiment on eight threads | Base A | Experiment A | Base B | Experiment B |
|---|---:|---:|---:|---:|
| Compare binders and delay argument lookup | 44.94 / 100.72 / 1,094 | 47.37 / 110.04 / 1,086 | 41.22 / 103.58 / 1,095 | 47.55 / 109.12 / 1,084 |

Dividing the sum of base times by the sum of prototype times gives 0.94× CPU
and 0.96× wall on one processor, 0.93× CPU and 0.91× wall on eight. The
prototype regressed in both orders at both thread counts.

### Where the extra work came from

The first five rows tried opening whole declaration bodies in an environment,
carrying a suspended type through inference and comparing two such types. The
earlier open-body experiment of 12 December lost sharing. Here each inferred
type was memoised by input expression and environment, and the second version
also interned extensions of the input context by a scoped variable across a run.

The first version still visited 686.5 million nodes in substitution against
332.9 million at base. The second visited 594.2 million. Both spent about
49 seconds on one declaration, `Rep.instMonoidalCategory._proof_14`. A sample
during that check put 98.9% of self time in comparing closures. A shared pair
was visited along every path to it. Memoising the pairs within one comparison
removed that delay. The resulting trace still put 39.5% of checking samples
in substitution requested by materialisation. The fourth version shared the
quotation of an application under an input environment and brought the visits
down to 317.9 million. This still paid for looking up input expressions,
environments and output terms. Reducing on both sides during this inference
cut visits to 300.3 million but raised machine steps to 120.7 million against
39.5 million at base.

The sixth version kept ordinary inference and ran a pair of evaluators after
cheap reduction during equality. It took 91.2 million steps and 346.2 million
visits. The seventh moved the comparison to the boundary where inference would
otherwise have to build types after a syntactic mismatch. Grouping beta steps
and giving up on the entire pair when a subcomparison needed readback took
65.5 million steps down to 49.6 million. Repeated universe comparisons still
took 26.2 million level steps. The ninth version memoised positive level
equalities and permitted bidirectional checking of more constant applications.
Level steps fell to 2.49 million, but more types had to be inferred again.
The last version kept the level memo and restored the original selection of
applications. It compares binder bodies under the same variable, consumes
leading lambdas before deciding whether to push a universe substitution, and
delays forcing arguments until they are needed.

### Profile of the last version

Separate sampled thread-time traces on CPU 8 gave these fractions of checking
samples, excluding reading. Inclusive figures overlap.

| Work | Base | Prototype |
|---|---:|---:|
| Substitution including callees | 45.86% | 37.62% |
| Substitution for machine readback | 17.13% | 15.76% |
| Substitution in checking lambdas | 10.44% | 10.02% |
| Intern probing, self | 10.08% | 7.93% |
| Comparing closures syntactically, self | 5.12% | 5.06% |
| Walking declared level parameters, self | 4.17% | 4.32% |
| Comparing head values, self | — | 6.15% |
| Exposing heads, self | — | 4.31% |

Substitution visits fell from 332.92 to 291.79 million and intern probes
from 203.87 to 185.93 million. Machine steps rose from 39.52 to 62.94 million.
Much of the same work is still done at two representations. A failed attempt
can pay for the new evaluation, readback and the old equality procedure.
The experiment does not establish a speed for a checker that interns values
once and uses the same identities for inference, reduction and equality.

Reading alone took 20.6 and 22.3 seconds of the one-processor base wall times
in the last pair and 10.1 and 10.4 seconds on eight threads. Each exceeds
one tenth of the corresponding total wall time on this prefix. Even eliminating
all checking would leave the reader over that budget.

### Checks on the prototype

With the switch on and off, a separate instrumented driver emitted identical
declaration indices, name ids and verdicts for all 100,000 records in the
prefix, all 58,547 in Init and 5,729 reached in the 115 Arena rejection
files. Init matched the reference with 57,938 checked and four assumed.
On one thread all 269 Arena statuses and reported counts matched the reference.
Of those, 152 accepted, 115 rejected and two reached the runner timeout in
both runs. Those two have no checker verdict. The 115 rejections also matched
in eight-thread mode, which retries unsuccessful runs on one thread.

The Release build had no warnings, the suppression check passed and all 1,080
tests passed. In scratch builds, omitting the left level id from the memo key,
always projecting the first field and skipping binder bodies each caused the
corresponding negative test in `ValueConversionTests` to accept an invalid term.
Disabling the path failed all three tests with the switch on. These checks do
not establish soundness or identical resource outcomes. The eight-library runs,
full Mathlib and the complete eight-thread Arena suite remain untested.

## 14 December 2026 — interned value kernel, fast reader, and flat metadata

Base `16235c9` (`bin-z43`) against the final head (`bin-zk14`). Four changes
were kept:

1. **Flat metadata arrays, inline 12-bit loose-bvar support masks, non-interning
   bulk load, and reusable forked level arenas** (`src/Diesis.Core`): dense
   `NameId`-indexed arrays for `Env`, constructors, recursors, and structures
   (cleared on `Withdraw`); 11-bit inline loose-bvar mask + overflow bit packed
   into bits 4..15 of `Node.Flags` (masked to `PublicMask` by `ExprArena.Flags`,
   with `UsesBVar0` answered in one bit test and conservatively set on
   `SupportWideBit`); `BeginBulkLoad`/`EndBulkLoad` appending loaded terms
   without intern-table probing; and `LevelArena.ForkReusable` tagging
   fork-owned levels with `ForkBit` and checking `HasParentOverlap` before
   cross-round reuse.
2. **Single-pass plain scanner and multi-worker chunk decoder**
   (`src/Diesis.Load`, `src/Diesis.Cli`): in-place scanning of canonical plain
   records (`app`, `forallE`, `lam`, `const`, `bvar`, `sort`, `proj`, `in`) on
   one thread (`ReadSequentialFast`), and parallel 2 MiB raw chunk decoding
   (`DecodeWorkers = min(jobs, 6)`) applied in strict file order on several
   threads (`ReadDecodedParallel`).
3. **Interned NbE value kernel (`ValueStore` and `ValueChecker`)**
   (`src/Diesis.Core`, `src/Diesis.Cli`): one session-scoped unmanaged store of
   24-byte `ValNode` values and 16-byte parallel `ValMemo` slots shared across
   evaluation, weak-head reduction, inference, and definitional equality without
   syntax readback; support-trimmed `EnvFrame` closures, canonical locals
   `(depth, typeValId)`, pending universe substitutions, multi-lambda peeling,
   stack telescope peeling with read-only `MatchesValRev`, conservative
   `StaticallyNotProof`, and cross-round worker `ValueStore` survival via
   `RebindForNextRound`. The term-based `TypeChecker` remains runnable via
   `DIESIS_VALUE_CHECKER=0`.

### Full Mathlib (721,845 declarations; 714,712 checked, 4 assumed, 0 failed)

All pairs started together on pinned CPUs of one NUMA node under
`MemoryMax=16G` (1T: CPUs 18 vs 20 on Node 1; 8T: even vs odd CPUs `0..15` on
Node 0), then repeated with the CPU sets exchanged. Every run accepted with
result lines identical to `corpus/y1/mathlib.out` (0 diff lines).

| Mode & order | Base wall / read / check / CPU s / peak MiB | Head wall / read / check / CPU s / peak MiB | Speedup (wall / CPU) |
|---|---:|---:|---:|
| 1 CPU, Order A (18 vs 20) | 796.93 / 114.7 / 681.0 / 687.88 / 5,235 | 683.90 / 76.6 / 605.5 / 598.17 / 6,575 | 1.17× / 1.15× |
| 1 CPU, Order B (20 vs 18) | 823.77 / 103.2 / 719.4 / 745.02 / 5,235 | 733.09 / 74.3 / 656.9 / 646.60 / 6,573 | 1.12× / 1.15× |
| 8 threads, Order A (even vs odd) | 208.17 / 60.5 / 146.5 / 830.81 / 5,650 | 197.93 / 27.1 / 169.0 / 677.82 / 8,163 | 1.05× / 1.23× |
| 8 threads, Order B (odd vs even) | 157.36 / 39.6 / 116.8 / 810.43 / 5,795 | 156.77 / 20.8 / 134.2 / 674.20 / 8,345 | 1.00× / 1.20× |

Combined across both orders: on 1 CPU, **1.14× wall** (1,620.7 → 1,417.0 s),
**1.15× CPU** (1,432.9 → 1,244.8 s), and **1.44× read** (217.9 → 150.9 s). On
8 threads, **1.03× wall** (365.5 → 354.7 s), **1.21× CPU** (1,641.2 → 1,352.0 s),
and **2.09× read** (100.1 → 47.9 s). The 613,775-declaration
final round fell **1.32×** in Order A (112.8 → 85.3 s) and **1.22×** in Order B
(92.5 → 75.7 s), but one single declaration in the pre-admission cone
(`CategoryTheory.Limits.colimitLimitToLimitColimit_surjective`) took **35.8 s**
in Order A and **32.9 s** in Order B on one thread inside `ValueChecker`
(holding the `CondensedMod.IsSolid` round barrier while the other seven threads
waited; **29.8 s** on 1 CPU), offsetting most of the 8-thread wall gain. On 1
CPU, substitution `Traverse` steps fell 98.5% (3,034.7 M → 46.7 M, inductive
admissions only), universe level steps fell 98.5% (40.84 M → 0.61 M),
proof-irrelevance checks fell 47.2% (16.03 M → 8.47 M), and runs of declarations
fell from 5,678 to 421.

### Mathlib 100k prefix (`s-ml100k.ndjson`, 97,880 checked/assumed)

Paired runs vs `bin-z43`, both orders (wall / read / CPU s / peak MiB):

| Version | Mode | Base A | Exp A | Base B | Exp B | CPU multiple |
|---|---|---:|---:|---:|---:|---:|
| `bin-zk2` (ValueChecker v1) | 1T | 94.30 / 20.5 / 94.21 / 745 | 114.78 / 17.9 / 114.67 / 1,327 | 101.57 / 17.5 / 100.65 / 740 | 127.03 / 16.2 / 126.29 / 1,326 | 0.81× |
| `bin-zk2` (ValueChecker v1) | 8T | 34.92 / 9.0 / 107.52 / 1,098 | 37.30 / 6.3 / 127.12 / 2,430 | 28.95 / 7.9 / 106.60 / 1,106 | 31.18 / 6.2 / 124.35 / 2,322 | 0.85× |
| `bin-zk6` (ValueChecker v2 + bulk load) | 1T | 94.82 / 18.8 / 94.71 / 736 | 79.92 / 9.8 / 79.73 / 677 | 97.02 / 19.3 / 95.48 / 738 | 79.00 / 9.9 / 76.98 / 679 | 1.21× |
| `bin-zk6` (ValueChecker v2 + bulk load) | 8T | 30.55 / 7.5 / 108.49 / 1,111 | 24.50 / 4.6 / 90.72 / 1,382 | 30.62 / 7.6 / 110.80 / 1,088 | 25.43 / 4.3 / 92.11 / 1,341 | 1.20× |
| `bin-zk8` (`StaticallyNotProof` v1 + 1M budget) | 1T | 89.74 / 18.1 / 87.00 / 737 | 72.65 / 10.5 / 70.32 / 915 | 107.00 / 20.2 / 100.52 / 741 | 92.14 / 13.4 / 83.83 / 909 | 1.22× |
| `bin-zk9` (multi-lam + Sort 0 + single-pass reader) | 1T | 92.96 / 19.0 / 92.48 / 740 | 77.27 / 10.4 / 76.76 / 809 | 91.25 / 17.3 / 91.16 / 739 | 75.66 / 10.5 / 75.64 / 801 | 1.20× |
| `bin-zk9` (multi-lam + Sort 0 + single-pass reader) | 8T | 25.30 / 7.1 / 102.46 / 1,106 | 19.53 / 3.9 / 79.35 / 1,723 | 31.42 / 8.3 / 105.49 / 1,090 | 26.33 / 4.3 / 82.55 / 1,639 | 1.28× |
| `bin-zk12` (inline support + cross-round fork reuse) | 1T | 100.60 / 23.9 / 99.13 / 741 | 81.48 / 13.1 / 79.55 / 1,189 | 82.30 / 16.8 / 82.28 / 738 | 68.45 / 7.5 / 68.42 / 1,193 | 1.23× |
| `bin-zk12` (inline support + cross-round fork reuse) | 8T | 38.99 / 14.2 / 113.29 / 1,110 | 31.96 / 10.4 / 85.03 / 1,488 | 29.06 / 9.4 / 104.97 / 1,111 | 22.55 / 4.9 / 79.80 / 1,488 | 1.32× |
| **`bin-zk14` (final head)** | **1T** | **90.16 / 16.6 / 87.68 / 734** | **63.93 / 8.1 / 63.81 / 860** | **96.59 / 17.6 / 93.60 / 736** | **73.66 / 9.0 / 72.94 / 861** | **1.33×** |
| **`bin-zk14` (final head)** | **8T** | **24.94 / 7.5 / 96.66 / 1,090** | **19.78 / 3.7 / 76.16 / 1,612** | **23.97 / 7.0 / 96.12 / 1,100** | **18.83 / 3.8 / 79.45 / 1,645** | **1.24×** |

### Seven smaller libraries (`bin-zk14`, unpaired vs `bin-z43` reference)

Every run accepted with result lines identical to `corpus/y1/*.out` (0 diff
lines across all 14 runs).

| Library | 1T wall / CPU s / peak MiB (base CPU / MiB) | 8T wall / CPU s / peak MiB (base CPU / MiB) |
|---|---|---|
| `Init` | 46.11 / 34.12 / 525 (58.86 / 421) | 10.76 / 48.64 / 1,113 (45.89 / 557) |
| `Std` | 86.33 / 62.95 / 1,065 (71.57 / 609) | 15.27 / 70.77 / 1,786 (73.43 / 903) |
| `cslib` | 237.88 / 215.07 / 2,065 (283.10 / 2,065) | 40.85 / 212.06 / 3,286 (277.56 / 2,150) |
| `cedar` | 82.00 / 80.94 / 874 (93.15 / 854) | 18.94 / 87.95 / 1,687 (95.10 / 1,282) |
| `con-leche` | 98.32 / 97.64 / 2,552 (71.97 / 804) | 37.96 / 104.95 / 3,396 (77.62 / 1,207) |
| `navier-stokes-euler` | 162.28 / 143.03 / 1,463 (149.13 / 1,554) | 37.50 / 156.57 / 2,245 (173.04 / 1,708) |
| `reachability` | 32.33 / 26.17 / 1,477 (22.59 / 228) | 18.48 / 33.48 / 3,394 (25.25 / 367) |

`con-leche` and `reachability` regressed in both CPU and peak RSS because a
small number of huge single declarations grew `ValueStore` tables within one
declaration (where `SessionValueBudget` does not reset mid-declaration).

### Dropped experiments

1. **Uninterned bump `EnvPush` and removal of `EvalApp` prefix probe (`bin-zk3`)**:
   on `s-ml100k`, 1T regressed from `114.67 / 126.29 s` CPU (`bin-zk2`) to
   `121.06 / 130.60 s` CPU (`0.79×` vs base `100.53 / 100.61 s`, peak 995 MiB);
   8T regressed to `138.57 / 134.85 s` CPU (`0.83×` vs base `113.46 / 115.25 s`,
   peak 1,641 MiB). Losing environment-identity sharing broke open-expression
   memo hits. Reverted to exact interned `EnvPush`.
2. **Lazy `ValKind.Thunk` with untrimmed `envId` (`bin-zk4`)**: blew up RSS past
   2.0 GiB on `s-ml100k` and 2.8 GiB on `Init` and slowed checking because
   untrimmed environments broke value-identity sharing and open-term
   memoization. Reverted completely.
3. **Large 4M `SessionValueBudget` (`bin-zk11`, 4,000,000 1T / 1,500,000 fork)**:
   cut fuel burned from 45.1 M to 39.0 M and open-infer calls by 29% on
   `s-ml100k`, yet regressed 1T CPU to `81.22 / 85.36 s` vs base
   `99.62 / 98.98 s` (`1.19×`, peak **1,982 MiB**, vs `bin-zk8` `70.32 / 83.83 s`
   at 915 MiB) and 8T to `83.52 / 79.23 s` (peak **1,954 MiB**). Working sets
   exceeded the host's 22 MiB shared Skylake L3 cache. Reduced back to
   `524,288` (1T) / `393,216` (fork default; `131,072` in multi-threaded CLI)
   while keeping exact growable intern tables needed for `magma-list-deep-n36`.

### Profile of the final head (`bin-zk14`) and what stands between here and 10×

Sampled thread-time trace on `s-ml100k` (CPU 15, Node 0): reading took ~12% of
wall time; checking self time was `InferApp` 12.02%, `EvalApp` 10.88%,
`EvalAppMulti` 10.10%, `EvalCompound` 5.07%, `MkAppFlat` 4.01%, `Infer` 3.98%,
`MatchesValRev` 3.89%, `InternSimple` 3.28%, `EvalRev` 2.93%, `EvalRevAppMulti`
2.49%, `ApplySpineFromPool` 2.18%, `EnvFrame` 2.05%, `EnvsAgreeOnSupport` 1.98%,
`EvalConstLevelList` 1.79%, `InstForall` 1.37%, `IsDefEq`/`IsDefEqBody` 2.36%,
`Subst.TraverseCore` 1.22% (down from 23.8% at base).

Over half of checking time is now DRAM-latency-bound lookups across the loaded
`ExprArena` (2.2 GiB on Mathlib) and `ValueStore` during spine evaluation and
application type-checking, while the NDJSON reader alone already exceeds the
entire 10× end-to-end budget on the prefix. The next structural steps toward
3×–10× are: (1) compact binary or streaming lazy-body loading rather than eager
107 M-node NDJSON parsing; (2) 16-byte `ExprArena` nodes, topological LIFO
declaration ordering for L3 locality, and skipping argument evaluation for
non-dependent binder domains in `InferApp`; and (3) diagnosing the 30–36 s
`colimitLimitToLimitColimit_surjective` straggler and intra-declaration
`ValueStore` growth on `con-leche`/`reachability`.

### Verification

- Release build with `-warnaserror`: 0 warnings, 0 errors.
- Unit tests: 1,090 passed, 0 failed (`ValueCheckerTests` + `FastReaderTests`
  added); `scripts/check-no-suppressions.ps1`: 0 suppressions.
- Fault injection in a scratch copy: 10 of 10 injected faults (bypassing
  `UParamSetIsSubset`, `EnvsAgreeOnSupport`, `order > _lastOrder` +
  `MaxConstOrder < _visibleBelow`, `HasParentOverlap`, Prop-major recursors in
  `SameDefinitionApplied`, `_ctorDense`/`_recDense`/`_structDense` clearing in
  `Withdraw`, `SupportWideBit` conservative `InlineUsesBVar0`, and
  `ExprArena.Flags` `PublicMask`) each failed its targeted test.
- Arena 269 on 1 thread (900 s timeout): 269/269 identical to `y1` (`{0: 152, 1: 115, 124: 2}`).
- Arena 269 with `DIESIS_JOBS=8` (900 s main, 120 s corner): 269/269 identical to `y1` (`{0: 152, 1: 115, 124: 2}`).
- Fallback switches verified on `Init` (all 0 diff lines vs `y1/init.out`):
  `DIESIS_VALUE_CHECKER=0` (1T 47.5 s CPU; 8T 48.3 s CPU / 7.9 s check wall),
  `DIESIS_INTERN_LOAD=1` (41.5 s CPU), `DIESIS_PROOF_ARGUMENTS=0` (33.2 s CPU),
  `DIESIS_RUN_TERMS=0` (47.1 s CPU), `DIESIS_EARLY_ARGUMENT_STEPS=0` (31.1 s CPU).
- Eight libraries: all 8 accepted with result lines identical to `corpus/y1/*.out`
  on both 1 CPU and 8 threads.

## 14 December 2026 (continuation) — parity, wide-binder sharing, compact value store, and paired re-measurement

### Correction to the previous section (`b282c01`)

Independent simultaneous paired runs of `b282c01` (`bin-z45`) against the base
`16235c9` (`bin-z43`, `z-final47.log`) measured smaller gains and larger memory
regressions than the earlier section reported:

- **Full Mathlib, 1 CPU**: `637.5 → 568.6 s` wall (`636.9 → 568.1 s` CPU,
  `5,238 → 6,069 MiB`) and swapped `489.3 → 483.2 s` (`489.2 → 483.1 s` CPU,
  `5,237 → 5,530 MiB`), i.e. **1.01–1.12×** rather than 1.15×.
- **Full Mathlib, 8 threads**: `141.4 → 143.1 s` wall (`766.6 → 649.2 s` CPU,
  `5,429 → 8,475 MiB`) and swapped `141.8 → 138.9 s` (`756.5 → 625.8 s` CPU,
  `5,559 → 8,557 MiB`), with the check phase itself slower in wall time
  (`100.6 → 121.9 s` and `101.2 → 118.0 s`) and **+3.0 GiB** peak RSS.
- **Seven smaller libraries** (`b282c01` vs base): `con-leche` regressed
  `72.0 → 97.8 s` CPU on 1 CPU (`804 → 2,551 MiB` 1T, `1,207 → 3,372 MiB` 8T)
  and `reachability` blew up in peak RSS (`228 → 1,477 MiB` 1T,
  `367 → 3,409 MiB` 8T).

### Changes kept on top of `b282c01`

1. **Visibility, ceilings, capacity, and message parity (`2027873`)**: gated
   every dense metadata table and per-constant cache in `ValueChecker` behind
   `FindConstant`, rejected absent/later projection structures up front in
   `InferProj`, isolated negative `DefEq` entries per declaration via
   `_declEpoch`, invalidated value sessions on `Env.Withdrawals` and
   `ExprArena.Epoch`, enforced `DIESIS_WORK` (`MaxTraverseStepsPerDeclaration`)
   and explicit capacity bounds (`BudgetExceededException` /
   `ArenaCapacityException`) across `ValueStore`, `LevelArena` (`ForkBit`), and
   `ValueChecker`, and aligned `TypeCheckException` messages with `TypeChecker`.
2. **Default value kernel and dual-kernel test suite (`09dc3f1`)**: defaulted
   `TypeChecker.UseValueChecker` to `true`, parameterized all verdict,
   differential, built-in, gate, fingerprint, and manifest suites to run both
   kernels in ordinary `dotnet test` (1,634 tests total), kept the 18
   classic-internal tests on `UseValueChecker = false`, and fixed
   `BuiltinsMaskAsOf(int.MaxValue)` to exclude unvalidated built-ins.
3. **Classic kernel interned-load default and bulk-load audit (`7feed2d`)**:
   defaulted `DIESIS_INTERN_LOAD` to `1` when `DIESIS_VALUE_CHECKER=0` (since
   `perf/loop-unfolded-once` requires DAG sharing under classic `ExprArena`),
   and documented bulk-load soundness in `docs/design.md`.
4. **Wide-binder DAG sharing and lambda-argument inference (`7edc61c`)**:
   computed exact wide-binder loose-bvar support (`_wideSupport`) for `bvar >= 11`
   with sparse `EnvFrame` closures, inferred `Lam`/`LetE` arguments directly in
   `InferApp` without redundant `CheckTerm(Lam)` re-traversals, replaced the
   direct-mapped open-infer cache with an exact growable hash table
   (`_inferCheckOpenExactSlots`), and reset `_depth = 0` on closed `Infer`
   entries. This fixed both `colimitLimitToLimitColimit_surjective` (**35.8 s →
   0.7 s**, 51× faster) and `ConLeche.Cached.reduceNatI._mutual.eq_def`
   (**51.5 s → 8.4 s**).
5. **Compact `ValueStore`, SOH trimming, and closed `Bool.true` offload
   (`8ef1e5a`)**: shrank fixed per-worker direct-mapped caches from ~17.1 MiB to
   ~2.7 MiB, replaced unbounded `NameId`/`LevelListId` arrays with fixed 4k–8k
   hash caches, started and trimmed growable pools below the 85 KiB LOH
   threshold with `GCSettings.LargeObjectHeapCompactionMode.CompactOnce` on
   large spike trims (cutting Mathlib 8T LOH fragmentation from 1,334 MB to
   4.4 MB), trimmed worker stores in `FinishFork()`, derived
   `ValueSessionBudget` from `RunTerms / 8` (1T) and `ForkRunTerms / 4` (fork),
   and symmetrically offloaded closed `Bool.true` reflection (both
   `t = Bool.true` and `s = Bool.true` orientations) to
   `TypeChecker.TryWhnfClosedIsConst` + immediate arena rollback only when a
   closed `Bool.true` reduction exceeds `SessionValueBudget`.
6. **Removal of guessed caps (`c2f73d8`)**: replaced `DecodeWorkers = min(jobs, 6)`
   with `max(1, jobs - 1)`, replaced the 4,096-entry `_uparamSets` cap with an
   unbounded `Dictionary<UParamSetKey, uint>`, replaced `1<<24` dense-table caps
   on `_ctorDense`/`_recDense`/`_structDense` with sparse-density guards backed
   by exact dictionaries, exposed `ExportReaderOptions.ReadChunkBytes` for
   testing, and added overflow tests.
7. **Strengthened visibility/session fault-injection tests and design docs
   (`4ae2690`)**: exposed internal table-lookup helpers so every dense-table
   and session-invalidation test catches its injected fault directly (13/13
   caught in a scratch copy), and updated `docs/design.md`.

### Full Mathlib paired results (`bin-z43` vs `bin-zk-final` = publish of `c2f73d8`)

All pairs started simultaneously on pinned CPUs of one NUMA node under
`MemoryMax=16G` (1 CPU: CPUs 18 vs 20 on Node 1; 8 threads: even vs odd CPUs
`0..15` on Node 0; `/proc/<pid>/status` verified on every run), then repeated
with the CPU sets exchanged. Every run accepted with result lines identical to
`corpus/y1/mathlib.out` (0 diff lines).

| Mode & order | Base wall / read / check / CPU s / peak MiB | Head wall / read / check / CPU s / peak MiB | Multiple (wall / check / CPU) |
|---|---:|---:|---:|
| 1 CPU, Order A (18 vs 20) | 805.87 / 118.5 / 686.4 / 717.22 / 5,232 | 670.12 / 73.6 / 595.4 / 603.14 / 4,415 | 1.20× / 1.15× / 1.19× (−817 MiB) |
| 1 CPU, Order B (20 vs 18) | 733.87 / 99.8 / 633.1 / 687.75 / 5,238 | 614.37 / 63.5 / 549.3 / 580.89 / 4,382 | 1.19× / 1.15× / 1.18× (−856 MiB) |
| **1 CPU, Combined** | **1,539.7 / 218.3 / 1,319.5 / 1,405.0** | **1,284.5 / 137.1 / 1,144.7 / 1,184.0** | **1.20× / 1.15× / 1.19× (−837 MiB)** |
| 8 threads, Order A (even vs odd) | 220.31 / 58.4 / 160.9 / 824.56 / 5,560 | 164.87 / 35.7 / 127.8 / 658.21 / 5,373 | 1.34× / 1.26× / 1.25× (−187 MiB) |
| 8 threads, Order B (odd vs even) | 181.11 / 50.7 / 129.5 / 810.92 / 5,407 | 139.85 / 26.1 / 112.3 / 645.14 / 5,312 | 1.30× / 1.15× / 1.26× (−95 MiB) |
| **8 threads, Combined** | **401.4 / 109.1 / 290.4 / 1,635.5** | **304.7 / 61.8 / 240.1 / 1,303.3** | **1.32× / 1.21× / 1.25× (−141 MiB)** |

On Mathlib, the continuation now beats the base in **wall time, check time,
read time, CPU time, and peak RSS** on both 1 CPU and 8 threads (reversing the
earlier 8-thread check-phase slowdown and +3.0 GiB memory regression). On 1
CPU, `Subst.Traverse` steps fell 98.1% (3,034.7 M → 57.2 M) and intern probe
steps fell 98.1% (1,767.3 M → 33.0 M). The slowest single declaration in all of
Mathlib is `WeierstrassCurve.Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x._proof_1_8`
(1.9 s on 1 CPU vs 1.8 s base; 2.6 s / 1.8 s on 8 threads vs 2.3 s / 2.0 s
base). Against the original 10× challenge, the achieved multiple is **1.20×** on
1 CPU and **1.32×** on 8 threads.

### Seven smaller libraries, paired (`bin-z43` vs `bin-zk-final`)

Simultaneous pairs on pinned CPUs, both orders (1 CPU: CPUs 22 vs 24 on Node 1;
8 threads: even vs odd CPUs `0..15` on Node 0). Every one of the 28 runs
accepted with 0 diff lines against `corpus/y1/*.out`. Cells list `Order A / Order B`.

#### One processor (1 CPU)

| Library | Wall s, base → head (combined) | CPU s, base → head (combined) | Peak MiB, base → head (avg Δ) |
|---|---:|---:|---:|
| `init` | 64.1/49.0 → 50.7/42.6 (1.21×) | 51.1/46.6 → 43.8/39.5 (1.17×) | 422/421 → 354/356 (−67 MiB) |
| `std` | 94.4/69.3 → 85.3/67.7 (1.07×) | 70.4/66.2 → 69.6/63.6 (1.03×) | 610/614 → 619/616 (+6 MiB) |
| `cslib` | 295.3/246.2 → 263.3/205.3 (1.16×) | 266.9/242.8 → 226.0/201.9 (1.19×) | 2,063/2,068 → 1,814/1,765 (−276 MiB) |
| `cedar` | 99.9/97.9 → 105.0/94.2 (0.99×) | 93.9/91.7 → 98.8/92.9 (0.97×) | 864/862 → 910/896 (+40 MiB) |
| `con-leche` | 79.0/82.7 → 89.0/98.8 (0.86×) | 74.2/71.0 → 86.7/88.1 (0.83×) | 804/802 → 1,592/1,592 (+789 MiB) |
| `navier-stokes-euler` | 172.2/157.7 → 169.9/168.3 (0.98×) | 158.6/141.8 → 158.9/152.9 (0.96×) | 1,551/1,549 → 1,336/1,331 (−217 MiB) |
| `reachability` | 26.3/27.2 → 27.8/27.4 (0.97×) | 24.4/24.9 → 23.8/23.8 (1.03×) | 227/233 → 283/279 (+51 MiB) |

#### Eight threads (`DIESIS_JOBS=8`)

| Library | Wall s, base → head (combined) | CPU s, base → head (combined) | Peak MiB, base → head (avg Δ) |
|---|---:|---:|---:|
| `init` | 11.2/12.7 → 11.4/12.3 (1.01×) | 48.7/48.4 → 52.5/54.0 (0.91×) | 589/560 → 721/698 (+135 MiB) |
| `std` | 16.1/17.5 → 15.4/16.9 (1.04×) | 69.3/73.1 → 73.2/74.1 (0.97×) | 931/867 → 1,042/1,031 (+137 MiB) |
| `cslib` | 67.5/72.9 → 49.4/51.0 (1.40×) | 293.6/297.9 → 229.8/233.3 (1.28×) | 2,135/2,305 → 2,406/2,374 (+170 MiB) |
| `cedar` | 24.0/31.7 → 26.0/29.1 (1.01×) | 98.5/103.5 → 107.3/107.7 (0.94×) | 1,288/1,253 → 1,280/1,374 (+57 MiB) |
| `con-leche` | 23.1/25.7 → 25.6/33.7 (0.82×) | 83.3/84.4 → 107.7/106.8 (0.78×) | 1,261/1,233 → 2,110/2,185 (+900 MiB) |
| `navier-stokes-euler` | 44.1/51.0 → 43.4/50.3 (1.01×) | 187.9/192.2 → 180.7/182.0 (1.05×) | 1,688/1,712 → 1,729/1,785 (+57 MiB) |
| `reachability` | 16.9/18.2 → 15.0/16.3 (1.12×) | 31.2/32.0 → 26.3/27.6 (1.17×) | 407/398 → 471/498 (+82 MiB) |

Memory drops compared to `b282c01` are large across the board (`reachability`
8T `3,409 → 471–498 MiB`, 1T `1,477 → 279–283 MiB`; `con-leche` 8T
`3,372 → 2,110–2,185 MiB`, 1T `2,551 → 1,592 MiB`; Mathlib 8T
`8,557 → 5,312–5,373 MiB`, 1T `6,069 → 4,382–4,415 MiB`), and on 1 CPU Mathlib,
`init`, `cslib`, and `navier-stokes-euler` all peak **below** the base.
However, peak RSS still exceeds base on `con-leche` (+789 MiB 1T / +900 MiB 8T)
and by +57 to +170 MiB on the remaining smaller libraries on 8 threads: on
`con-leche`, `ConLeche.Cached.reduceNatI._mutual.eq_def` grows a single
declaration's `ValueStore` working set inside one open-binder check (live GC
heap at exit is lower than base — 608 vs 696 MB on 1T, 669 vs 979 MB on 8T —
but the transient single-declaration peak sets Linux `VmHWM`), and on 8 threads
eight concurrent worker `ValueStore` working sets plus Server GC heap segments
add ~60–170 MiB on small exports whose loaded `ExprArena` is small.

### Full 714,716-declaration Mathlib >2× slow-declaration audit

Ran `bin-zk-audit` (`SlowDeclarationReporter` capacity raised to 1,000,000,
`DIESIS_SLOW=100`, 8 threads simultaneous on Node 0) comparing `VC=1 IL=0`
against `VC=0 IL=1` across all 714,716 declarations:

- Overall: value kernel `159.64 s wall / 633.26 s CPU / 5,386 MiB` (470
  declarations ≥ 100 ms) vs classic `218.65 s wall / 820.82 s CPU / 6,557 MiB`
  (603 declarations ≥ 100 ms).
- `CategoryTheory.Limits.colimitLimitToLimitColimit_surjective`: **35.8 s →
  0.7 s** (1.17 M steps vs 0.85 M classic).
- Remaining declarations ≥ 250 ms taking >2× classic: 73 total, of which the
  vast majority are short inductive admissions (handled by classic `TypeChecker`)
  or tiny declarations (112–6,000 steps) caught in a Server GC pause / core
  preemption. Only 5 genuine >200k-step value-kernel declarations exceeded 2×
  classic, all under 1.5 s: `goCache_Inv_of_Inv._mutual` (1.5 s vs 0.6 s, fewer
  steps: 1.96 M vs 2.68 M), `exists_etale_completeOrthogonalIdempotents...`
  (1.2 s vs 0.2 s, fewer steps: 0.74 M vs 1.16 M), `blastAdd.go_denote_eq._unary`
  (0.8 s vs 0.1 s, fewer steps: 0.44 M vs 0.76 M),
  `exists_etale_isIdempotentElem...` (0.8 s vs 0.2 s, fewer steps: 0.74 M vs
  0.82 M), and `colimitLimitToLimitColimit_surjective` (0.7 s vs 0.1 s).

### Dropped experiments (continuation pass)

1. **`DIESIS_STRICT_SAME_HEAD=1` (dropping `NeuProj`/`Recursor` from
   `SameDefinitionApplied`)**: `con-leche` regressed from 35.2 s to 43.2 s on
   1 CPU and `colimitLimitToLimitColimit_surjective` was unchanged. Dropped.
2. **Call-by-need `ValKind.Thunk` (deferred argument evaluation)**: broke
   value-identity sharing across repeated references to the same argument;
   `Init` regressed 1.77× (`35.7 → 63.3 s` CPU), `con-leche` doubled fuel
   (`5.32 M → 11.32 M`), and `reachability` RSS grew (`1,344 → 1,677 MiB`).
   Dropped.
3. **`DIESIS_EARLY_ARGUMENT_STEPS=0` on `con-leche`**: left `reduceNatI` at
   40.8 s / 45.4 M fuel / 2,845 MiB, proving early argument comparison was not
   the cause. Kept default enabled.
4. **Asymmetric and unconditional closed `Bool` offload (`zk-e1`/`zk-e8`)**:
   checking only `s = Bool.true` missed Lean's `of_decide_eq_true` orientation
   (`t = Bool.true`, leaving `reachability` at 1,629 MiB 1T / 3,827 MiB 8T);
   offloading unconditionally (including `Bool.false` and small closed `Bool`
   terms) caused 4× allocation churn (`Init` 1T `40.8 → 54.1 s` CPU,
   `0.6 → 2.3 GB` allocated; `con-leche` 8T `107 → 124 s`, `4.0 → 8.5 GB`
   allocated). Replaced by symmetric `Bool.true`-only offload triggered only
   when an in-progress closed `Bool.true` reduction hits `SessionValueBudget`
   (`reachability` dropped to 279–283 MiB 1T / 471–498 MiB 8T with `Init` back
   at 0.4 GB allocated).
5. **Shrinking `DIESIS_RUN_TERMS` to 64k with LOH-sized `trimCap` targets**:
   increased `Init` 1T heap fragmentation from `16.6 → 184.9 MB` (`465 → 529
   MiB` peak RSS) until growable pool initial/trimmed capacities were moved
   below the 85 KiB LOH threshold with `CompactOnce` (`Init` 1T dropped to
   `0.8 MB` fragmentation and `354–356 MiB` peak; 8T dropped from `185.2 →
   0.1 MB` fragmentation).

### Fresh profile of the final head (`bin-zk-head` on `s-ml100k`, CPU 2, Node 0)

Sampled thread-time trace: reader 12.3 s of 99.0 s total (12.5%); checking
self-time top frames: `EvalAppMulti` 10.35%, `EvalApp` 10.25%, `InferApp`
8.97%, `EvalCompound` 4.98%, `Infer` 4.07%, `MatchesValRev` 3.81%, `MkAppFlat`
3.70%, `TryLookupCachedInfer` 3.29%, `EvalRev` 3.06%, `InternSimple` 2.91%,
`EvalRevAppMulti` 2.87%, `ApplySpineFromPool` 2.03%, `EvalConstLevelList`
1.72%, `EnvFrame` 1.64%, `IsDefEqBody` 1.53%, `EnvsAgreeOnSupport` 1.48%,
`TrimEnvWide` 1.46%, `Subst.TraverseCore` 1.14% (down from 23.8% at base),
`InstForall` 1.10%, `PutEvalOpen` 1.05%, `IsDefEq` 0.87%, `TrimEnvByMask`
0.83%, `EnvFrameSparse` 0.50%. About 58% of checking self-time is now
DRAM-latency-bound value-spine construction and interning across the 2.2 GiB
loaded `ExprArena` and `ValueStore`. Reaching 3×–10× end to end requires a
compact binary / lazy-body input representation (removing eager 107 M-node
NDJSON loading) and eliminating redundant argument evaluation for non-dependent
binders in `InferApp` plus compact 16-byte arena nodes with topological LIFO
checking order for L3 locality.

### Verification (continuation pass)

- `dotnet build -c Release -warnaserror -p:UseSharedCompilation=false -nodeReuse:false -m:1`:
  0 warnings, 0 errors.
- `dotnet test -c Release --no-build`: **1,634 / 1,634** passed across both
  kernels; `DIESIS_DIFFERENTIAL_SCALE=20` across two independent seeds (default
  seed + `0xDEADBEEF12345678`): **28 / 28** passed (14 classic + 14 value);
  `scripts/check-no-suppressions.ps1`: 0 warning suppressions.
- Scratch fault injection: **13 / 13** injected faults (all 5 dense metadata /
  `InferProj` visibility gates, `_declEpoch` negative-DefEq isolation, `!ok`
  refused-declaration session reset, `ExprArena.Epoch` rollback, `Env.Withdrawals`
  cross-round reset, `InferOnly` cache separation, `_notProofSlots` visibility
  gate, `UParamSetIsSubset` guard, and `BuiltinsMaskAsOf`) each failed its
  targeted unit test.
- Four-way matrix (`VC={0,1} × IL={0,1}`): all 4 combinations accepted `Init`
  with 0 semantic diffs against `corpus/y1/init.out`; on Arena 269, `VC=0 IL=0`
  timed out on `perf/loop-unfolded-once` (leading to `7feed2d` defaulting the
  classic kernel to `IL=1`).
- Arena 269 on 1 thread (`zk-final-1t`, 900 s): **269 / 269** identical
  statuses (`{'correct': 238, 'either': 28, 'error': 2}`) and **0 semantic
  output diffs** against `y1`.
- Arena 269 on 4 threads (`zk-final-4t`, `DIESIS_JOBS=4`, 900 s): identical
  Arena score (`{'correct': 238, 'either': 28, 'error': 2}`, with the two
  non-terminating `eta-struct-major-*` corner cases hitting the 900 s runner
  timeout, one at exit 124 and one at exit 137 after `timeout -k 10`) and
  **0 semantic output diffs** against `y1` across all 269 files (after the
  parallel-to-single-thread retry banner on rejected files).
- Parallel determinism: 3 consecutive 8-thread runs on `Init` all produced
  outputs identical to `y1/init.out`; rejected and declined files produced
  identical exit codes and semantic reports on 1 thread and 8 threads.
- Manifest & CLI gate parity: `Init` manifests written by the classic kernel
  (`VC=0`) and the value kernel (`VC=1`) are byte-for-byte identical
  (`3,923,026` bytes, SHA-256 `7c7b4d453e7e7a5a57768d64fac7715ed98110da609b85f27127a18e93b30b1f`),
  and `--manifest --manifest-sha256 --all-theorems` round-trips cleanly.
- `s-ml100k` paired sanity check (`bin-z43` vs `bin-zk-head`, both orders):
  1 CPU `91.0/93.2 → 73.1/80.6 s` wall (**1.20×**), `89.5/89.0 → 72.9/77.7 s`
  CPU (**1.19×**), peak `738/737 → 697/698 MiB` (**−40 MiB**, vs 860 MiB on
  `b282c01`); 8 threads `28.4/26.2 → 22.0/21.9 s` wall (**1.24×**),
  `98.5/100.7 → 79.9/80.0 s` CPU (**1.25×**), peak `1,098/1,090 → 1,149/1,213 MiB`
  (vs `1,612/1,645 MiB` on `b282c01`).
- CLI ceilings & switches on `Init`: `DIESIS_WORK=100` and `DIESIS_FUEL=100`
  both decline cleanly (`exit 2`); `DIESIS_MEMORY_LIMIT_BYTES` exits `75`
  cleanly; `DIESIS_RUN_TERMS=0`, `DIESIS_PROOF_ARGUMENTS=0`, and
  `DIESIS_EARLY_ARGUMENT_STEPS=0` all accept with 0 diffs against `y1/init.out`.
- `DIESIS_CROSSCHECK=1`: clean-finishing prefixes agreed on **1,342 / 1,342**
  constants on `Init` (`DIESIS_LIMIT=1150`, 0 differed, 0 budget) and **325 /
  325** constants on `s-ml100k` (`DIESIS_LIMIT=250`, 0 differed, 0 budget). Full
  library runs checked all 57,938 declarations of `Init` and 97,877 of
  `s-ml100k` with 0 failures; `RefChecker` agreed on 1,421 constants of `Init`
  and 406 of `s-ml100k` with 0 disagreements before `RefChecker`'s un-memoized
  evaluator hit OOM at 11.0–11.9 GB on `Lean.Omega.IntList.dot_mod_gcd_left`
  (2.47 B naive steps) and `_private.Init.Prelude.0.isValidChar_UInt32`
  (308.7 M naive steps) — confirmed to occur identically under `IL=1`.
- All 8 libraries accepted with 0 diff lines against `corpus/y1/*.out` on both
  1 CPU and 8 threads (both paired orders, 32 runs total).

## 14 December 2026 — round 3: direct routing, fault audit, memory/con-leche fixes, and syntactic closed-Bool dispatch

Continuation on branch `t3/bc0c12e1` on top of `c82215d` (five code/test commits
`6688366`, `7cd4063`, `d34c814`, `e90dd02`, `372938c` plus this docs commit).

### Structural changes

1. **Closed ground reductions (`6688366`, `372938c`).** Removed the store-size /
   `SessionValueBudget`-triggered classic offload (`TryDefEqBoolTrue` /
   `ClosedBoolOffload`). Added in-kernel 2-space copying scratch compaction
   (`ReduceClosedInScratch`, `CopyClosedValue`, `ResetForCompaction`, `_scratchGen`
   cascade suppression, separate `compactAtVal`/`compactAtPool` thresholds) for
   general closed reductions. Benchmarking pure call-by-value `ValueStore`
   compaction on `good/perf/magma-list-deep-n36` (`103.9 s / 1,027 MiB` vs
   `10.88 s / 145 MiB` on `WhnfMachine`) and `reachability` (`45.4 s / 1,357 MiB`
   1T, `50.0 s / 1,814 MiB` 8T vs `25.8 s / 228 MiB` 1T, `31.0 s / 407 MiB` 8T
   at base) established a principled call-by-value vs call-by-name gap (eagerly
   building discarded proof/type/instance arguments such as `Nat.mod_lt` in
   `Fin.mk` and appending ephemeral spines to permanent arrays). Commit
   `372938c` therefore routes closed ground Boolean comparisons (`t = Bool.true` /
   `Bool.false`, either orientation, after 0-step syntactic and 1-step `NatOp`
   checks) to `TypeChecker.TryWhnfClosedIsConst` based purely on the syntactic
   shape of the pair — never on store fill, `SessionValueBudget`, thread count,
   or declaration order — with `_classicDepth`, `_visibleBelow`, and `ExprArena`
   rollback preserved, and both paths (`UseClosedBoolMachine = true` and `false`)
   exercised by `Closed_bool_true_reflection_rolls_back_scratch_and_honors_ceilings`.
2. **Wide-binder `con-leche` & 8-thread small-library memory (`7cd4063`).**
   Replaced eager `TrimEnvWide` on Tier-2 open probes with lazy
   `EnvsAgreeOnWideSupport` on hits, added multi-binder `Lam` telescope peeling
   in `IsDefEqLam`, skipped `Eval(val)` for unused `LetE` bindings, grew open
   exact tables at 70% load, compacted LOH in `ResetSession` when a declaration
   spike drops `>= 32 MiB` (declaration boundaries only; `compactNow: false` /
   `ResetForCompaction()` on scratch pools), shrank parallel decode chunks to
   256 KiB (`workerCount + 2` in flight, `DecodedChunk(8192)`), and aligned
   worker `ValueSessionBudget = ForkRunTerms / 8`.
3. **Direct term entry points & verifiable dual-kernel test routing (`d34c814`).**
   Added `ValueChecker.Direct.cs` (`DirectWhnf`, `DirectInfer`, `DirectIsDefEq`,
   `ReadbackVal`) and routed public `TypeChecker.Whnf`/`Infer`/`IsDefEq` through
   it when `UseValueChecker` is enabled (guarding classic internals with
   `_classicDepth`). Added `ValueKernelClassGuard` on all 27 dual-kernel test
   classes (56 subclasses after `ValueCheckerSoundnessGuardTests`) asserting
   `ValueCheckerOperations > 0` on every value-kernel subclass and `0` on every
   classic subclass.
4. **Systematic soundness fault audit & differential generator (`e90dd02`, `372938c`).**
   Added `ValueCheckerSoundnessGuardTests` (30 tests across both kernels) and
   extended `DifferentialTerms` (`One2`/`un2`, `UTag`/`UFn`/`UDef`/`UBox` in
   `RulePair` and `PlanDecl`). Verified **70 / 70** non-redundant injected
   faults caught in scratch copies (including both `LevelsEquiv` and
   `IsDefEqUnitLike` caught by both directed tests and `RandomizedDifferentialTests`
   at scale 1 and scale 20), plus **13 / 13** Round-2 visibility/session/withdrawal
   faults.

### Paired measurements against base `bin-z43` (`372938c` published as `bin-zk-r3v2`)

All 32 paired runs pinned with `taskset -c` and `numactl --membind`, confirmed
from `/proc/<pid>/status`, under `MemoryMax=16G`, both CPU orders. Every run
exited 0 and matched `corpus/y1/*.out` (`y1:OK/OK`).

#### All of Mathlib (`mathlib.ndjson`, 714,712 checked, 4 assumed, 0 failed)

| Shape & order | CPUs (base / head) | Wall s, base → head | Wall × | CPU s, base → head | CPU × | Peak MiB, base → head | Δ Peak |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 CPU, Order A | 18 / 20 | 1,053.3 → 880.0 | 1.20× | 774.7 → 635.5 | 1.22× | 5,231 → 4,445 | −787 MiB |
| 1 CPU, Order B | 20 / 18 | 883.0 → 804.3 | 1.10× | 727.6 → 627.3 | 1.16× | 5,238 → 4,458 | −780 MiB |
| 8 threads, Order A | even / odd (node 0) | 374.9 → 270.5 | 1.39× | 902.7 → 711.9 | 1.27× | 5,559 → 5,682 | +124 MiB |
| 8 threads, Order B | odd / even (node 0) | 339.4 → 296.8 | 1.14× | 904.7 → 703.9 | 1.29× | 5,542 → 5,368 | −174 MiB |

Combined Mathlib averages across both orders:
- **1 CPU**: **1.15× wall**, **1.19× CPU**, **−783 MiB peak** (`5,235 → 4,452 MiB`).
- **8 threads**: **1.26× wall**, **1.28× CPU**, **−25 MiB peak** (`5,551 → 5,525 MiB`).

#### Seven smaller libraries, paired (both orders, 1 CPU on node 1 CPUs 22/24; 8 threads on node 0 even/odd)

| Library | Shape | Order | Wall s, base → head | Wall × | CPU s, base → head | CPU × | Peak MiB, base → head | Δ Peak |
|---|---|---|---:|---:|---:|---:|---:|---:|
| `init` | 1 CPU | A | 58.7 → 79.0 | 0.74× | 49.4 → 48.5 | 1.02× | 422 → 347 | −75 MiB |
| `init` | 1 CPU | B | 70.4 → 59.5 | 1.18× | 50.8 → 43.3 | 1.17× | 422 → 346 | −76 MiB |
| `std` | 1 CPU | A | 98.6 → 100.4 | 0.98× | 69.4 → 71.2 | 0.98× | 615 → 524 | −91 MiB |
| `std` | 1 CPU | B | 84.4 → 93.4 | 0.90× | 67.4 → 66.1 | 1.02× | 611 → 523 | −88 MiB |
| `cslib` | 1 CPU | A | 404.5 → 364.7 | 1.11× | 279.4 → 235.8 | 1.19× | 2,069 → 1,769 | −300 MiB |
| `cslib` | 1 CPU | B | 397.9 → 270.3 | 1.47× | 259.4 → 217.7 | 1.19× | 2,069 → 1,750 | −319 MiB |
| `cedar` | 1 CPU | A | 156.7 → 143.3 | 1.09× | 94.5 → 98.3 | 0.96× | 856 → 834 | −22 MiB |
| `cedar` | 1 CPU | B | 126.1 → 118.3 | 1.07× | 92.0 → 101.3 | 0.91× | 854 → 832 | −22 MiB |
| `con-leche` | 1 CPU | A | 133.4 → 147.7 | 0.90× | 85.6 → 90.8 | 0.94× | 807 → 1,169 | +362 MiB |
| `con-leche` | 1 CPU | B | 106.7 → 108.2 | 0.99× | 80.7 → 92.8 | 0.87× | 804 → 1,168 | +364 MiB |
| `navier-stokes-euler` | 1 CPU | A | 221.4 → 236.5 | 0.94× | 157.1 → 159.1 | 0.99× | 1,550 → 1,191 | −359 MiB |
| `navier-stokes-euler` | 1 CPU | B | 199.4 → 202.0 | 0.99× | 158.4 → 161.6 | 0.98× | 1,549 → 1,188 | −361 MiB |
| `reachability` | 1 CPU | A | 45.6 → 31.2 | 1.46× | 25.8 → 24.7 | 1.04× | 228 → 292 | +64 MiB |
| `reachability` | 1 CPU | B | 29.9 → 31.7 | 0.94× | 25.6 → 25.7 | 1.00× | 228 → 292 | +64 MiB |
| `init` | 8 threads | A | 29.1 → 25.5 | 1.14× | 50.4 → 55.4 | 0.91× | 567 → 554 | −13 MiB |
| `init` | 8 threads | B | 18.0 → 18.8 | 0.96× | 52.6 → 52.1 | 1.01× | 563 → 588 | +24 MiB |
| `std` | 8 threads | A | 36.9 → 38.3 | 0.96× | 79.6 → 82.0 | 0.97× | 826 → 898 | +72 MiB |
| `std` | 8 threads | B | 25.9 → 26.3 | 0.98× | 78.2 → 78.6 | 0.99× | 898 → 867 | −30 MiB |
| `cslib` | 8 threads | A | 132.3 → 93.7 | 1.41× | 314.9 → 252.2 | 1.25× | 2,115 → 2,500 | +385 MiB |
| `cslib` | 8 threads | B | 91.0 → 71.7 | 1.27× | 311.3 → 249.6 | 1.25× | 2,284 → 2,614 | +330 MiB |
| `cedar` | 8 threads | A | 38.5 → 43.5 | 0.88× | 107.1 → 111.4 | 0.96× | 1,252 → 1,331 | +79 MiB |
| `cedar` | 8 threads | B | 34.6 → 36.2 | 0.95× | 110.8 → 113.8 | 0.97× | 1,282 → 1,322 | +40 MiB |
| `con-leche` | 8 threads | A | 36.4 → 42.5 | 0.86× | 89.0 → 111.7 | 0.80× | 1,203 → 1,852 | +649 MiB |
| `con-leche` | 8 threads | B | 35.4 → 39.4 | 0.90× | 87.2 → 108.8 | 0.80× | 1,224 → 1,959 | +735 MiB |
| `navier-stokes-euler` | 8 threads | A | 87.7 → 82.4 | 1.06× | 206.1 → 206.0 | 1.00× | 1,679 → 1,657 | −21 MiB |
| `navier-stokes-euler` | 8 threads | B | 81.1 → 80.8 | 1.00× | 204.8 → 195.9 | 1.05× | 1,716 → 1,732 | +16 MiB |
| `reachability` | 8 threads | A | 18.2 → 20.3 | 0.90× | 31.0 → 31.5 | 0.98× | 407 → 457 | +50 MiB |
| `reachability` | 8 threads | B | 18.3 → 18.8 | 0.97× | 31.9 → 30.3 | 1.05× | 376 → 455 | +79 MiB |

Residual memory notes: `init`, `std`, and `navier-stokes-euler` are now at or
below base peak on both 1T and 8T (within run-to-run spread); `cedar` and
`reachability` are `+40..+79 MiB` on 8T (fixed per-worker `ValueStore` direct-mapped
tables `8 × ~2.8 MiB` plus active session allocations); `con-leche` dropped from
`+791 MiB` (1T) / `+830 MiB` (8T) on `c82215d` (and `+1,747 / +2,165 MiB` on
`b282c01`) to `+363 MiB` (1T) / `+692 MiB` (8T), with the remaining spike
concentrated inside `ConLeche.Cached.reduceNatI._mutual.eq_def` (declaration
10,790, a single mutual-recursion proof with >31 binders that grows the live
`ValueStore` DAG to ~369 MB before `ResetSession` reclaims it).

### Dropped experiments (round 3)

1. **Growable `Hash2(expr, subId)` open exact tables + shrinking `trimCap` to `baseCap` (`bin-zk-i4a`)**:
   `con-leche` allocations jumped `3.9 GB → 8.9 GB`, live heap `601 MB → 984 MB`,
   peak RSS `1,661 → 1,858 MiB` while `reduceNatI._mutual.eq_def` steps barely
   moved (`22.0M → 21.2M`). Dropped in favor of lazy `EnvsAgreeOnWideSupport` +
   `trimCap = baseCap * 2` (`7cd4063`).
2. **`cacheShift: 1` on parallel worker `ValueStore`s (`bin-zk-i4d`)**: saved only
   ~11 MiB on 8T small libraries while regressing `con-leche 8T`
   `reduceNatI._mutual.eq_def` from `23.0M → 32.8M` steps (`10.5 s → 19.7 s`)
   and slowing `init`/`std`/`cedar` 8T CPU. Reverted to `cacheShift: 0`.
3. **Capping `_evalOpenExactSlots` and `_inferCheckOpenExactSlots` at `262,144` slots (`bin-zk-i4c`)**:
   caused exponential DAG thrashing (>6 min hang on `con-leche` decl 10,790).
   Reverted (kept growable at 70% load).
4. **Telescope-peeling `IsDefEqForall` (`zk-defeq.bak`)**: slowed `con-leche` CPU
   `82.5 s → 84.0 s` and failed `con-leche` decl 15,949
   (`divModCertStmts_wscopedB._proof_1_10`) under carried sessions. Dropped;
   kept only `IsDefEqLam` telescope peeling (`−5.2 s` CPU on `con-leche`).
5. **`EvalForWhnf` lazy non-recursive recursor reduction inside `ApplyMany`**:
   saved 0 steps on `con-leche` (`23,013,309 → 23,013,309`) and regressed
   `reachability 1T` (`39.1 s → 43.6 s`, `494 → 546 MiB`). Reverted.
6. **Pure CBV 2-space scratch compaction for closed `Bool` reflection without Krivine dispatch (`6688366` + `_scratchGen`)**:
   fixed `ite-taken-branch-bad` (`8.15 s`) and `ite-taken-branch` (`22.64 s`),
   but left `good/perf/magma-list-deep-n36` at `103.9 s / 1,027 MiB` (vs
   `13.5 s / 157 MiB` with syntactic closed-`Bool` Krivine dispatch) and
   `reachability` at `45.4 s / 1,357 MiB` 1T and `36.0 s / 1,814 MiB` 8T (vs
   `29.0 s / 288 MiB` 1T and `21.4 s / 464 MiB` 8T). Kept 2-space compaction
   for general closed reductions and added purely syntactic closed-`Bool`
   Krivine dispatch (`372938c`).

### Verification (round 3)

- `dotnet build -c Release -warnaserror -p:UseSharedCompilation=false -nodeReuse:false -m:1`:
  0 warnings, 0 errors.
- `dotnet test -c Release --no-build`: **1,669 / 1,669** passed across both
  kernels (56 dual-kernel subclasses guarded by `ValueKernelClassGuard`);
  `DIESIS_DIFFERENTIAL_SCALE=20`: **14 / 14** passed; `scripts/check-no-suppressions.ps1`:
  0 warning suppressions.
- Scratch fault injection: **70 / 70** non-redundant injected faults caught
  across `ValueChecker.{DefEq,Infer,Whnf,Direct,Eval,cs}` and `TypeChecker.TryWhnfClosedIsConst`
  (plus **13 / 13** Round-2 visibility/session/withdrawal faults = 83 total).
- Arena 269 on 1 thread (`zk-r3v2-1t`, 900 s): **269 / 269** identical statuses
  (`{'correct': 238, 'either': 28, 'error': 2}`) and **0 semantic output diffs**
  against `y1`.
- Arena 269 on 4 threads (`zk-r3v2-4t`, `DIESIS_JOBS=4`, 900 s): **269 / 269**
  identical statuses (`{'correct': 238, 'either': 28, 'error': 2}`) and **0
  semantic output diffs** against `y1` (excluding the 1-line `exporter` retry
  header on the 113 rejected files re-run on 1 thread).
- All 8 libraries accepted with 0 diff lines against `corpus/y1/*.out` on both
  1 CPU and 8 threads (both paired orders, 32 pairs = 64 runs total).

## 14 December 2026 — open terms and the cost of constructing values

I started at `9b0151f`. All the trials here use the original NDJSON input,
without a preprocessed export or a result cache. Times include reading. Each
comparison starts two processes together on the same NUMA node, then swaps
their CPU sets. The runner uses `taskset` before starting .NET, records
`Cpus_allowed_list` from the process that execs .NET and binds memory to
the node. Each run has a 16 GiB cgroup ceiling. Tables give **wall seconds /
user plus system seconds / peak RSS MiB**. Multiples divide sums over both
orders. Other workloads on this host were substantial. Small wall differences
often changed direction on swapping processors.

### Direct calls on open terms

On the unmodified value kernel, weak-head reduction of a let with free variable
7 as its body threw `Cannot evaluate expression kind FVar`. Weak-head reduction
of an application of free variable 7 to free variable 0x80000007 returned a
different term because both keys had been formed by setting bit 31. The
corresponding two classic tests passed. These are direct API cases with open
terms. Exported declarations may not contain free variables.

The fix preserves the full index in the local table and dispatches a free
variable reached after zeta like one reached at the root. Init on CPUs 37/38
and swapped, against `9b0151f`, took 57.50 / 44.64 / 348.8 → 67.04 / 45.04 /
347.3 and 60.93 / 43.92 / 346.1 → 61.60 / 48.15 / 345.6. Both runs checked
57,938 definitions, theorems, opaques and quotient constants and assumed
four axioms. This change is for correctness. Its pair was slower (0.92× wall,
0.95× CPU).

### Where applications cost time

A sampled-thread-time trace of the first 100,000 Mathlib declarations on
CPU 16 attributed 12.6% of main-thread sample time to reading. Among checking
samples, self time was 9.67% in `EvalAppMulti`, 9.63% in `EvalApp`, 9.50%
in `InferApp`, 4.97% in `EvalCompound`, 3.66% in `MatchesValRev`, 3.55% in
`MkAppFlat`, 3.52% in `Infer` and 1.31% in `Subst.TraverseCore`. Sampling
attributes inlined work to its caller. It cannot establish how much of that
time is spent waiting on memory.

A separate counter build counted 39.50 million open evaluation probes and
27.78 million open checked-inference probes. The single candidate for the
expression and substitution held 8.35 of 9.40 million exact evaluation hits
and 3.81 of 3.89 million exact inference hits. There were 14.66 million
prefix probes in 6.04 million application inferences. There were also 29.88
million constant visits in `Eval` and 34.07 million calls to `InternSimple`.
The two application-inference paths already check whether the result
depends on the argument before evaluating it.

### Smaller generated code for application evaluation

I removed three `AggressiveInlining` attributes, on `Eval`, `MkApp1` and
`MkApp2`. All three contain substantial dispatch or probing loops. Under
the .NET 11 JIT, `EvalAppMulti` went from 17,389 to 2,073 bytes of generated
code and `InferApp` from 10,974 to 6,595 (both Tier0-FullOpts, disassembly
during an Init prefix). The methods, cache paths, checks and evaluation
order are unchanged. On the 100k prefix the two binaries charged the same
45,001,861 fuel steps.

The following experiments were isolated against `9b0151f` on the 100k
prefix. Trials 1 through 6 changed only the aspect listed. The cells in
each order are the simultaneous pair. The smaller trial 3 is the change
kept here. Trial 5 is evaluated further below.

| Trial | Base A | Trial A | Base B | Trial B | Wall × / CPU × |
|---|---:|---:|---:|---:|---:|
| 1 | 106.51 / 91.68 / 675.3 | 106.53 / 91.84 / 678.4 | 116.19 / 91.26 / 676.9 | 114.89 / 88.28 / 679.1 | 1.006 / 1.016 |
| 2 | 111.04 / 91.70 / 677.4 | 108.76 / 93.39 / 674.0 | 105.46 / 93.65 / 678.9 | 105.25 / 92.79 / 670.4 | 1.012 / 0.996 |
| 3 | 130.90 / 89.74 / 677.9 | 109.53 / 85.57 / 676.8 | 121.35 / 88.86 / 682.1 | 136.72 / 85.78 / 673.0 | 1.024 / 1.042 |
| 4 | 105.30 / 91.18 / 676.6 | 110.72 / 89.51 / 672.5 | 135.07 / 89.45 / 676.8 | 113.33 / 89.36 / 670.8 | 1.073 / 1.010 |
| 5 | 109.05 / 89.17 / 678.2 | 107.97 / 86.77 / 672.3 | 130.07 / 87.87 / 673.4 | 140.72 / 86.50 / 682.7 | 0.962 / 1.022 |
| 6 | 105.04 / 88.18 / 684.4 | 101.75 / 87.63 / 678.7 | 100.44 / 90.58 / 679.7 | 100.00 / 84.90 / 675.2 | 1.018 / 1.036 |

1. Probe the open direct-mapped table by expression before the exact
   table (34/36). Little benefit, and the changed replacement pattern
   raised both peaks. Dropped.
2. Remove duplicate hashes from values, environments, level lists and
   substitutions (44/46). Lower peak with essentially flat CPU. Used
   later as part of a smaller intern table.
3. Let the JIT choose whether to inline the three methods (32/33).
4. Evaluate the body of an applied lambda with an empty captured
   environment directly over the supplied argument span using `EvalRev`
   (37/38). Only 1% CPU improvement, with a change from session-wide
   memoization to a local memo and different fuel counts. Dropped. The
   first Init pair for the free-variable fix overlapped the very end of
   order B on these processors.
5. Cache evaluated constants by syntax and substitution (34/36).
6. Extend trial 3 to more environment, fuel and memo routines (44/46).
   No improvement over trial 3 in the combined CPU ratio. Dropped.

### Cache the result of evaluating a constant

A direct-mapped cache of evaluated constants replaces the cache of
monomorphic names. On a hit it avoids both the level-list substitution
lookup and construction of the constant value. It saves 32 KiB of fixed
storage per ordinary worker. Trial 5 alone reduced CPU only modestly and
lost wall time. The paired comparison against the previous change on Init
(34/36) was 56.88 / 43.97 / 348.6 → 56.89 / 40.90 / 345.7 and 56.99 /
45.94 / 340.6 → 57.24 / 45.68 / 347.6, or 0.998× wall and 1.038× CPU.

On the first 250,000 Mathlib declarations (32/33), the open-term fix,
smaller machine code and new constant cache together took 317.91 / 220.70 /
1,770.6 against 373.23 / 233.16 / 1,767.1 and, swapped, 346.73 / 211.71 /
1,757.8 against 329.59 / 234.74 / 1,770.4. That is 1.057× wall and 1.082×
CPU over `9b0151f`. This comparison includes all three changes.

### Store the hash once and shrink the value slots

Removing hash fields from nodes reduces a value from 24 to 20 bytes and
an environment from 16 to 12. Removing the epoch from the value probe
table reduces a slot from 12 to 8 bytes. It also introduces an array clear
at session boundaries and scratch resets. The paired Init runs against
the previous change (34/36) took 63.19 / 48.05 / 340.6 → 55.26 / 43.61 /
341.1 and 59.11 / 44.18 / 347.7 → 59.58 / 43.59 / 339.6 (1.065× wall,
1.058× CPU).

Trial 8 includes the first four changes against `9b0151f` on CPUs 34/36.
Trial 9 combines just the fix, trial 3 and collecting the syntax spine
during the existing inference prefix probes. Trial 10 adds that same
collection to trial 8 and measures it directly against trial 8. Trials
9–10 used 37/38 under concurrent load. The marginal comparison lost
both wall and CPU time, so I dropped the one-pass collection. The input
is the 100k Mathlib prefix unless indicated.

| Trial | Base A | Trial A | Base B | Trial B | Wall × / CPU × |
|---|---:|---:|---:|---:|---:|
| v8 | 126.30 / 88.36 / 675.6 | 117.05 / 82.35 / 672.7 | 135.93 / 89.05 / 685.0 | 128.94 / 81.78 / 673.5 | 1.066 / 1.081 |
| v8:con-leche | 147.15 / 101.68 / 1174.0 | 134.19 / 89.90 / 1112.0 | 137.30 / 96.54 / 1167.6 | 131.55 / 91.20 / 1121.5 | 1.070 / 1.095 |
| v9 | 113.44 / 90.37 / 678.9 | 130.16 / 84.57 / 673.0 | 137.51 / 88.56 / 676.8 | 110.76 / 83.18 / 675.1 | 1.042 / 1.067 |
| v10 | 102.24 / 80.62 / 673.0 | 117.16 / 82.32 / 673.0 | 109.53 / 83.80 / 676.4 | 97.79 / 82.75 / 679.1 | 0.985 / 0.996 |

### Pack the overflow masks in completed term blocks

Across the two eight-thread Mathlib runs against `9b0151f`, trial 8 took
385.11 / 661.39 / 5,647.3 against 449.12 / 724.05 / 5,452.3, and 523.98 /
706.64 / 5,477.8 against 507.16 / 766.43 / 5,622.0. The CPU gain was
1.090× but peak RSS across the two orders rose 25.3 MiB. These runs used
the even and odd logical CPUs in 32–47, swapped. The second pair shared
some CPUs with build work.

A counting build on the 100k prefix found 6,811,859 nonzero words in
60,817,408 bytes of overflow arrays for 15,152,731 terms. That suggested
saving almost half the space with a bitmap and an offset per 32 nodes.
Only completed bulk blocks change format, only if the result is shorter.
The dense array becomes a spare for the next block. Nothing grows with
the number of workers here. On CPUs 16/52, paired against trial 8, the
100k runs took 121.43 / 78.19 / 679.1 → 122.45 / 78.24 / 649.2 and
125.15 / 77.55 / 669.6 → 115.58 / 77.00 / 649.3. That is 1.036× wall,
1.003× CPU. I kept the change for the reduction in memory.

While checking the reuse of completed blocks I found an existing failure
in the public bulk API. After an explicit rollback across a block boundary,
ordinary constructors could bring the current position back to that
boundary. A fast append then wrote to the detached array. Reading back
the term threw `NullReferenceException` on both `9b0151f` and trial 8.
The regression test now passes because the rollback clears the cached
bulk pointers. The exporter path never takes that explicit rollback.

### Where the remaining work went

The same sampled-thread-time profile on the 100k prefix, on CPU 49 with
the packed reader, put 12.2% of main-thread sample time in the reader.
Of the remaining samples, self time was 12.22% in `EvalApp`, 9.20% in
`InferApp`, 8.99% in `Eval`, 4.22% in `MkAppFlat`, 4.04% in
`MatchesValRev`, 4.03% in `Infer`, 3.59% in `TryLookupCachedInfer`,
3.13% in `EvalCompound`, 1.71% in `EvalAppMulti` and 1.44% in
`Subst.TraverseCore`. Inlining moved attribution between methods.

A counter build recorded the syntax roots at application evaluation
misses, multi-argument reverse evaluation and application inference.
It followed the complete syntax spine for the count even where inference
could stop at a cached prefix. Of 30.98 million visits to loaded roots,
only 4.42 million were distinct. The full spines contained 110.79 million
argument occurrences, including 60.66 million bound variables and
39.75 million applications. Of those root visits, 29.15 million had
a constant head. A simulated direct-mapped table indexed by the low 12
bits of the root id would have hit 20.99 million times, covering 73.59
million argument positions. With 14 bits that rose to 23.05 million hits
covering 80.68 million positions. These counts measure repeated syntax,
including visits with different substitutions. They cannot justify reuse
of any value or inference result.

### A cached Boolean still needs a comparison

A fault replacing the cached-normal-form check in `TryDefEqClosedBool`
with unconditional success escaped the original 1,669-test default
suite. The separate fault campaign caught it in two of fourteen
differential tests at scale 20. The new dual-kernel test declares a
closed Boolean definition and a predicate
`P : Bool → Prop`. Checking the identity lambda's domain compares the
definition with its actual constructor and caches that normal form.
Checking the body against the opposite constructor must then fail.
With the fault, both value-kernel instances incorrectly accepted the
theorem, one in each direction. Both classic instances still passed.
All four pass on the unmodified comparison. This is test coverage only.

### Does a decoded application cache pay?

I tried sharing decoded syntax spines between the two multi-argument
evaluation paths. This worker-local table used 4,096 entries holding the
expression id, arena epoch, head, start and the same 32 argument slots
as the existing stack buffer. Longer spines kept the full fallback.
The experiment cached bulk syntax only and copied the argument ids to
the stack before recursion could overwrite the slot. It saved no work
on value formation or checking. Against the packed version on the 100k
prefix (49/51) it took 126.46 / 80.00 / 659.6 against 110.04 / 76.20 /
645.9, then 105.86 / 80.58 / 653.9 against 114.89 / 78.61 / 649.2.
That is 0.968× wall and 0.964× CPU, with a higher peak in both orders.
Dropped.

### Full-library pairs

The production code in these pairs is `9864119`. I compiled the Release
core into a copy of the baseline CLI distribution. The subsequent changes
to the measured sources were comments, tests and documentation. The first
pair in each row comes from the separate baseline run on this host,
the old binary (code of `16235c9`) against the value binary (`9b0151f`).
The second pair is the same value binary against the new core. Each
cell gives wall seconds / CPU seconds / peak RSS MiB. A and B exchange
processors within each comparison. Multiples on A use **both** orders,
wall first and CPU second. The total over the old checker is the product
of the two measured ratios. It is an estimate across runs, since the
old and new binaries did not race each other directly.

For the first pair, Mathlib ran on 18/20, the smaller libraries on 17/19,
and eight-thread checks on evens/odds in 0–15. For the second pair,
Mathlib ran on 16/52, smaller libraries on 48/50 and eight-thread checks
on evens/odds in 32–47. Affinities were recorded in the process that
executes the runtime. CPU time includes system time. Large changes in
machine load make comparisons across pairs particularly unreliable.

#### One processor

| Library | Order | Old | Value vs old | Value vs new | New | New vs value × | New vs old × |
|---|---|---:|---:|---:|---:|---:|---:|
| mathlib | A | 1045.58 / 773.04 / 5228.9 | 885.64 / 643.82 / 4446.7 | 1022.20 / 671.93 / 4452.4 | 967.88 / 620.30 / 4216.8 | 1.094 / 1.078 | 1.309 / 1.292 |
| mathlib | B | 1084.72 / 780.57 / 5236.2 | 895.64 / 652.20 / 4460.8 | 1002.27 / 658.47 / 4459.8 | 882.05 / 613.67 / 4219.5 |  |  |
| init | A | 62.36 / 45.76 / 421.2 | 67.91 / 49.36 / 345.1 | 67.81 / 44.84 / 346.7 | 58.92 / 40.21 / 328.4 | 1.060 / 1.036 | 1.065 / 1.051 |
| init | B | 57.67 / 51.83 / 424.2 | 51.55 / 46.89 / 345.4 | 62.08 / 42.30 / 345.4 | 63.65 / 43.88 / 328.8 |  |  |
| std | A | 95.23 / 71.84 / 612.5 | 90.34 / 66.99 / 523.3 | 108.88 / 68.40 / 523.7 | 96.11 / 61.42 / 513.0 | 1.100 / 1.091 | 1.157 / 1.179 |
| std | B | 99.39 / 75.19 / 617.0 | 94.64 / 69.08 / 522.5 | 111.54 / 70.35 / 523.0 | 104.28 / 65.74 / 516.9 |  |  |
| cslib | A | 358.44 / 276.61 / 2065.6 | 316.19 / 229.21 / 1760.0 | 354.79 / 239.32 / 1755.8 | 337.50 / 225.39 / 1664.4 | 1.023 / 1.066 | 1.186 / 1.281 |
| cslib | B | 390.34 / 280.77 / 2065.9 | 330.23 / 234.50 / 1768.4 | 352.91 / 237.74 / 1755.7 | 353.97 / 222.25 / 1664.8 |  |  |
| cedar | A | 118.76 / 94.55 / 852.5 | 126.93 / 99.81 / 854.4 | 159.72 / 104.81 / 852.1 | 135.77 / 94.27 / 756.3 | 1.065 / 1.083 | 1.044 / 1.043 |
| cedar | B | 147.88 / 99.91 / 866.8 | 145.00 / 102.20 / 813.1 | 141.78 / 100.63 / 815.1 | 147.38 / 95.39 / 754.4 |  |  |
| con-leche | A | 96.36 / 78.25 / 804.3 | 117.60 / 92.11 / 1170.6 | 160.08 / 99.49 / 1158.2 | 135.22 / 91.42 / 1077.7 | 1.100 / 1.069 | 0.934 / 0.926 |
| con-leche | B | 131.73 / 86.92 / 812.0 | 150.81 / 98.65 / 1157.2 | 142.86 / 95.89 / 1171.5 | 140.26 / 91.30 / 1075.3 |  |  |
| navier-stokes-euler | A | 212.80 / 157.63 / 1550.3 | 229.04 / 160.61 / 1187.0 | 279.46 / 172.22 / 1190.3 | 246.50 / 156.28 / 1095.0 | 1.126 / 1.077 | 1.053 / 1.065 |
| navier-stokes-euler | B | 225.61 / 168.44 / 1556.2 | 239.64 / 169.19 / 1189.5 | 238.46 / 164.50 / 1189.8 | 213.63 / 156.39 / 1097.8 |  |  |
| reachability | A | 32.37 / 26.29 / 228.9 | 29.08 / 22.99 / 291.3 | 35.16 / 24.18 / 291.3 | 40.59 / 26.17 / 292.1 | 1.077 / 1.025 | 1.211 / 1.155 |
| reachability | B | 37.22 / 26.31 / 228.2 | 32.77 / 23.72 / 291.3 | 43.48 / 26.85 / 286.3 | 32.46 / 23.60 / 293.7 |  |  |

#### Eight threads

| Library | Order | Old | Value vs old | Value vs new | New | New vs value × | New vs old × |
|---|---|---:|---:|---:|---:|---:|---:|
| mathlib | A | 335.93 / 897.56 / 5585.6 | 253.21 / 720.91 / 5293.7 | 310.86 / 740.22 / 5646.8 | 287.60 / 692.70 / 5343.5 | 1.048 / 1.075 | 1.359 / 1.349 |
| mathlib | B | 240.27 / 890.50 / 5648.2 | 190.83 / 703.10 / 5557.9 | 239.93 / 721.21 / 5627.3 | 238.17 / 667.36 / 5135.6 |  |  |
| init | A | 14.69 / 49.20 / 561.1 | 15.65 / 61.07 / 575.2 | 21.43 / 50.91 / 561.2 | 19.15 / 51.13 / 514.9 | 1.014 / 1.073 | 0.842 / 0.941 |
| init | B | 17.38 / 45.75 / 562.5 | 22.99 / 47.24 / 627.6 | 25.14 / 53.33 / 573.0 | 26.77 / 46.03 / 503.4 |  |  |
| std | A | 23.29 / 79.66 / 888.4 | 20.99 / 83.68 / 894.7 | 33.66 / 80.74 / 913.5 | 30.43 / 73.24 / 847.5 | 1.064 / 1.132 | 1.046 / 1.092 |
| std | B | 29.17 / 69.96 / 917.5 | 32.38 / 71.33 / 932.7 | 34.81 / 81.97 / 862.6 | 33.90 / 70.55 / 824.7 |  |  |
| cslib | A | 82.42 / 294.72 / 2318.1 | 66.78 / 247.88 / 2558.7 | 103.91 / 255.80 / 2424.1 | 90.73 / 241.09 / 2238.8 | 1.042 / 1.042 | 1.326 / 1.280 |
| cslib | B | 78.26 / 304.67 / 2290.5 | 59.52 / 240.14 / 2487.8 | 88.91 / 247.04 / 2539.9 | 94.32 / 241.41 / 2283.5 |  |  |
| cedar | A | 53.12 / 92.74 / 1254.5 | 40.23 / 107.41 / 1347.0 | 63.68 / 124.07 / 1298.9 | 63.65 / 113.16 / 1320.0 | 1.020 / 1.091 | 1.262 / 0.992 |
| cedar | B | 33.04 / 109.09 / 1306.4 | 29.38 / 114.54 / 1348.5 | 43.52 / 113.09 / 1408.5 | 41.47 / 104.25 / 1319.5 |  |  |
| con-leche | A | 41.39 / 79.72 / 1227.6 | 61.12 / 103.81 / 2046.8 | 62.21 / 114.73 / 2052.2 | 56.90 / 104.55 / 1972.9 | 1.048 / 1.090 | 0.762 / 0.859 |
| con-leche | B | 32.06 / 85.64 / 1246.0 | 39.93 / 105.95 / 1991.6 | 45.23 / 114.13 / 1994.6 | 45.64 / 105.49 / 1793.3 |  |  |
| navier-stokes-euler | A | 99.71 / 189.40 / 1705.3 | 95.94 / 189.81 / 1670.9 | 131.19 / 203.49 / 1626.7 | 108.94 / 187.70 / 1557.4 | 1.107 / 1.084 | 1.147 / 1.111 |
| navier-stokes-euler | B | 61.67 / 205.45 / 1674.0 | 59.90 / 195.36 / 1622.4 | 78.56 / 201.13 / 1627.7 | 80.51 / 185.66 / 1505.8 |  |  |
| reachability | A | 22.24 / 27.62 / 404.8 | 18.73 / 27.10 / 470.7 | 27.57 / 28.76 / 455.1 | 29.49 / 27.28 / 457.2 | 0.973 / 1.026 | 1.097 / 1.101 |
| reachability | B | 18.78 / 33.61 / 349.5 | 17.66 / 29.96 / 449.0 | 20.51 / 32.28 / 439.3 | 19.93 / 32.20 / 440.7 |  |  |

#### Memory and variation across orders

Maximum RSS across the libraries fell by 240.3 MiB on one processor
and 303.3 MiB at eight threads. The smaller files did not uniformly
improve. In particular, peak RSS for reachability rose 2.4 MiB on one
processor and 2.1 MiB at eight in the first two orders. Cedar at eight
rose 21.1 MiB in A and fell 89.0 MiB in B. I repeated these comparisons
on CPUs 26/28 and the evens/odds in 0–15, keeping the first results
above. In these repeats all the peaks were lower for the new build.
There is no demonstrated guarantee that every small file or individual
run stays below the baseline. The new fixed per-worker state is smaller
and packing shrinks the shared prefix.

| Repeat | Value A | New A | Value B | New B | Wall × / CPU × |
|---|---:|---:|---:|---:|---:|
| 1 thread, reachability | 33.69 / 24.64 / 291.3 | 36.53 / 24.56 / 291.2 | 33.04 / 24.33 / 292.5 | 33.73 / 24.13 / 292.2 | 0.950 / 1.006 |
| 8 threads, cedar | 37.14 / 116.60 / 1392.6 | 31.05 / 108.82 / 1260.7 | 39.91 / 119.73 / 1326.4 | 43.48 / 110.84 / 1272.0 | 1.034 / 1.076 |
| 8 threads, reachability | 20.26 / 25.57 / 452.7 | 20.71 / 30.96 / 445.5 | 19.83 / 31.41 / 457.9 | 19.46 / 29.02 / 452.0 | 0.998 / 0.950 |

Con-leche still loses to the original checker. For example, on one
processor `ConLeche.Cached.reduceNatI._mutual.eq_def` still costs
23,050,558 fuel steps in each new run versus 18,631,890 with the
original checker. The representation and allocation changes do not
eliminate eager evaluation of arguments in this reduction. The old
closed-Boolean machine remains in the default trusted path.

#### Scope of the checks

Each production stage passed the Release build with warnings as errors,
the default tests, the suppression check, Init and the 269 local Arena
status and result comparisons. For the final code, both one worker and
eight jobs reproduced the reference's 152 zero exits, 115 nonzero exits
with code 1 and two timeouts. The comparison includes causes, examples,
first failures, declaration and inductive counts and verdicts. The
historical reference has different diagnostic stack locations on 95
files. I removed the stack suffix for that comparison. Against
`9b0151f` the single-worker comparison also passed with the suffixes
included. Parallel retries repeat an exporter header in 113 files.
The two timeouts remain unresolved. The eight-job Arena run exercises
the worker path on three CPUs. The eight-thread library pairs each have
eight CPUs per process.

Both orders at both thread counts accepted all eight libraries with the
same result lines as the reference, including 714,712 checked, four
assumed, zero failed and zero declined on Mathlib. Performance counters
such as fuel, depth, scratch allocations and cache hits vary by schedule
and between checkers. The comparisons concern proof results and counts.
The final ordinary suite passed all 1,687 tests. The packed code also
passed all 14 randomized differential tests at scale 20. Fault injections in scratch
builds exercised the local namespaces, high bit, type key and let body,
constant keys and epoch, effective substitution, both slot clears,
bitmap rank, directory offsets, the wide bit, rollback expansion, recycling,
aliasing of a recycled array, and the cached Boolean comparison.

#### What would have to change for a larger gain

The paired Mathlib gain over the value kernel is 1.094× wall / 1.078×
CPU on one processor and 1.048× / 1.075× at eight threads. Chaining
the baseline comparisons gives 1.309× / 1.292× and 1.359× / 1.349×
over the old checker. This misses the 10× target by a wide margin.
In the eight-thread runs even the time spent reading alone (49.6 seconds
in B) exceeds a tenth of the entire value-kernel run. No change confined
to the checker can recover that time.

I would next test a representation in which an application stores the
head and a shared slice of arguments once, with explicit references
to intermediate prefixes where inference needs them. The reader could
build that layout as the export arrives. Evaluation and comparison could
then consume the same argument storage without a second syntax cache or
copying a decoded slice to the stack. The experiment would have to count
the additional prefix references and show that the reader and checker
together save time and memory. The failed decoded-cache trial is evidence
against assuming a speedup from reuse counts alone.

## 15 December 2026 — review of the value kernel and what its corrections cost

No change in this section is for speed. The value kernel (`acb112e` to
`8203ec5`, 25 commits) was reviewed before it stayed on this branch, and
the review's findings were corrected in 26 commits (`de3034d` to
`c6b3aae`). This section records what the corrections cost and what was
checked on the last of them.

### What the review found

Four independent reviews read `8203ec5`, one part each: equality and
reduction; typing and admission; the value store and evaluation; the term
arena, the loader, the reader and the tests. Three found a defect that
had to be corrected:

- A closed Boolean comparison handed to the old machine emptied the old
  kernel's local context on its way out. The comparison of a stated
  recursor rule with the derived one keeps variables open across such
  comparisons; the next binder then got the id of an earlier one, and a
  rule whose body names the wrong variable matched (`de3034d`). This is
  the one wrong acceptance the review found that a file can reach. No
  file of the Arena or of the eight libraries reaches it: their statuses
  and counts are the same before and after.
- An application copied into a scratch store had its head replaced by
  the weak head normal form remembered for it, and an application of a
  function is reduced by no rule. A valid theorem was refused when an
  earlier declaration of the same session had unfolded the head, so the
  verdict could follow the thread count (`9d6a6d4`).
- The parallel decoder ended in an internal error when the start of a
  line carried over from one chunk did not fit the next buffer
  (`43b24dd`).

The others were lesser: a direct session outliving the local context it
was made under (`2540529`), a scratch store read back through the
session's variable maps (`b02150d`), names left in the dictionary when a
metadata table grew past them (`748bf28`), a value session kept across a
rollback by a checker that is not a fork (`c26cea2`), and a function
over a free variable counted as closed (`846e517`).

The corrections were then re-checked by a reviewer of another kind,
round after round, each round reading the commits of the one before.
Those rounds found nothing more that a file can reach. What they found
is in the library's public methods, called in ways the driver does not
call them: a declaration naming a free variable (`ce9e20d`, `af4dd20`),
a spent fork reused under another checker (`1d0810a`), a table reach
computed in 32 bits (`568970c`), an `opaque` constant without a value
(`93a420e`), an inductive type, constructor, recursor or quotient
constant declared bare through `AddDeclaration` (`7ab6e6d`), a bulk
binder made with another tag (`9e8ae81`), a declaration left behind by
an admission that was withdrawn (`16499f1`), a quotient discriminator
outside the four (`8814036`), an axiom with a value (`dc2ad01`), and the
walk for what an admission reads not forgetting its terms at a
withdrawal (`5752a56`). Each has a test that fails without it; section 3
and section 11 of `docs/design.md` say what each rule is.

### Dropped

- A second refusal of free variables inside `AddQuotCore`. With it taken
  out no test failed, because `AddChecked` refuses first. Removed; the
  tests stay as pins.
- A refusal of metavariables beside the refusal of free variables. Every
  way in already refused them. Removed.

### Cost

Paired and run at once, under `MemoryMax=16G`: eight threads each on the
even and the odd CPUs of node 0, one CPU each on CPUs 18 and 20, the two
binaries exchanged between order A and order B. Wall / CPU in seconds,
then peak resident memory in GiB where it was recorded.
The host was under other load throughout, which moves both columns of a
row together.

Mathlib, `8203ec5` (`bin-z58`) against `846e517` (`bin-z69`), the first
ten corrections:

| | `8203ec5` A | `846e517` A | `8203ec5` B | `846e517` B | CPU × |
|---|---:|---:|---:|---:|---:|
| 8 threads | 171.8 / 646.8 | 154.4 / 651.5 | 147.6 / 648.0 | 163.6 / 646.5 | 1.002 |
| 1 CPU | 718.1 / 624.7 | 748.1 / 632.7 | 834.4 / 636.4 | 863.0 / 646.1 | 1.014 |

Mathlib, `8203ec5` (`bin-z58`) against `2726841` (`bin-z87`), all but
the last correction:

| | `8203ec5` A | `2726841` A | `8203ec5` B | `2726841` B | CPU × |
|---|---:|---:|---:|---:|---:|
| 8 threads | 131.5 / 618.6 / 5.05 | 131.0 / 631.2 / 4.86 | 122.4 / 615.8 / 4.88 | 120.4 / 599.3 / 5.04 | 0.997 |
| 1 CPU | 586.0 / 549.3 / 4.12 | 594.0 / 559.6 / 4.13 | 501.5 / 471.9 / 4.12 | 507.2 / 474.4 / 4.13 | 1.013 |

At eight threads the difference is inside the spread of the two orders,
and the peak memory follows the set of CPUs and not the binary. On one
CPU the corrected kernel used 1.4% and 1.3% more CPU time; the pair
further down shows that this is within what the method resolves. The
seven smaller libraries at `846e517` summed to 1,432.9
against 1,420.0 CPU seconds on one CPU (+0.9%) and 1,605.9 against
1,595.2 at eight threads (+0.7%), both orders added. Which correction
the time goes to was not measured; the ones on a path every declaration
takes are the free-variable refusals, two reads of a flag each term
already carries, and the open-value flag of `846e517`.

The last correction, `5752a56`, runs only when a declaration is
withdrawn after one was registered, which no accepted file does.

Mathlib, `2726841` (`bin-z87`) against `c6b3aae` (`bin-z92`), which
differ by that correction alone:

| | `2726841` A | `c6b3aae` A | `2726841` B | `c6b3aae` B | CPU × |
|---|---:|---:|---:|---:|---:|
| 8 threads | 130.2 / 516.1 / 5.15 | 127.2 / 528.5 / 5.16 | 106.7 / 553.2 / 4.92 | 104.4 / 546.6 / 5.17 | 1.005 |
| 1 CPU | 448.1 / 433.0 / 4.02 | 460.8 / 446.1 / 4.05 | 496.2 / 489.3 / 4.11 | 506.3 / 496.1 / 4.14 | 1.022 |

On an accepted file these two run the same code: `Withdraw` is not
reached, and with one thread there is no record to clear. The one-CPU
row therefore shows what this way of measuring cannot resolve: 3.0% in
one order and 1.4% in the other, more than the 1.3% and 1.4% measured
above for the corrections. The cost of the corrections on one CPU is
therefore not told apart from nothing by these pairs; it is not more
than a few per cent. In all six one-CPU pairs the binary of the later
commit was the slower one, and why was not found.

### Checks on the final code

`c6b3aae` is the last commit that changes code or tests; the one that
adds this section changes notes only.

- `dotnet build -c Release -warnaserror`: 0 warnings, 0 errors. All
  1,777 tests pass, the 14 randomized differential tests pass at scale
  20, and `scripts/check-no-suppressions.ps1` finds no suppression.
- The 269 Arena tests on one thread, on four threads and on one thread
  with the old kernel selected (`z28a`, `z28p`, `z28c`): every status is
  the reference's (`y1`), test for test, in all three runs.
- The seven smaller libraries on one CPU and at eight threads: all exit
  0 with the reference's result lines.
- Mathlib: four runs of `c6b3aae`, two at eight threads and two on one
  CPU, all under `MemoryMax=16G`, each accepted with the reference's
  result lines, 714,712 checked, 4 assumed and 0 failed among them. The
  peak at eight threads was 5.16 and 5.17 GiB.
- Each correction's tests were run in a scratch build with the
  correction taken out, one correction at a time, and failed there:
  nine faults for `de3034d` to `ac04709`, eleven for `ce9e20d`,
  `1d0810a` and `568970c`, four for `93a420e`, `7ab6e6d` and `af4dd20`,
  seven for `9e8ae81` to `dc2ad01`, and one for `5752a56`; the test of
  `846e517` ends in an internal error without it. The independent
  re-checks repeated this for the corrections they read.
- The last re-check, of `5752a56` and `c6b3aae`, found nothing in them
  that had to be corrected.

### Left open

Found by the reviews and not changed. None was shown to make a file's
verdict wrong. The first five are the value kernel's and its tests';
the rest are in public methods of the library, called as the driver does
not call them.

- The value kernel runs out of stack on a comparison nested deeply
  enough, where the old kernel decides it. The test of that shape runs
  the value kernel at a depth of 4,000.
- A read of an environment slot that was trimmed gives a placeholder
  value and no error.
- A value session's reset forces a blocking collection of the oldest
  generation.
- The diagnostic switches select the old kernel without saying so.
- Several test classes run their value-kernel cases on the old kernel or
  on easier inputs.
- A line that ends in CR LF and is exactly `MaxLineBytes` long is
  refused by all three reader modes.
- `TypeChecker.Fork` does not check that the arena it is given is a fork
  of its own.
- Two checkers made over one environment are not kept apart, and
  `Env.Add` is public (`docs/design.md`, section 4).
- A fork kept after its checker has thawed can register a declaration
  the checker then reads as checked.
- An admission disposed while its environment is frozen throws after it
  is marked closed, and what it admitted stays.
- The walk for what an admission reads can skip a term whose id was
  handed out again by a rollback, and a declaration registered under the
  anonymous name is never scheduled. Both end in a refused read.
- In bulk loading an application or binder over a free variable keeps
  the flag but reports no highest variable, and a variable numbered
  `uint.MaxValue` wraps the count. The reader supplies no free variable.

Since January 2027 `TypeChecker.Fork` checks the arena, the checkers of one
environment must share theirs, and none of these classes is public.

## 17 December 2026 — constant structure branches

In `a89c049`, a structure recursor can return the body of a constant minor premise
before reducing the major premise. The admission and binder checks are described in
[the checker design](design.md#3-the-checker). This changes termination on
`corner-cases/eta-struct-major-no-whnf` and `corner-cases/eta-struct-major-and-no-whnf`.
The previous implementation timed out after 900 seconds on each. Both now accept
locally in 0.84 and 0.83 seconds respectively. These are tests where the Arena allows
either verdict. No timeout or special handling of an input was added.

With eight workers and the individual timeouts in Arena revision `83450d67`, the local
harness recorded 240 correct answers on the small tests with a required verdict and
30 completed corner cases. Mathlib took 117.8 seconds elapsed on eight pinned CPUs
with a 16 GiB memory limit. The unit peaked at 5.2 GiB and the checker reported 714,712
checked, four axioms and no failures. Hardware instruction counts were unavailable.
The new reduction tests failed on the previous code with both checkers, for majors
in both `Prop` and `Type`. The full suite passed, including the tests for rejected
projections and for proof fields used by a branch.


## 18 December 2026 — work shared by consecutive declarations

The [Arena results](https://arena.lean-lang.org/results.json) at revision
[`62ad0696`](https://github.com/leanprover/lean-kernel-arena/commit/62ad06967bb0ce352b2797d59c81f16b7057e462)
put Diesis `7990954` at 1,329,833,224,625 instructions on Mathlib. The first entry,
`lean-jl`, used 292,585,874,888. The Arena divides by six billion instructions per
second to rank checkers with the same correctness scores. Elapsed time rewards
parallelism more directly. All measurements below are local.

On the first 100,000 declarations, the submitted build spent 7.5 of 86.2 sampled
seconds reading on one CPU. Of the checking samples, 9.9% were in `EvalApp` itself,
8.5% in `InferApp` and 7.8% in `Eval`. These include inlined callees. On `408e1ec`,
one worker checked that prefix in 139.6 billion instructions, eight in 172.1 and
175.3 billion. The single worker started 210 value sessions. Eight started 2,396 in
the first run. Each reset discards session-local results.

The value driver now gives each worker the same default retention budget as the
sequential run and lets it claim a quarter of its share of the remaining work,
down to a single declaration. Previously it divided the budget by the worker
count and capped claims at 16. See [the scheduling invariants](design.md#11-checking-on-several-threads)
for the explicit overrides, cancellation and cache lifetime. The change trades
more private cache capacity for fewer repeated checks. No cache crosses workers.

### Full Mathlib

I ran the three Release builds consecutively on CPUs 0–7 with eight workers,
counting retired instructions with `perf stat -e instructions` on the entire
command, including the reader and runtime. The input's SHA-256 was
`f749dfd084fc0727d107c7aaded7d492cebfc0b517cfaa7337d8a7578a6c0dec`.
These are separate observations from the official Arena run.

| Build | Instructions | CPU s | Wall s | Peak RSS, GiB |
| --- | ---: | ---: | ---: | ---: |
| Submitted source `7990954` | 1,347,762,659,636 | 495.75 | 98.50 | 5.01 |
| Base `408e1ec` | 1,348,205,875,932 | 592.94 | 103.12 | 5.08 |
| Longer runs on value workers | 1,246,902,744,786 | 521.91 | 97.78 | 4.88 |

The change saved 7.5% of the base instructions. Fuel fell from 515,462,397
to 470,861,197 and runs of declarations from 16,934 to 4,480. Counts vary
with scheduling. Setting just the two environment overrides on the base
(`DIESIS_FORK_CHUNK=2147483647 DIESIS_FORK_RUN_TERMS=1048576`) gave
1,264,559,361,960 instructions with the old range allocator. Neither result
approaches first place.

I timed the base and new builds separately from the instruction runs, starting
them together on disjoint sets of eight physical cores on one NUMA node. The
second pair swapped the even and odd cores in 16–31.

| Pair | Load at start | Wall s, base → new | CPU s, base → new | Peak RSS, GiB, base → new |
| --- | ---: | ---: | ---: | ---: |
| 1 | 58.57 | 109.94 → 107.38 | 573.58 → 558.96 | 5.24 → 4.80 |
| 2 | 63.50 | 97.11 → 94.81 | 539.94 → 506.01 | 5.10 → 4.78 |

Both pairs finished about 2.3% sooner. The spread between repeats was larger
than this, so the reason for keeping the change is instruction count. The
larger per-worker allowance can raise memory use on other inputs.

### Where the remaining instructions go

With four workers on the same eight CPUs, the new build used 1,237,293,138,777
instructions in 128.29 seconds (454.21 CPU seconds, 4.64 GiB peak RSS).
That is less than 1% below the eight-worker instruction count.

A separate program called `ExportReader.ReadFile` on the same input with the
value driver's reader options and exited after reading 721,845 declarations
and 107,037,712 terms. It issued no proof verdict. With seven decoders and one
owner it used 142,337,807,041 instructions in 17.34 seconds. With one reader
it used 117,763,788,963 in 22.40 seconds. These include process startup and
are estimates of the cost inside the full run. Even subtracting the whole
parallel read leaves about 1.10 trillion instructions for the rest of the run.

### Verification

All 278 archived Arena exports matched the SHA-256 sums in Arena revision
`62ad0696`. On eight workers, exits, verdicts and the counts for declarations,
recursors, structures and built-ins matched both the archived and published
reports for all 270 small inputs and eight libraries.
The 30 corner cases all completed. With a 16 GiB cgroup limit and swap disabled,
the eight libraries peaked at 4.8 GiB. Mathlib checked 714,712 declarations
with four axioms and zero failures. Init checked 57,938 with 604 recursors
matching exactly, three by definitional equality and all 24 built-ins validated.

All three Lean profiles built in Release with warnings treated as errors and
passed all 1,847 tests each. The new tests cover competing range claims,
the last claim near `int.MaxValue` and single-threaded replay on a bad
declaration inside a large round or at its end. A mutation leaving the
last declaration unclaimed failed all four range tests.

### Experiments left out

- Removing the 16-declaration maximum alone took 174.5 billion instructions
  on the prefix. Setting the per-worker term budget to 524,288 alone took
  178.4 billion. The full default budget with uncapped claims took 163.4
  billion, so I tested that combination on all of Mathlib.
- I tried stopping inference at shared partial applications, as in
  [Lean.jl](https://github.com/tani/Lean.jl/blob/3b04e6eb00129ae84e9868561b979ae11b3081d8/src/infer.jl#L153).
  In a four-worker prefix pair the prototype increased fuel from 50.94 to 56.51
  million steps and elapsed time from 21.57 to 23.43 seconds.
- With eight workers, filtering open-expression cache lookups by expression id
  took 171.0 billion instructions. Moving the filters before the calls and
  filtering evaluation too took 169.5 billion. Checking the last environment
  first with a bit mask for earlier environments took 179.1 billion. Splitting
  the application dispatch and moving its stack check to misses took 191.0
  billion. I found no reliable win across the paired and reversed CPU timings.
- Reading up to eight decimal digits in one word took 172.1 billion instructions.
  Combining it with sequential decoding took 178.2 billion. The same combination
  with the new worker settings took 158.6 billion. I kept parallel loading for its
  lower elapsed time on the full file in the reader experiment.
- On the same prefix, NativeAOT optimized for speed took 161.8 billion, disabling
  tiered compilation took 163.2 billion, disabling tiered PGO took 168.2 billion
  and workstation GC took 175.3 billion. Short runs include startup costs.
  With the new worker settings, disabling tiering looked promising on the prefix
  (151.6 versus 163.4 billion) but cost 1,342 versus 1,265 billion on full Mathlib.
  The release configuration is unchanged.

## 18 December 2026 — open applications

On the first 100,000 declarations on one worker at `07936e0`, I counted
6,041,966 calls of `InferApp` and 18,368,407 misses in `EvalApp`. Of those
misses 18,160,384 were open expressions, including 10,247,954 with a
nonempty universe substitution. Unfolding 2,780,823 definitions accounted
for 4,847,833 application misses. The most expensive single definition,
`Semiring.toNonAssocSemiring`, accounted for 96,351, only 0.52% of all
misses. On the fast constant application path, 2,843,044 of 18,086,548
argument types failed the initial structural match. Checking the mismatches
outside the eager-reduction override accounted for 9,089,174 misses.
These categories overlap. An eight-worker sampled-thread-time trace put
17.94% of all samples below `ValueChecker.IsDefEq` and 37.56% anywhere
inside a value checker or store, including inlined work. Other samples
include waiting threads.

### Trials on the same prefix

I compared each variant to `07936e0` on the same host. Instruction counts
include startup, runtime compilation and input. With eight workers on
CPUs 0–7, three unmodified runs took 175.2, 171.7 and 182.4 billion
instructions. Small differences in this test do not establish a gain.

| Experiment | Billions of instructions |
| --- | ---: |
| CRC32C for fixed-size value store keys | 186.1 |
| Keep just the recent environment for open evaluation | 187.7 |
| Stop probing inferred types of open application prefixes | 175.0 |
| Recognize a universe substitution that maps every parameter to itself | 171.8 |
| Return evaluated constant applications from inference when it already has every argument | 166.9 |
| Keep exact open evaluation results after a second visit | 170.6 |
| Recent environment only with CRC32C and a mixed substitution id | 189.1 |
| Second visit with CRC32C and a mixed substitution id | 182.2 |

The CRC32C and substitution experiments were suggested by
[Lean.jl's value store](https://github.com/tani/Lean.jl/blob/3b04e6eb00129ae84e9868561b979ae11b3081d8/src/values.jl)
and [its evaluator](https://github.com/tani/Lean.jl/blob/3b04e6eb00129ae84e9868561b979ae11b3081d8/src/evaluate.jl).
I also tried much larger caches. On four workers I multiplied the normal
direct-mapped capacities and worker session budget by 16 and the main
session budget by 64. Fuel fell from 46.6 to 44.0 million, but elapsed
seconds in two simultaneous pairs with CPUs exchanged rose from 17.33
to 20.45 and from 16.64 to 19.03. Peak RSS rose from about 0.95 to
2.6 GiB. The larger caches stayed out.

On one thread with the larger tables and a 256-fold increase in the main
session budget, the checker started 53 runs of declarations instead of 210.
Fuel fell from 45.00 to 40.38 million. The pairs took 70.48 → 73.02 and
72.88 → 73.65 seconds. Peak RSS rose from 654 to 1,735 MiB.

### Full-file checks

I reran the unmodified code on the complete Mathlib file, then the second-visit
evaluation cache, then the baseline as NativeAOT with `OptimizationPreference=Speed`.
All used eight workers, CPUs 0–7 and the same instruction-count procedure as
above. Only the default instruction set built with NativeAOT. Selecting
`IlcInstructionSet=native` failed in the SDK with `NotSupportedException: Vector256`.

| Version | Instructions | CPU s | Elapsed s | Peak RSS MiB |
| --- | ---: | ---: | ---: | ---: |
| Base | 1,245,727,062,303 | 473.63 | 85.00 | 4,845 |
| Second-visit evaluation cache | 1,248,777,273,827 | 526.19 | 101.39 | 4,680 |
| NativeAOT | 1,371,771,086,215 | 524.91 | 95.04 | 4,632 |

### Delaying the arguments of neutral applications

In a separate copy, I delayed open applications used as arguments. The first
version missed two argument slices in the recursive recursor path. It rejected
`Nat.succ_pred` and many declarations depending on it. With every path forcing
its arguments as needed, the prefix was accepted, but fuel went from 47.5
to 64.5 million. Delayed arguments meant some applications that used to
intern to the same value now needed comparison. Two eight-worker timing
pairs took 16.07 → 18.49 and 15.97 → 16.85 seconds. Dropped.

### Other full runs

The same eight-worker test with the adaptive policy applied to both
inference and evaluation used 1,247,119,273,660 instructions. Combining
inference and evaluation for some constant applications used
1,233,959,607,215. The latter needed extra state to distinguish a
checked type from a checked type with an evaluated argument list.
Neither prefix result carried over as a convincing full-file gain.

| Constant-headed application evaluation | Instructions | CPU s | Elapsed s | Peak RSS KiB |
| --- | ---: | ---: | ---: | ---: |
| Base first | 1,245,727,062,303 | 473.63 | 85.00 | 4,961,140 |
| Specialized first | 1,226,268,676,249 | 463.02 | 89.92 | 5,047,644 |
| Specialized second | 1,237,010,623,654 | 450.21 | 79.93 | 5,039,048 |
| Base second | 1,260,931,516,314 | 423.36 | 77.72 | 5,022,740 |

A constant always evaluates to a neutral value before unfolding. This
lets evaluation collect the arguments once, then overwrite each argument
id with its value in the same stack buffer. The prototype used separate
cases for one and two arguments. The larger path repeated the visit to
the head on overflow of its stack buffer. Those measurements are for
the prototype only. Combining this idea with storing a bound-variable
index in the otherwise unused binder byte gave mixed results on 100k
(14.33 → 15.57 and 17.12 → 16.27 seconds). I dropped that representation.

A single-worker count on the prefix recorded 57,922,221 variable lookups,
with 293,264,487 links followed through the persistent environment. There
were 17,646,689 reads ending in a frame. Only 43,774,165 of the links were
in walks whose environment ids were contiguous.

The variable lookup cache keyed by environment and de Bruijn index, with
the worker's session epoch, took 1,229,195,949,279 instructions. The two
timing pairs on the prefix took 18.11 → 18.39 and 15.26 → 15.74 seconds.
An earlier timing pair accidentally invoked the large-cache wrapper and
was discarded. The second prototype of neutral application evaluation
used a single loop for all arities and waited to visit the head until it
knew the arguments would fit in the buffer. It took 1,221,069,115,989
instructions. Moving the loop into the existing multi-argument evaluator
took 19.69 → 21.28 and 16.35 → 17.04 seconds on the prefix.

I also tried using the same universe parameter at each position in each
ordinary declaration, as in the [Leck checker](https://github.com/Goldbach-Proofs/leck/blob/091210930832fdd5ee3df20ffb74b290037abb38/kernel/src/check/infer.rs).
The experiment checked the original names and duplicates before admitting
any result. Fuel on the prefix fell from 47.50 and 47.49 million to 45.91
and 45.80 million. Elapsed times were 17.86 → 18.17 and 21.62 → 21.66 seconds.
I left this out.

A counter trial on the same prefix found a previously visited intermediate
application with identical expression, environment, substitution and mode
in 758,808 of 6,041,966 application inferences. Those prefixes covered
2,028,266 of 21,058,635 argument positions. These observations alone
would not establish visibility or valid universe parameters for reuse.

### Scanning application records

I measured an in-place reader against the default of seven decoders and
one owner with eight checking threads in both cases. Two simultaneous
pairs on the full file swapped the even and odd CPUs in 16–31, with
a shared 16 GiB cgroup limit and swap disabled.

| Load at start | Base → new read s | Base → new elapsed s | Base → new CPU s | Base → new peak KiB |
| ---: | ---: | ---: | ---: | ---: |
| 40.83 | 19.9 → 29.0 | 89.28 → 103.69 | 498.65 → 514.46 | 5,007,980 → 5,018,904 |
| 45.81 | 16.3 → 20.5 | 87.41 → 87.92 | 516.48 → 463.03 | 4,856,964 → 4,995,908 |

In both pairs reading took longer. The first prototype, with vector
decoding on parallel workers, used 1,239,369,929,081 instructions on
the full file. That is within the observed variation of the base.

The first word-based prototype shifted short numbers instead of masking
the preceding bytes. It rejected the file at line 22. Restoring the
fault in the shared scanner made the new width test read the indices
(0, 0, 0) as (11, 0, 13). The fixed scanner matched an independent
decimal and layout check on 568,280 cases both with and without
hardware acceleration. These included corrupting each individual byte
of four example buffers to each of the 256 possible byte values.

In a second pair I measured just reading, with one decoder in each
process, on the same sets of CPUs. A separate program read and printed
the counts of declarations and terms. It issued no verdict. Both readers
loaded 721,845 declarations and 107,037,712 terms. Times changed from
29.07 to 24.60 seconds (load 54.73) and from 31.83 to 28.73 (load 50.46).
This isolates the faster parsing from the cost of doing more work on the
critical path when seven decoder threads are available.

The previous reader with decoding ahead disabled and eight checking
threads used 1,211,909,807,351 instructions in 103.10 seconds. The first
in-place vector version used 1,195,810,723,373 and 1,190,934,304,631
instructions in 86.21 and 101.78 seconds. For comparison, the old reader
and checker on one worker throughout used 1,192,620,668,491 instructions
in 434.48 seconds. Reducing checking concurrency has little to offer here.

I kept the shared scanner and in-place loading for vector-capable bulk
checks. Here are the full-file instruction counts on CPUs 0–7, including
the reference measurements above. CPU seconds include system time.

| Version | Instructions | CPU s | Elapsed s | Peak RSS KiB |
| --- | ---: | ---: | ---: | ---: |
| Base first | 1,245,727,062,303 | 473.63 | 85.00 | 4,961,140 |
| Shared scanner first | 1,207,075,371,458 | 482.61 | 95.88 | 4,988,336 |
| Base second | 1,260,931,516,314 | 423.36 | 77.72 | 5,022,740 |
| Shared scanner second | 1,194,176,127,890 | 472.59 | 105.19 | 4,997,884 |

The two comparisons save 3.1% and 5.3% of instructions. The choice trades
elapsed time for fewer retired instructions. A separate measurement of
reading alone gives a similar difference. With parallel decoding the
reader went from 144.70 to 123.98 billion instructions. With a single
decoder it went from 114.45 to 95.96 billion. Switching from the old
parallel reader to the new in-place one saves 48.74 billion in this test.

All 278 archived exports matched the SHA-256 sums of Arena revision
`62ad0696`. The exit codes, verdicts and counts of the shared scanner
build agreed with both published and archived reports for all 270
small inputs and eight libraries. All 30 corner cases completed. Under
a 16 GiB cgroup limit with swap disabled the library suite peaked at
4.8 GiB. Mathlib checked 714,712 declarations with four axioms and no
failures. Init checked 57,938, matched 604 recursors exactly and three
by definitional equality, and admitted all 24 built-ins.

Each of the three profiles passed all 1,857 tests with warnings treated
as errors. The suppression check passed.

### Other argument trials on the prefix

- Collecting argument ids while looking for already checked prefixes and
  carrying bound-variable values over from inference gave 18.64 → 17.67 and
  18.10 → 18.21 seconds. No consistent improvement.
- Omitting open evaluation memoization for applications seen just once as
  operands in the bulk loader gave 15.48 → 15.79 and 16.31 → 17.38 seconds.
  Rejected.
- Checking a lambda argument against the expected domain directly gave
  23.79 → 20.19 and 24.38 → 23.37 seconds. This is a change in the order
  of checking and would need separate evidence before adoption.
- For a projection whose target unfolded immediately to a fully applied
  constructor, I evaluated just the selected field. On the prefix the two
  pairs took 21.81 → 21.58 and 16.47 → 16.33 seconds. On the full file the
  experiment took 1,213,980,235,893 instructions. Its interaction with other
  reductions of the target needs investigation.

### Neutral application evaluation

Of 18,368,407 application misses on the 100k prefix, 16,650,210 had
a syntactic constant head. The head id is already in the application
node. Its value cannot be a lambda until reduction. I specialized this
case and kept the original path for all other heads. The general path
also handles overflow of the stack buffer, before any head is evaluated.

| Eight workers, full Mathlib | Instructions | CPU s | Elapsed s | Peak RSS KiB |
| --- | ---: | ---: | ---: | ---: |
| Scanner alone, first | 1,207,075,371,458 | 482.61 | 95.88 | 4,988,336 |
| New evaluator, first | 1,179,499,810,530 | 466.00 | 112.66 | 5,010,584 |
| Scanner alone, second | 1,194,176,127,890 | 472.59 | 105.19 | 4,997,884 |
| New evaluator, second | 1,184,048,053,180 | 484.67 | 98.15 | 4,960,952 |
| Scanner alone, third | 1,202,122,777,984 | 508.22 | 115.47 | 4,948,392 |
| New evaluator, third | 1,184,347,659,490 | 523.12 | 108.80 | 5,046,436 |

On CPUs 0–7, the mean instruction count fell 1.5%. In two separate
simultaneous pairs with CPUs exchanged and a shared 16 GiB limit,
elapsed seconds went from 108.20 to 103.60 and 104.32 to 97.58
(load 47.72 and 64.21). CPU seconds went from 496.46 to 507.40
and 510.69 to 485.04. The CPU-time difference is inconclusive.

All 278 archived verdicts and counts matched, including all eight
libraries and 30 corner cases. Each of the three Lean profiles passed
all 1,863 tests and the suppression check passed. A fault reversing
the order of the arguments in the stack buffer failed both the 31-
and 32-argument cases. Longer spines used the general path.

### How much checked syntax repeats?

On one thread on the 100k prefix I evaluated 4,870,566 applications
on the constant telescope path in a counting build. Of these, 1,785,554
gave a value already seen on that path in that session. Reusing a
judgment on that basis would be unsound. Reductions can erase ill-typed
arguments. A more restrictive comparison found 1,743,900 matches. It
required identical syntax with agreeing captures, matching bound values
or matching application trees with the same head. It visited 3,221,597,707
nodes across the candidate tables. Remembering visited pairs cut this
to 167,198,247 with identical counts. One declaration in the first trial
took 83.2 seconds.

I tried a separate checked-inference table indexed by the application
head and first captured value. Hits also needed the syntax comparison,
the same store epoch, visible constants and sufficient universe parameters.
The 100k pairs went from 17.79 to 17.08 and 16.53 to 17.58 seconds. Full
Mathlib took 1,173,100,452,404 instructions against the scanner alone.
The prototype needs an extra judgment cache and a second traversal of
open terms. I left it out pending a cheaper comparison.

I also tried indexing one evaluation table by the expression, substitution
and a hash of the captured values, checking the actual captures on each
hit. Two 100k pairs took 18.56 → 18.86 and 18.04 → 17.89 seconds. CPU time
increased in both. The earlier lambda-domain trial on the old reader
took 1,223,662,372,749 instructions on the full file. I dropped both.

### Remembering deep variable reads

The evaluator above still follows links for a variable in a captured
environment. I added a 16 KiB direct-mapped table per value store. Two
entries can map to the same position. Only a matching store epoch,
environment id and index can supply a value. Both missing-key mutations
failed the collision test. Removing the epoch check returned an old
local after session reset. A separate case covers scratch compaction.

| Eight workers, full Mathlib | Evaluator only, instructions | With cache, instructions | With cache CPU s | Elapsed s | Peak RSS KiB |
| --- | ---: | ---: | ---: | ---: | ---: |
| First | 1,179,499,810,530 | 1,145,936,172,446 | 447.41 | 95.82 | 4,987,060 |
| Second | 1,184,048,053,180 | 1,159,314,098,188 | 431.69 | 97.21 | 4,965,020 |
| Third | 1,184,347,659,490 | 1,154,001,448,797 | 520.06 | 123.15 | 4,979,204 |

The mean instruction count fell another 2.5%. In simultaneous pairs
on the same file, the scanner alone versus the scanner with both
evaluator changes took 100.22 → 97.26 and 106.06 → 102.83 seconds
(load 48.04 and 71.99). CPU seconds were 516.92 → 508.37 and
492.91 → 471.75. The two processes together peaked at 9.4 GiB under
a 16 GiB limit without swap. These measurements used a literal slot
mask. The final version derives it from the array length.

With the derived mask the checker took 1,156,174,945,502 instructions,
503.01 CPU seconds, 102.66 elapsed seconds and 4,966,956 KiB peak RSS.
All 278 local Arena exports had matching exit statuses and counts. Each
profile passed all 1,866 tests with no build warnings. The suppression
check passed. The same 278 hashes and published Diesis reports still
matched at Arena revision `24c0fa46`.

### Remove two cutoffs in the proof classifier

The static test for a type above Prop stopped at 32 nondependent arrows.
The corresponding constant check stopped after 32,767 binders to fit the
arity in a signed short. The two new tests first failed on 64 arrows and
32,768 binders respectively. These were missed shortcuts. The kernel
still had the ordinary proof test available. Following the codomain to
the end and storing an integer arity in the same space fixed both misses.

On eight workers the preceding build took 1,156,174,945,502 instructions
on Mathlib. The first run with both limits removed took 1,140,975,234,151
instructions, 524.77 CPU seconds, 112.33 elapsed seconds and 5,015,952 KiB
peak RSS. This difference alone is too small to claim a speedup. All 278
archived results matched and all 1,868 tests passed on each of the three
profiles. The Release builds and suppression check were clean.

### Compound operations on the full file

On eight workers a sampled trace of the preceding build put 51.6% of
the time sampled inside the value checker and store under definitional
equality. Comparing argument types in application inference accounted
for 46.6% of the total. These are inclusive sample shares, and they
overlap. They do not measure retired instructions.

I counted 26,365,408 uncached unfoldings in a separate run. After
consuming the supplied arguments up to the last leading lambda,
13,629,741 bodies were projections. Another 11,024,329 were applications
headed by a constant. The latter accounted for 39,758,699 of the
48,266,930 application evaluation misses during unfolding. In particular,
`Semiring.toNonAssocSemiring` builds a nested structure, while
`DFunLike.coe` projects a field of one argument and applies the result
to any arguments remaining. These examples came from the export itself.

Among the comparisons on the fast constant inference path outside the
eager override, 1,210,391 had an actual type headed by `Eq`. They
accounted for 23,292,735 of 84,370,570 application misses in those
comparisons. The largest callers by this measure were `congrArg` and
`id`. Special-casing either name would need an independent check of
the declaration, and their arguments would still require checking.

All figures below include loading and startup on the full Mathlib export,
with eight workers on CPUs 0–7. Each trial is a separate change to
`98015eb` unless noted. The reference pair was 1,141.0 and 1,156.8
billion instructions.

| Trial | Billions of instructions |
| --- | ---: |
| Memoize reverse-environment evaluation with one or two captures | 1,134.7, 1,130.5 |
| Recognize more types above Prop from a binder's type | 1,132.8 |
| Compile repeated application trees to postfix instructions | 1,170.2 |
| One row per open expression for evaluation and inference | 1,162.8, 1,153.0 |
| Apply an unfolded lambda telescope directly to a slice of supplied values | 1,149.3 |
| Also select a constructor field directly in reduction and comparison | 1,118.6, 1,130.3 |
| Select just the requested field during reduction, including a leading let alias | 1,143.1 |
| Omit unused arguments during same-head comparison | 1,191.6 |
| Evaluate projection definitions early and select constructor fields during reduction | 1,088.8, 1,076.4 |
| Leave unary and binary ordinary applications on the old path, with let alias handling | 1,102.1 |

The broader proof classifier cut proof-irrelevance checks from 8.64
to 6.22 million. Neither it nor the small-capture memo separated clearly
from the spread on the prefix. Remembering the type of a local and
skipping the evaluation of unused forall domains after checking them
took 17.84 → 18.29 and 18.73 → 19.30 seconds on that prefix.
I left all three out.

The shared row experiment, informed by
[Alien's evaluator](https://github.com/tani/alien/blob/dd5fa6cc8483f5e3827de7bdd0757acea429a085/src/nbe/eval.lisp),
replaced two pairs of tables with a paged index and dense worker-local
rows. It lost the ability to retain all exact environments for a shared
term. Its two peak RSS readings rose to 7,750,104 and 7,655,680 KiB.
A separate counting build observed 119.6 million distinct interned
applications across stores that reset, and 256.3 million requests for
them. Counting selected uses of those handles cannot establish which
arguments may safely be discarded.

For the unused-argument experiment, I inspected the body under the
supplied binders as in
[Lean.jl's conversion code](https://github.com/tani/Lean.jl/blob/3b04e6eb00129ae84e9868561b979ae11b3081d8/src/convert.jl).
A proof skipped by proof irrelevance kept all earlier arguments live.
This reduced the step count but raised the instruction count. I dropped it.

### Why projection definitions stay folded

The promising case in the table was a definition with a body of the
form `fun x₀ … xₙ => xᵢ.field`. When supplied with all the arguments,
it reduces to the indicated field without evaluating the others.
Inference must still check every argument. The first experiments above
measured the opportunity before adding all the eligibility checks.
A version using an environment for the field took 1,082.5 billion
instructions.

I then tested a version which checked the visible declaration record,
the number of universe arguments and the projection syntax. It kept
the application folded for opaque constants and partial applications.
In ordinary evaluation and when instantiating types from the argument
buffer, it applied any remaining arguments to the projection. Full
Mathlib took 1,103.4 and 1,087.5 billion instructions. In simultaneous
pairs with cores swapped (load 42 and 49), elapsed time went from
91.75 to 89.49 and 100.15 to 96.29 seconds. CPU time went from 470.11
to 440.30 and 429.01 to 458.82 seconds.

The 270 small exports passed, but `con-leche` was still running after
about 288 seconds, compared with 19.33 seconds and 1,926,656 KiB peak
RSS on the reference build. I stopped the experiment. The service
running Cedar followed by `con-leche` peaked at 11.6 GiB. A diagnostic
replay using the reference run's largest reported declaration step
count as a budget first exhausted it at
`ConLeche.Expr.fvarLeavesGoC_spec`. That was a resource stop. No
default budget was added.

Leaving the definition folded lets conversion compare applications of
the same definition before exposing the record. A bound variable alone
does not make that record cheap to reduce. Restricting the shortcut to
syntactic variables still exhausted the diagnostic budget. Restricting
it to values known to be locals or bare axioms completed `con-leche`
in 15.50 seconds but used 1,160.1 billion instructions on Mathlib.
Using the shortcut only in the argument buffer took 1,253.7 billion,
and requiring extra arguments took 1,154.1 billion. I dropped all
variants. The tests retain the cases for selecting a different field
after withdrawal, checking unused arguments, preserving trailing
arguments and respecting opacity.
Disabling withdrawal detection in the value checker's session setup
made both field replacement tests fail on the replacement proof.

### Measuring repeated comparisons

I instrumented the checker to group values connected by cached
positive comparisons, full weak-head reductions or unfoldings. The
groups predicted an answer without supplying it to the checker.
After the usual pair cache checks, I counted a prediction only when
there was no enclosing prediction, so nested comparisons did not
inflate the work attributed to the shortcut.

On full Mathlib, 1,260,990 comparisons were within one group. The
checker returned false for five of them. These were internal
comparisons, and the whole export passed. The observation does not
establish that these groups can safely supply kernel verdicts.
Another 4,750,744 comparisons involved applications whose heads and
corresponding arguments were in the same groups. Together the two
sets accounted for 25,070,683 of 470,514,872 fuel steps, about 5.3%.
Fuel is a count of checker operations, not retired instructions.
I left out this shortcut.

### Reusing applications under extra binders

The same application can occur under more binders with all its loose
variable indices shifted by the same amount. I indexed these applications
in a pass over the loaded terms, keeping the original syntax. I matched
the two children by their earlier representatives and checked the relative
shift of the open children. The prototype retried inference and evaluation
with an earlier representative only when it could drop the corresponding
links from the environment without entering a captured frame.

The index found 13,140,434 shifted applications among 89,978,264 open
applications on Mathlib. It reduced fuel from about 471 million to 463
million steps. Two full runs took 1,119.0 and 1,122.7 billion instructions,
about 2.4% below the mean of the two reference runs. Peak RSS rose from
4.78 and 4.68 GiB to 5.19 and 5.15 GiB. In simultaneous eight-worker
runs on the 100,000 declaration prefix, with cores swapped, elapsed time
went from 25.37 to 28.09 and 24.23 to 28.65 seconds. CPU seconds went
from 74.19 to 75.42 and 73.84 to 75.31. I left out the additional index
and the change to the expression and environment used for checking.

### Cost before the last parallel round

I timed a separate build on eight workers that stopped just before
`ScheduleRest`, printed its unchecked count and exited 2. It issued no
verdict. It read the full Mathlib file, registered 714,690 declarations,
admitted 7,162 inductive types and checked the 100,915 declarations
needed before those admissions. It still had 613,775 declarations to
check. The counts agreed in both runs.

| Local run | Retired instructions | CPU s | Elapsed s | Peak RSS KiB |
| --- | ---: | ---: | ---: | ---: |
| First | 264,635,342,211 | 105.71 | 52.60 | 4,281,932 |
| Second | 274,439,443,401 | 110.75 | 57.66 | 4,305,392 |

For scale, the [Arena](https://arena.lean-lang.org/) reported
292,585,874,888 instructions for `lean-jl` on the whole file at
[revision c0f29fcd](https://github.com/leanprover/lean-kernel-arena/commit/c0f29fcd45ee4b79eb045647bad2058aa804d046).
These measurements come from different machines. The local figures
include startup, loading, scheduling, kernel checks and runtime
compilation. A change confined to the last round would leave all of
that cost in place.

With the regular Release build all 278 local input digests, exit codes
and reported counts matched that revision's exports and Diesis reports.
All eight libraries passed under a 16 GiB limit with swap disabled.
Each Lean profile passed all 1,871 tests. The four test classes changed
in this series also passed separately with read-only source files.

### Read the writer's common theorem and definition records directly

On the full Mathlib export the general JSON parser handled a large
part of the input that remained after scanning applications. I added
a direct reader for the layouts described in [design §5](design.md#5-the-driver).
A counting build parsed every recognized declaration again with the
general reader and compared every field. All 524,565 theorems and
181,921 definitions matched. The same comparison on three example
records with sparse indices, truncations, single-byte substitutions,
insertions and deletions gave 388 matching declarations, 411 matching
errors and 155,977 fallbacks. No fallback appended a declaration.

I measured the reader in isolation, including startup. Both builds
loaded 721,845 declarations and 107,037,712 terms without checking
them. On CPUs 0–7 the reference took 90.50 and 91.88 billion
instructions. Collecting parameter indices in a scratch list took
80.88 billion. Counting and rescanning them took 81.31 billion.
The version kept checks that the names exist before allocating
the final array. It took 80.42 and 80.67 billion, 11.7% fewer on
average than the reference.

Two simultaneous reader pairs swapped even and odd CPUs in 16–31,
with a shared 16 GiB memory limit and no swap. At loads 66 and 72,
elapsed seconds went from 28.36 to 27.15 and 22.65 to 21.80. CPU
seconds went from 31.88 to 29.36 and 27.25 to 23.98.

Here are the full checks on eight workers on CPUs 0–7, in run order.

| Build | Retired instructions | CPU s | Elapsed s | Peak RSS KiB |
| --- | ---: | ---: | ---: | ---: |
| Reference | 1,139,105,590,160 | 516.73 | 104.19 | 4,980,544 |
| Direct | 1,135,750,819,951 | 543.31 | 123.63 | 4,962,300 |
| Direct | 1,132,357,862,611 | 472.02 | 97.29 | 5,027,908 |
| Reference | 1,148,573,783,422 | 462.23 | 98.30 | 4,978,020 |

The full-run means differ by 0.86%, about the spread between reference
runs. The evidence for the saving comes from the isolated reader.
Full-run elapsed times are inconclusive.

I also tried decoding all three application indices together with AVX2
when they fit in eight digits each. That covered 85,855,325 of 91,561,354
applications. Isolated read times fell from 29.54 to 26.35 and 26.62
to 23.99 seconds, but the instruction totals of 91.76 and 91.23 billion
were within the reference spread. I left this variant out.

All 278 input hashes, verdicts and reported counts matched the published
Diesis results at Arena revision `c0f29fcd`. The eight libraries passed
under a 16 GiB limit with no swap, peaking at 4.7 GiB. All three Lean
profiles passed 1,873 tests each with read-only source files, zero
build warnings and a clean suppression check.

### Compare individual arguments of an expected inductive type

In a separate trial against `eee3643`, I tried to avoid building the
whole expected domain in application inference. After an exact match
failed, the trial required the same inductive head, universe arguments
and spine length. It compared the arguments in order and evaluated
only the ones that failed the structural match. An inconclusive result
fell through to the usual domain comparison.

With eight workers on the 100k prefix, steps fell from 47.53 to 46.75
million and from 47.55 to 46.85 million. Elapsed seconds were 19.70
to 19.82 and 19.82 to 19.64 with cores exchanged. On full Mathlib this
used 1,152,152,975,084 instructions, compared with 1,139,105,590,160
and 1,148,573,783,422 for the reference. I dropped the change.

### Where the work in a value session repeats

At `4480777` I set both `DIESIS_RUN_TERMS` and `DIESIS_FORK_RUN_TERMS`
to 8,388,608 for the experiment. This keeps up to eight times the
usual number of values between declarations without changing the
sizes of the direct-mapped tables. Both processes checked Mathlib
on eight workers, exchanging even and odd cores in 16–31. They
shared a 16 GiB cgroup with no swap. The tail of the second pair
overlapped another prefix test on the same CPUs.

| Load | Steps, millions | CPU s | Elapsed s | Peak RSS KiB |
| ---: | ---: | ---: | ---: | ---: |
| 75.19 | 470.61 → 448.80 | 567.28 → 587.33 | 127.84 → 128.60 | 5,032,464 → 6,191,624 |
| 80.92 | 470.42 → 448.72 | 555.03 → 582.66 | 134.09 → 138.09 | 4,985,764 → 6,214,604 |

I left the retention settings alone. Both larger runs required more
CPU time and memory despite the smaller step count.

I measured the effect of eviction separately. A diagnostic build kept
a set of all pairs put in each store's positive equality table until
the store reset. It consulted this set only after the normal cache
checks and never used it to determine a verdict. On full Mathlib
159,626 comparisons repeated such a pair. None returned false.
Counting only the outermost repeated pair on each path gave 1,429,378
steps out of 321,539,030 under equality checks, about 0.44%.
This estimates work directly reachable by retaining those results.
It does not include the cost of maintaining a larger table.

The same diagnostic counted 117,799,180 application evaluation
misses inside equality checks out of 171,621,621 counted at the end of ordinary
declarations. The 4,009,734 successful outer probes comparing
arguments of a common head accounted for 52,016,746 misses. Another
141,945 probes finished without proving equality and 123 exhausted
their allowance. Those two groups took 3,964,819 and 467,409 misses
respectively. The work within a successful probe can be necessary
to establish equality.

I tested four changes separately in simultaneous eight-worker pairs
on the first 100,000 declarations. Each pair swapped the even and odd
CPUs in 16–31 for its second run. The first two timings for the
checked-type experiment overlap the end of the retention comparison
above, so I do not use those times to infer a speedup.

| Trial | First elapsed s | Second elapsed s |
| --- | ---: | ---: |
| Reuse checked types of applications built only from constants, sorts, literals and bound locals | 32.94 → 32.02 | 21.23 → 22.24 |
| Compare already reduced values and check the cached equalities of corresponding arguments during conversion | 18.94 → 19.52 | 19.71 → 18.51 |
| Compare selected fields during a same-head probe when both targets expose constructors | 20.38 → 18.05 | 19.59 → 19.92 |
| Keep the latest scope directly, moving displaced entries into the exact tables | 19.66 → 19.46 | 18.51 → 17.90 |

The first trial was inspired by [Leck's inference over values](https://github.com/Goldbach-Proofs/leck/blob/091210930832fdd5ee3df20ffb74b290037abb38/kernel/src/check/infer.rs).
A value produced by reducing a lambda or a let can erase an invalid
argument. I limited the trial to applications with constant heads
throughout, no universe substitution and environments containing only
locals. The cache also required the original visibility and universe
checks. Steps fell by about 4% on this prefix. The extra traversal
and storage did not produce a clear time benefit.

The middle two trials were suggested by [Lean.jl's comparison rules](https://github.com/tani/Lean.jl/blob/3b04e6eb00129ae84e9868561b979ae11b3081d8/src/convert.jl).
The last trial increased the sizes of both direct tables eightfold
to hold more entries before a collision. The differences were smaller
than the spread between runs.

I repeated the reduced-value comparison on all of Mathlib, exchanging
even and odd cores in 0–15, with eight workers per process. At loads
65.79 and 61.45, steps in millions fell from 470.53 to 463.99 and
471.03 to 464.12. Elapsed seconds were 108.55 → 109.48 and 91.79 →
91.21. CPU seconds rose in both pairs, 506.51 → 515.26 and 457.11 →
464.68. I dropped all four changes. These tests measured kernel steps
and times. Hardware instruction counts were unavailable for this batch.

### Rechecking the five disagreements

I repeated the earlier diagnostic grouping of values, adding projections
of the same field from targets in the same group. A separate table in
each store tracked the groups and reset with it. The predictions did
not change the checker's decisions. On full Mathlib the 6,039,070
outermost predictions accounted for 4,315,088 of the 117,843,567 application
misses inside equality checks, out of 171,693,359 counted across ordinary
declarations. They used 25,365,195 of 470,792,152 steps. Five predictions
again disagreed with the checker. All five pairs were projections of field
index 1 of `CategoryTheory.Comma`, two during speculative same-head
checks and three outside them. The file passed. This identifies where
the internal comparisons differed, without establishing that either
comparison could replace the other.

### Work under implicit arguments

I counted misses in `EvalApp` during evaluation of arguments of
constant-headed applications in `EvalNeutral`. The instrumentation
followed the visible constant's syntactic forall binders, with the
existing proof argument mask identifying proofs. Within each category
I counted only the outermost argument on a path. One miss can belong
to more than one category. Calls that take the large-spine fallback
do not start a measurement.

On full Mathlib with eight workers, the diagnostic counted 171,751,249
application misses across ordinary declarations. Of these, 61,699,875
were under implicit arguments, including 49,037,143 under instance
arguments. Proof arguments accounted for 9,522,247. The largest
individual instance counts were 2,702,710 for `OfNat.ofNat`,
1,950,826 for `HSMul.hSMul` and 1,788,373 for `Quiver.Hom`.
Inference must still establish the type of every supplied argument.

I also counted all nested misses below each constant application,
including those under explicit arguments. These counts overlap even
within a single head. For `ite` I counted 1,102,502 across 204,223
applications. That places a small ceiling on the number of these
misses that selecting a single branch early could save, as in
[Lean.jl's evaluator](https://github.com/tani/Lean.jl/blob/3b04e6eb00129ae84e9868561b979ae11b3081d8/src/evaluate.jl).

A second replay recorded each result with its source expression id
and effective universe substitution. Each value store had separate
tables cleared at reset. I marked an id as pre-existing if it was below
the store's value count before evaluation of the missed application.
The rows overlap. Each column within a row is disjoint.

| Application misses | New id during evaluation | Existing id, first observed for this expression | Seen with this expression, new substitution | Seen with both |
| --- | ---: | ---: | ---: | ---: |
| All | 95,182,704 | 58,268,599 | 5,359,573 | 12,945,191 |
| Under implicit arguments | 24,268,894 | 27,350,431 | 3,605,804 | 6,471,595 |
| Under instance arguments | 20,967,566 | 21,426,991 | 2,936,623 | 3,702,846 |
| Under proof arguments | 7,932,552 | 1,169,309 | 148,900 | 270,450 |

Of 49,034,026 misses under instance arguments, 57.2% returned a value
that already existed. Only 7.6% had returned that value before from
the same expression and substitution in this store. Even then the
environments might differ. These figures measure duplicate construction
and give no authority to reuse a result before establishing that the
inputs agree.

### Can the caller identify a cheap projection?

I revisited the projection trial on `c579777`. One version kept the
direct constructor-field reduction and expanded a projection definition
during evaluation only if its source parameter was marked as an instance
implicit in the declared type. The syntax and visibility checks from the
earlier trial still applied. The binder annotation was a scheduling hint.
Inference still checked every argument.

All 278 archived exports matched the SHA-256 digests, verdicts and counts
at Arena revision `c0f29fcd`. In particular, `con-leche` passed in 19.38
seconds with peak RSS 1,880,100 KiB on eight workers. A separate run also
passed with the earlier diagnostic budget of 23,068,981 steps per
declaration. The default Lean profile passed 1,876 tests including three
additional cases using the instance annotation.

I ran two simultaneous pairs on full Mathlib under a shared 16 GiB limit
with no swap. Each process used eight workers, exchanging even and odd
CPUs in 16–31 for the second run.

| Load | Steps, millions | CPU s | Elapsed s | Peak RSS KiB |
| ---: | ---: | ---: | ---: | ---: |
| 36.08 | 470.84 → 455.34 | 490.94 → 460.53 | 91.70 → 88.69 | 4,985,020 → 5,051,048 |
| 50.14 | 470.79 → 455.20 | 481.61 → 476.67 | 93.91 → 91.85 | 4,984,004 → 5,032,172 |

An exporter can change this annotation without changing the meaning of
a projection. The two elapsed differences were small compared with the
spread between runs. Hardware instruction counts were unavailable.

I tested three variations without the direct constructor-field reduction.

* Expanding only projections whose source followed at least one other
  argument still exhausted the diagnostic budget at
  `ConLeche.Expr.fvarLeavesGoC_spec`.
* Keeping the instance annotation test alone passed that replay. On the
  100,000 declaration prefix, eight-worker elapsed seconds rose from
  17.68 to 17.84 and 15.78 to 16.71 with CPUs exchanged.
* Looking for another syntactic forall in the result type after peeling
  one binder for each lambda also passed that replay. This can recognize
  a function-valued field before its arguments are supplied. On the same
  prefix, elapsed seconds went from 17.09 to 16.76 and 17.83 to 15.77.
  CPU seconds went from 64.59 to 66.62 and 69.31 to 62.76.

The function-valued variant completed both full Mathlib pairs under the
same conditions as the instance trial.

| Load | Steps, millions | CPU s | Elapsed s | Peak RSS KiB |
| ---: | ---: | ---: | ---: | ---: |
| 38.36 | 470.67 → 462.05 | 476.06 → 467.82 | 90.82 → 88.49 | 4,964,108 → 5,036,596 |
| 43.64 | 470.86 → 462.19 | 392.76 → 395.08 | 78.41 → 78.38 | 5,028,572 → 5,067,140 |

In the second pair the elapsed difference was 0.03 seconds and CPU
time increased. I left all four variants out of the kernel.

### Predicting and forwarding application results

At `b3cf341` I measured how often the previous result for a function
would predict the next one. The diagnostic consulted separate tables
per value store after the normal application cache missed. It recorded
the candidate on entry and compared it to the actual result on return.
It cleared both tables at store resets. No prediction decided equality
or supplied a type.

Of 171,694,231 application misses on full Mathlib, 158,339,148 had a
constant head. One table kept the last application result per constant
name. Another added the value of the lowest numbered loose variable
read by the expression, using zero for closed expressions and wide
support masks. The counts include all eight workers. The last column
counts misses inside each successful prediction, including the miss
itself and counting overlapping subtrees only once.

| Candidate | Available | Correct value id | Misses covered |
| --- | ---: | ---: | ---: |
| Last result for the function | 150,789,833 | 28,922,714 | 33,409,277 |
| Function and local | 92,422,609 | 44,241,828 | 47,545,526 |
| Either correct | | 48,030,514 | 51,721,429 |

I then tried returning the predicted application only after matching
the exact head value including its universe levels, the argument count
and each argument value. The check used the current environment for
variables, evaluated constants and required a cache hit for other
arguments. I also tried two candidates per set with the most recent
first. Each trial still inferred the types of all arguments. The timing
trials used fixed tables with collision replacement, so the diagnostic
counts above measure the opportunity before conflicts and validation.

A separate trial forwarded a recently evaluated argument to the next
use from a 1,024-entry direct-mapped buffer. A hit required the same
expression, environment, substitution and store epoch. I tested both
scalar comparisons and a single 128-bit SIMD comparison of that key.
Another trial fused hashing with argument evaluation for constant
applications with at least three arguments in the stack buffer. It
waited until an intern miss to inspect whether the arguments contained
locals.

On the first 100,000 declarations each pair used eight workers per
process, with even and odd CPUs exchanged for the second pair. The
function-and-local, two-way, SIMD and fused trials ran on 0–15, the
others on 16–31. Each pair shared a 16 GiB limit with no swap.

| Trial | Elapsed s, first | Elapsed s, swapped | CPU s, first | CPU s, swapped |
| --- | ---: | ---: | ---: | ---: |
| Last result for the function | 16.78 → 15.85 | 15.99 → 15.73 | 65.42 → 59.81 | 67.00 → 61.00 |
| Function and local | 20.60 → 21.80 | 19.34 → 19.19 | 75.70 → 81.22 | 74.51 → 75.42 |
| Two ways per set | 20.23 → 22.09 | 19.89 → 19.77 | 71.51 → 77.69 | 69.52 → 77.84 |
| Exact result forwarding | 17.97 → 17.50 | 17.49 → 17.15 | 67.24 → 66.57 | 65.08 → 63.72 |
| Forward applications only | 18.13 → 18.18 | 15.81 → 15.83 | 62.31 → 62.13 | 58.34 → 55.71 |
| SIMD tag comparison | 21.07 → 21.64 | 19.51 → 19.57 | 69.88 → 71.47 | 68.64 → 71.38 |
| Compute hash during evaluation | 17.16 → 18.08 | 18.58 → 17.72 | 66.03 → 68.51 | 72.34 → 73.38 |

On full Mathlib the two most promising prefix results did not carry
over consistently. Each trial used two pairs on CPUs 16–31.
I discarded one earlier swapped pair for the function predictor and
both earlier prefix pairs for forwarding because they ran on the
same CPUs at the same time.
The tables show the replacements.

| Trial | Load | Elapsed s | CPU s | Peak RSS KiB |
| --- | ---: | ---: | ---: | ---: |
| Last result for the function | 34.31 | 86.71 → 92.16 | 461.04 → 508.02 | 4,970,288 → 4,989,916 |
| Last result for the function | 60.58 | 98.78 → 99.19 | 515.22 → 521.42 | 4,982,536 → 5,012,852 |
| Exact result forwarding | 69.02 | 96.76 → 96.43 | 476.15 → 484.64 | 5,005,368 → 5,020,640 |
| Exact result forwarding | 58.94 | 99.69 → 97.16 | 516.07 → 509.38 | 5,026,312 → 4,987,364 |

The forwarding trial saved 0.33 and 2.53 seconds on the full file.
CPU time rose in the first pair and fell in the second. A separate
instrumented replay saw 60,062,842 hits in 606,348,488 argument reads.
Only 207,905,725 reads were applications. Restricting the lookup to
those reads avoided probing for bound variables, constants and other
arguments, but did not improve elapsed time in either prefix pair.

I also counted the memory cleared by resetting the value intern table.
Across 6,649 resets on full Mathlib, including 48 compaction resets,
`_valSlots` clears accounted for 8,383,201,280 bytes. That is only
8.4 billion iterations even at one iteration per byte. It does not
explain the gap of hundreds of billions of retired instructions to the
Arena leader.

I left all of these trials out. Hardware instruction counts were
unavailable for this batch, and no full-file timing gain exceeded
the spread between the corresponding reference runs.

### Following a sequence of field selections

At `3f86556` I counted the work done to expose the target of a
projection on full Mathlib. For nested calls the outermost one gets
all the work. The counts stop before reducing the selected field.
The three rows after the first cover full reduction only.

| Target reduction | Calls | Application cache misses | Unfoldings |
| --- | ---: | ---: | ---: |
| Cheap | 5,847,749 | 717,783 | 14,494 |
| No constructor field found | 802,087 | 2,573,145 | 1,485,982 |
| Field found, target already reduced | 796,775 | 0 | 0 |
| Field found, target needed reduction | 3,637,439 | 38,257,295 | 9,135,333 |

The last row accounts for 22% of the 171,666,659 ordinary application
misses. I tried following successive projections back to the expression
that constructs the record, then evaluating only the field in demand.
I restricted this to full reduction outside scratch and direct
evaluation, when the target lacked a cached weak head normal form.
The trial recognized explicit projections and visible definitions
whose body projects from one of their arguments. It checked the
constructor's family, arity and field index at each step. Any remaining
projections went back on the result in their original order.

The first trial evaluated the selected expression directly against the
arguments. On full Mathlib it found a field in 3,586,235 of 7,870,319
attempts, made 996,914 additional selections and left at least one
projection on 720,447 results. It also accepted all 36,275 declarations
of con-leche with one worker under the same 23,068,981-step diagnostic
budget used for the earlier eager trial.

A second trial materialized the ordinary evaluation environment and
followed leading let bindings too. It found a field 4,494,410 times
and made 1,517,849 additional selections. Separate instrumented
replays of the reference and this trial gave the following counts.
Work distribution across eight workers varies slightly between runs.

| Operation | Reference | With let bindings |
| --- | ---: | ---: |
| Ordinary application misses | 171,743,437 | 156,887,329 |
| Open applications missed in reverse evaluation | 83,647,080 | 83,594,967 |
| Compound evaluations | 392,992,812 | 373,181,025 |
| Unfoldings | 26,365,675 | 21,501,077 |

Each uninstrumented pair ran on even and odd CPUs 16–31 with eight
workers per process, a shared 16 GiB limit and no swap. The second
pair exchanged CPUs. On the first 100,000 declarations the first
trial took 16.23 and 15.63 seconds against 17.03 and 15.71. A separate
trial borrowed the immutable slice of application arguments directly
in `ApplySpineFromPool` to avoid copying them. It took 18.77 and
20.88 seconds against 18.09 and 20.94. I dropped that change.

| Full Mathlib | Load | Elapsed s | CPU s | Peak RSS KiB |
| --- | ---: | ---: | ---: | ---: |
| Direct | 43.39 | 97.40 → 95.75 | 499.76 → 489.72 | 4,967,800 → 4,993,188 |
| Direct | 58.70 | 98.63 → 95.70 | 476.86 → 461.17 | 5,039,076 → 4,998,320 |
| With lets | 59.22 | 99.95 → 97.86 | 512.55 → 496.53 | 5,002,284 → 5,100,428 |
| With lets | 71.84 | 101.23 → 99.31 | 501.66 → 491.96 | 5,016,916 → 5,051,832 |

The second trial matched the published exit statuses, verdicts and
declaration counts on all 278 inputs after checking their SHA-256
digests. Both versions saved about 2% elapsed time. Without retired
instruction measurements I left both shortcuts out of the kernel.
I kept tests for nested projections through a let, both with a named
selector and with explicit projections. Both tests failed under each
of four separate faults in the prototype. The faults selected the
wrong row, selected the wrong column, read the wrong local and
unfolded an opaque constant.

### Reusing the insertion position after a cache miss

I tried carrying the first empty slot and table mask from a failed
open evaluation or checked inference lookup to the write. Nested
calls can grow the table or occupy the slot. If the mask changed,
the write recomputed the hash. Otherwise it resumed probing at
the saved slot, checking occupancy and all key fields as usual.

In a separate trial I dispatched applications directly from `Eval`
and entered the stack-checked evaluation path only after a cache
miss. Both trials used the 100,000 declaration prefix with eight
workers, a shared 16 GiB per pair and no swap. The first trial ran
on CPUs 16–31 and the second on 0–15, swapping CPUs for each repeat.

| Trial | Elapsed s, first | Elapsed s, swapped | CPU s, first | CPU s, swapped |
| --- | ---: | ---: | ---: | ---: |
| Saved slot | 16.56 → 17.00 | 16.94 → 16.44 | 66.28 → 70.20 | 71.90 → 66.27 |
| Direct application lookup | 17.37 → 17.50 | 15.03 → 15.22 | 67.65 → 63.60 | 61.27 → 61.07 |

Both trials accepted the prefix. Neither reduced elapsed time in
both pairs, so I left them out.

### How much can earlier argument comparisons save?

On full Mathlib I grouped the domain checks in the constant application
path of `InferApp` that uses a stack buffer. The counts start after the
argument's type has been inferred. They include instantiating the domain
when the initial structural comparison fails, then comparing the types.
An ordinary miss is a miss in `EvalApp`. A reverse miss is an open
application evaluated on a miss in `EvalRev`, where the arguments
supply the bound variables directly.

| Outcome or expected domain | Checks | Fuel | Ordinary misses | Reverse misses |
| --- | ---: | ---: | ---: | ---: |
| Initial structural match | 132,213,008 | 0 | 0 | 0 |
| Same value after instantiation | 2,669,820 | 228,981 | 487,709 | 2,043,583 |
| Bound variable | 1,551,173 | 42,873,840 | 14,521,154 | 65,332 |
| Forall | 2,363,619 | 28,069,623 | 16,347,240 | 130,586 |
| Constant application, same head value | 4,960,210 | 106,907,992 | 39,093,468 | 12,920,917 |
| Other constant application | 7,934,597 | 39,421,645 | 12,182,346 | 6,695,425 |
| Application of a bound variable | 227,211 | 4,942,610 | 3,326,749 | 283,605 |
| Other | 5,000,921 | 23,199,594 | 26,923 | 125 |
| Total | 156,920,559 | 245,644,285 | 85,985,589 | 22,139,573 |

A second instrumented run tried two extra matches after a structural
miss. It looked for a cached positive equality at a bound variable.
It also matched a variable supplying a partial application against
the head and leading arguments of a longer application. Both probes
were diagnostic only. The checker still evaluated and compared the
types normally.

| Match | Cases | Fuel | Ordinary misses | Reverse misses |
| --- | ---: | ---: | ---: | ---: |
| Cached equality only | 2,882,848 | 875,482 | 1,739 | 2,863,754 |
| Partial application only | 19,587 | 0 | 14 | 24,196 |
| Both | 1,071 | 2,201 | 52 | 1,700 |
| Neither | 21,808,122 | 244,775,799 | 86,007,530 | 19,256,255 |

Together these probes covered just 1,805 ordinary misses and under
0.4% of the fuel spent checking those domains. They reached about
13% of the reverse misses there. Most reverse misses occurred
elsewhere. In the first run, instantiating the resulting type after
the arguments took 61,650,470 of the 83,644,879 reverse misses across
the file. I left the structural comparison unchanged.

I also tried reusing the argument buffer in `EvalRevAppMulti` for
the values in that order. A second version additionally read bound
variables directly from the argument span and dispatched constants
directly to `EvalConst`, preserving the traversal count in both cases.
Each trial used two pairs on the 100,000 declaration prefix with eight
workers on even and odd CPUs in 16–31, a shared 16 GiB limit and no
swap. The second pair exchanged CPUs.

| Trial | Elapsed s, first | Elapsed s, swapped | CPU s, first | CPU s, swapped |
| --- | ---: | ---: | ---: | ---: |
| Reuse the buffer | 16.56 → 17.16 | 16.35 → 16.31 | 67.50 → 68.89 | 64.99 → 65.99 |
| Also read variables and constants directly | 16.77 → 16.82 | 15.14 → 15.73 | 59.56 → 58.75 | 63.40 → 64.30 |

All runs accepted the prefix. I dropped both changes.

### Checking a result type before building it

I followed application results from `InferApp` to the enclosing
argument check at `a11cad3`. Both ends used the fast constant path
with a stack buffer. On full Mathlib, 23,813,514 calls consumed all
the supplied arguments and had an application as the remaining type
expression. Instantiating these types accounted for 61,197,654 open
application misses in `EvalRev`. Of these calls, 20,789,211 returned
to a domain check on that same path. Here is where the result was
used immediately.

| Expected domain | First structural match | Results | Reverse misses building the results |
| --- | --- | ---: | ---: |
| Application | Yes | 14,088,516 | 26,664,969 |
| Application | No | 3,823,156 | 18,352,605 |
| Bound variable | Yes | 2,362,788 | 5,038,799 |
| Bound variable | No | 469,301 | 2,155,106 |

The other domains accounted for 45,450 results. These counts cover
only new inferences, excluding reads of an already inferred type.

In a second run I tagged cache entries on insertion, using the same
tag for the exact and support-based copies of a result. I recorded
reads after the visibility and universe checks. Of 14,082,557 direct
application matches, 4,195,706 results were read again a total of
13,868,297 times. Building those reused results accounted for 7,014,778
of the 26,652,594 reverse misses in this group.

I tried passing the expected type down when its value was already
available. If the result expression matched that value in the callee's
argument environment, the trial returned the existing value. The
caller still compared the result with its domain.

I also tried comparing two application expressions directly, each
with its own arguments and universe substitution. The check compared
constant heads by name and instantiated level list, matched arguments
in order from the end, and looked up bound variables in the appropriate
argument span. When that failed the ordinary inference and comparison
ran. Each argument still underwent type checking.

On a separate full run I used the comparison only as a prediction
and let the usual code decide every case. Of 17,919,015 attempts,
13,408,779 predicted a match. Every prediction agreed with the
existing structural check after evaluation. Those results took
96,539,019 calls to `EvalRev`, including 24,293,349 open application
misses, but only 9,015 ordinary application misses. All three
instrumented runs accepted the file. These measurements give the
work in the predicted cases before paying for the comparison or
repeating any uncached inference.

I then tried using a successful match to finish the check without
producing a value to cache. In the first pair this raised the work
on the prefix from 47.42 to 51.33 million steps. With CPUs exchanged
the increase was from 47.44 to 51.34 million. I tried three ways
of restricting these comparisons.

- A bit per expression id modulo 524,288 permitted just the first
  attempt in a session. Collisions disabled the shortcut.
- A second version tried the comparison only when the argument
  expression immediately preceded its enclosing application in
  the arena.
- The loader marked open applications used exactly once as an
  operand during bulk application loading. I tried comparing just
  those expressions. A single edge in the file can still have
  many uses while checking a shared parent.

All pairs below checked the 100,000 declaration prefix with eight
workers per process, exchanging even and odd CPUs in 16–31 for
the second pair. The adjacent-id trial used 0–15 instead. Each
pair shared a 16 GiB limit without swap.

| Trial | Elapsed s, first | Elapsed s, swapped | CPU s, first | CPU s, swapped |
| --- | ---: | ---: | ---: | ---: |
| Pass down a value | 19.62 → 19.14 | 16.62 → 16.84 | 66.85 → 65.92 | 62.23 → 63.92 |
| Compare expressions | 20.99 → 20.81 | 20.95 → 21.59 | 74.28 → 73.42 | 70.42 → 71.65 |
| First visit only | 18.08 → 16.51 | 15.34 → 17.78 | 72.81 → 67.96 | 62.22 → 69.28 |
| Adjacent expression ids | 15.79 → 16.54 | 15.22 → 15.11 | 61.04 → 65.09 | 63.44 → 60.37 |
| One use as an operand | 18.36 → 18.37 | 18.46 → 17.54 | 71.07 → 69.65 | 71.25 → 69.03 |

A small shared proof demonstrates the risk. Let `P : Prop → Prop`
and `join : (x : Prop) → P x → P x → P x` be axioms. Starting with
`h : P x`, build each layer as `join x previous previous`, referencing
the same proof twice. With a fixed `x` and `h` the proof is closed.
Abstracting them gives the open case. I counted the increase in
`FuelBurned` for the declaration alone.

| Layers | Closed, reference | Closed, compare expressions | Open, reference | Open, compare expressions |
| ---: | ---: | ---: | ---: | ---: |
| 6 | 21 | 192 | 15 | 67 |
| 8 | 27 | 768 | 19 | 259 |
| 10 | 33 | 3,072 | 23 | 1,027 |
| 12 | 39 | 12,288 | 27 | 4,099 |
| 14 | 45 | 49,152 | 31 | 16,387 |

The unrestricted version repeated both subproofs at every level.
Limiting comparison to a first visit brought the two 14-layer counts
down to 84 and 55. The new tests check that both 12-layer cases take
fewer steps than there are leaves in the fully expanded tree. They
both failed on the unrestricted comparison and passed on the reference.

The loader variant was the only one to use less CPU time in both
prefix pairs. I repeated it on full Mathlib with the same setup.

| Load | Elapsed s | CPU s | Peak RSS KiB |
| ---: | ---: | ---: | ---: |
| 45.91 | 92.14 → 97.99 | 475.09 → 469.76 | 5,022,136 → 5,084,028 |
| 48.36 | 96.45 → 97.49 | 520.61 → 511.55 | 5,007,696 → 5,077,584 |

All four runs accepted Mathlib. Elapsed time, peak memory and
checker steps rose in both pairs. The CPU time differences were
smaller than the spread of the reference runs. Hardware instruction
counts were unavailable. I left all five variants out.

I also tried calling the ordinary application comparison early
for equal-length applications headed by the same visible inductive
constant with the right number of universe levels. An unsuccessful
comparison fell through to the usual rule order. On the same prefix
on CPUs 0–15, steps fell from 47.49 to 46.57 million and 47.53 to
46.58 million. Elapsed seconds went from 17.76 to 18.41 and 18.13
to 17.87. CPU seconds rose from 68.89 to 70.90 and 69.92 to 71.39.
I dropped the change.

### How much conversion work repeats across value stores?

At `544f90d` I instrumented `IsDefEq` on full Mathlib with eight
workers. After the ordinary identity and cache checks missed, I
looked for the same unordered pair of structural digests in a table
shared by the process. I recorded successful comparisons that
completed without an absent declaration read. The table classified
work only. The kernel ran every comparison as usual.

Each digest followed the application arguments, projection indices
and targets, the names and universe levels of constants, literals
and the types and positions of locals. For closures it included the
body expression id, captures and universe substitution. I memoized
digests separately in each value store and cleared them on reset
and scratch compaction. A pair of 64-bit digests cannot establish
equality. Local contexts, expression ids and the declarations visible
at each point can differ across checks. The figures below estimate
the opportunity before checking those conditions or paying for a cache.

There were 8,634,782 outer comparison misses, consuming 321,717,334
of 470,961,209 checker steps. They included 117,845,768 of 171,688,729
ordinary application misses. I classified a repeat by the most recent
store and session to report success. Only the outermost repeat along
each call path contributed to the table. Open means that at least one
of the two values was marked open.

| Previous success | Values | Repeats | Steps | Ordinary misses |
| --- | --- | ---: | ---: | ---: |
| Same session | Closed | 21,895 | 528,347 | 3,729 |
| Same session | Open | 73,345 | 195,082 | 54,030 |
| Earlier session of this store | Closed | 129,023 | 7,738,312 | 1,266,060 |
| Earlier session of this store | Open | 343,081 | 6,226,328 | 3,136,194 |
| Other store | Closed | 1,080,512 | 58,671,178 | 8,805,648 |
| Other store | Open | 2,177,874 | 35,437,548 | 17,878,380 |

The last four rows account for 22.9% of all steps and 18.1% of
ordinary application misses. These are work counts. They say
nothing directly about retired instructions. The normal comparison
never returned false on a predicted match in this run. A separate
diagnostic omitted local types and treated all universe parameter
names alike. Including nested predictions, the checker returned
false 902 times within a session, 61,624 times across sessions in
one store and 492,737 times after a match in another store. Both
runs accepted Mathlib.

I repeated the first experiment, restricting both reads and writes
to workers in the same freeze of the environment, with the same
validated built-ins and a previous visibility bound no higher than
the current one. I excluded direct checks and scratch stores and kept
the earliest visibility bound for each pair. Across sessions and
workers there were 3,074,758 outermost matches accounting for
90,911,652 of 470,856,908 steps (19.3%) and 26,252,746 of 171,703,615
ordinary misses (15.3%). No match disagreed in this run. I left out
cross-worker reuse. Even under these restrictions, a hit would need
an exact comparison of the values and their contexts.

In another run I grouped the cross-session matches by the heads of
the two values. Among closed pairs, two sorts accounted for 277,375
matches and 18,475,922 steps without a single ordinary application
miss. This suggested looking directly at universe comparison.

### Finding a universe split without searching the level again

I tried a 4,096-slot direct-mapped cache in each value checker. It
stored an unordered pair of distinct level ids in one 64-bit word
only after a successful comparison. In a separate run I repeated
every comparison, including the predicted hits. The checker agreed
on all 194,957 hits for sorts and 664,176 for constant universes.
These hits accounted for 10,604,316 and 10,424,752 steps respectively.

The second trial recorded the first split at level construction,
as described in [design §2](design.md#2-terms-and-levels). Even
without the cache this removes a quadratic search. To compare the
last of 128 parameters with their normalized maximum, the old code
repeatedly searched the shrinking tree for an `imax` before applying
the maximum rule. It took 17,019 steps after normalization. The new
code visits each of the 255 nodes once. Splitting itself can still
take exponential work in the number of independent parameters.

I ran each trial beside the reference with eight workers each, then
swapped their even and odd CPUs. The cache and split trials used
16–31 and the combined trial used 0–15. Each pair shared a 16 GiB
limit with swap disabled. The split and combined trials ran
concurrently on disjoint CPU sets.

| Trial | Load | Steps, millions | CPU s | Elapsed s | Peak RSS KiB |
| --- | ---: | ---: | ---: | ---: | ---: |
| Cache | 48.93 | 470.95 → 449.56 | 499.57 → 447.62 | 100.30 → 85.86 | 4,992,876 → 5,009,772 |
| Cache | 43.56 | 470.90 → 449.99 | 453.72 → 466.34 | 84.71 → 87.80 | 4,989,244 → 5,003,340 |
| Split | 39.88 | 470.84 → 438.27 | 511.95 → 494.14 | 95.91 → 92.91 | 4,983,260 → 4,974,192 |
| Split | 55.01 | 470.82 → 438.05 | 534.38 → 529.49 | 107.09 → 106.99 | 4,984,652 → 5,007,172 |
| Both | 40.45 | 470.81 → 433.41 | 514.24 → 525.86 | 97.77 → 100.38 | 5,009,692 → 5,020,152 |
| Both | 57.00 | 470.71 → 433.20 | 532.90 → 526.16 | 101.96 → 103.03 | 4,984,144 → 5,035,596 |
| Final | 56.34 | 470.76 → 438.16 | 505.75 → 505.61 | 97.60 → 99.66 | 5,015,688 → 5,029,476 |
| Final | 63.80 | 470.84 → 438.31 | 456.19 → 439.33 | 93.75 → 86.07 | 5,040,832 → 5,053,948 |

I kept just the precomputed split. The final version reads the
children once to collect both flags and the split id and costs four
extra bytes per level. Its paired runs used CPUs 0–15. On Mathlib
the work reduction is consistent. Elapsed times vary too much to
infer a whole-file speedup. In separate instrumented runs I summed
elapsed time across workers inside the two universe comparison
sites in the value checker. The reference spent 4.43 and 3.98 seconds
there, the combined trial 2.12 and 1.53. These intervals include
descheduling. Even saving every comparison would cover only a small
part of the run. I could not measure retired instructions for these
trials.

To isolate the effect of the split lookup, I timed the comparison
from the regression test on CPUs 16 and 17, exchanged in the second
pair. For each size I constructed a maximum of distinct parameters
in increasing id order, normalized it once, checked the last parameter
against it with a step counter and warmed up with eight more calls.
For a maximum of size `n`, I timed `262144 / n` calls to `Leq`
without a counter and with tiering disabled. Times below are
microseconds per comparison. They exclude building and normalizing
the levels.

| Parameters | Steps | First pair, µs | Second pair, µs |
| ---: | ---: | ---: | ---: |
| 8 | 99 → 15 | 4.04 → 1.41 | 4.41 → 1.44 |
| 32 | 1,179 → 63 | 47.37 → 5.87 | 53.53 → 5.93 |
| 128 | 17,019 → 255 | 669.59 → 23.74 | 572.08 → 23.88 |
| 512 | 264,699 → 1,023 | 9,693.73 → 97.81 | 12,362.08 → 96.13 |
| 1,024 | 1,053,691 → 2,047 | 46,494.02 → 195.27 | 47,146.67 → 193.34 |

Two fork tests use the same numeric ids for different expressions.
Ignoring a split in the right branch of a maximum failed both tests.
Dropping it at a successor passed the case where the successor wraps
the maximum. The checker can strip that successor first. Distributing
the successor over both branches exposed the fault.

All 278 input hashes, exit codes and reported counts agreed with
the published Diesis results at Arena revision `f4fb1316`. All eight
libraries passed under a 16 GiB limit with swap disabled. The Mathlib
replay checked 714,712 declarations with four axioms and zero failures
or declines. It took 99.02 seconds on eight CPUs and peaked at
5,011,648 KiB RSS. Release builds of all three Lean profiles had
zero warnings and passed 1,880 tests each. The suppression check passed.

### Repeated partial applications during inference

In a separate diagnostic at `544f90d`, I recorded the last environment
for each proper application prefix after checking the corresponding
argument on the fast constant path. I cleared the table whenever the
value store reset. The probe was restricted to checked inference
without universe substitution, outside scratch and direct calls.
It chose the longest previously recorded prefix whose environment
agreed on every variable the prefix uses. The checker still verified
the entire application. This estimate ignores the cost of checking
visibility and universe declarations and of retaining argument values.

On full Mathlib, 11,123,768 of 42,197,351 calls found such a prefix.
Counting the covered argument checks only once along a nested path
gave 28,358,027 arguments, 14,742,194 of 470,853,461 steps (3.1%) and
185,586 of 171,705,413 ordinary application misses (0.11%). Those
prefixes accounted for just 248 definition unfoldings. I left out
the extra table.

### Sharing delayed arguments with ordinary evaluation

At `8e6cc38` I revisited the delayed argument trial. I wanted to
know whether a single cache entry could serve both ordinary evaluation
and a request that could wait. [Kefir's evaluator](https://github.com/dmitrykorolev/kefir/blob/ab4ae3149a11333bb8fa207de5956d46c2b79d7e/src/check/environment/kernel/eval.rs)
uses this approach. I tried storing a pending application in the open
evaluation cache, using its existing expression, environment and
universe substitution checks. The first strict read evaluated it and
saved its result in the pending node. The trial kept these nodes within
one value store and excluded scratch evaluation and direct calls.
Argument type checking still ran.

On the first 100,000 declarations, I delayed open applications supplied
to constant heads in open environments. Of 13,239,094 pending entries,
2,590,075 never ran. The result depended strongly on the effective
universe substitution. With an empty substitution just 185,983 of
4,229,789 went unused (4.4%). With a nonempty one the fraction was
2,404,092 of 9,009,305 (26.7%). Different pending expressions can
stand for the same value. The number of attempts to compare arguments
of a common definition rose from 1,460,683 to 6,197,837. Unfoldings
rose from 3,056,536 to 4,459,428 and total fuel from 44.53 to 63.28
million steps. Both runs accepted the prefix.

I then restricted the trial to fully supplied constructors with more
than one field, on the path for three to 32 arguments under a nonempty
substitution. I tested three versions.

- **Fields** kept the parameters eager and used the shared pending
  nodes only for open applications in field positions.
- **Packed** delayed every argument of an open constructor application
  in an open environment. It stored the environment and substitution
  once per constructor and used tagged offsets into the argument pool.
  Each offset located either the expression to evaluate or its result.
- **Open parameter** used the first representation, required visible
  constructor metadata and delayed fields only when a parameter value
  already made the constructor open. Otherwise, even a closed result
  could be marked open just because some unrelated binding was open.

On full Mathlib the first version created 14,020,299 pending entries
and left 8,312,981 unused. The packed version stored 33,203,450
argument positions across 5,535,181 constructors. Only 11,458,815
positions were read, with another 7,096,604 reads of those positions.
Of the 19,268,797 application arguments, 6,711,900 were read.

| Full file, eight workers | Ordinary application evaluations on misses | Reverse application misses | Unfoldings |
| --- | ---: | ---: | ---: |
| Reference | 171,660,347 | 83,642,466 | 26,355,153 |
| Fields | 161,704,965 | 83,634,332 | 26,380,566 |
| Packed | 157,298,008 | 83,622,371 | 26,380,931 |

The counts came from separate instrumented builds. For timing, each
pair ran simultaneously on disjoint sets of eight CPUs with a shared
16 GiB limit and no swap, exchanging even and odd CPUs in the second
run. Fields used CPUs 16–31 and Packed used 0–15. I ran Open parameter
first on 16–31 and then on 0–15.

| Trial | Load | Steps, millions | CPU s | Elapsed s | Peak RSS KiB |
| --- | ---: | ---: | ---: | ---: | ---: |
| Fields | 32.68 | 438.08 → 438.93 | 436.30 → 427.94 | 83.59 → 82.67 | 5,038,444 → 5,078,252 |
| Fields | 38.29 | 438.34 → 438.89 | 480.74 → 470.87 | 92.21 → 88.72 | 4,980,356 → 4,997,888 |
| Packed | 37.54 | 438.47 → 439.25 | 462.47 → 462.33 | 87.80 → 87.81 | 4,985,740 → 5,062,444 |
| Packed | 46.70 | 437.99 → 439.29 | 463.93 → 449.75 | 88.87 → 87.62 | 5,041,248 → 5,118,388 |
| Open parameter | 46.76 | 438.45 → 438.83 | 418.55 → 400.05 | 81.34 → 80.13 | 4,998,336 → 5,052,088 |
| Open parameter | 39.96 | 438.36 → 438.64 | 418.66 → 407.66 | 81.13 → 79.91 | 5,018,424 → 5,058,484 |
| Open parameter | 37.28 | 438.10 → 438.70 | 430.20 → 419.21 | 83.08 → 80.82 | 5,058,980 → 5,025,800 |
| Open parameter | 38.94 | 438.35 → 438.63 | 413.98 → 439.53 | 81.72 → 84.68 | 5,006,600 → 4,993,960 |

All timed pairs accepted Mathlib. Open parameter also accepted
con-leche in 17.17 seconds. On CPUs 0–15 the elapsed and CPU time
differences reversed sign after the swap. Even the largest reduction
in ordinary application misses (8.4% with Packed) left almost all
reverse misses in place and increased the step count. I dropped all
three trials. The small timing differences do not justify teaching
every consumer of an argument list, including recursor reduction and
scratch storage, how to handle pending entries. I could not measure
retired instructions for these trials.

### Passing a window of bound variables

Some applications take consecutive bound variables in the same order
as their values in the reverse environment. A slice of that environment
can serve as the argument list, much as a register window can pass
arguments to a callee. I counted argument positions on full Mathlib
with eight workers. The last two columns count positions only when
the entire list has the indicated property. Consecutive indices
descend in application order. A single variable qualifies.

| Path | Lists | Positions | Bound variables | All variables | Consecutive variables |
| --- | ---: | ---: | ---: | ---: | ---: |
| Constant head, ordinary evaluation | 158,315,690 | 606,461,396 | 340,948,434 | 185,062,254 | 97,858,697 |
| Reverse evaluation | 63,244,396 | 219,526,162 | 143,353,009 | 81,305,560 | 41,620,723 |
| Application inference | 52,424,888 | 183,058,270 | 73,941,394 | 29,328,512 | 12,952,839 |

The counts cover the paths for up to 32 arguments, starting at two
for reverse evaluation. Reverse evaluation and inference include
all head kinds. Inference can stop at a cached prefix.

In the reverse evaluator I tried passing the slice directly for
constant heads, checking bounds and order and preserving the traversal
charge. The 19.0% in the last column for that evaluator is an upper
bound on eligible positions before checking the head. On the first
100,000 declarations, eight workers exchanged even and odd CPUs in
16–31 as above. At loads 37.26 and 39.07, elapsed seconds went from
15.30 to 15.95 and from 15.52 to 15.46. CPU seconds went from 59.84
to 60.31 and from 61.79 to 61.62. Both pairs accepted the prefix.
I dropped the extra scan.

### How often closures capture the same bindings

[Lean.jl](https://github.com/tani/Lean.jl/blob/3b04e6eb00129ae84e9868561b979ae11b3081d8/src/evaluate.jl#L227)
remembers the result of trimming a linked environment, including
each suffix. I counted repeated pairs of environment id and variable
mask in `TrimEnvByMask`, clearing the sets with the store epoch.
For the suffix count I advanced one link at a time, stopping at a
frame. I counted only the first repeated suffix of each request,
including an exact repeat at the start.

On full Mathlib, 13,676,399 of 47,115,602 requests repeated exactly.
They covered 97,667,161 of 322,982,463 binding positions. Allowing
suffix matches raised those figures to 31,650,673 requests and
181,923,365 positions. Summing elapsed intervals around the original
trim operation across eight workers gave 13.00 seconds. That includes
clock overhead and descheduling, and the preceding probe can warm the
data. The instrumented run took 93.11 seconds elapsed and 496.96 CPU
seconds. I left out the extra table. A suffix hit would still have to
combine the saved bindings with the prefix in our flat frames.

### Do the two evaluators reconstruct the same applications?

I added a process-wide observation table with 2²⁵ slots, replacing
on collision. The key was a 64-bit digest of the expression id,
the effective universe substitution and the values of the variables
used by that expression. I hashed values as in the conversion
experiment above. I sampled misses with narrow variable masks,
excluding scratch and direct checks. The ordinary and reverse
evaluators both continued to compute their answers. I compared a
digest of each result with the one recorded for the same key.

On full Mathlib with eight workers I sampled 167,578,568 ordinary
and 83,556,576 reverse misses. There were 115,881,138 matching keys,
including nested matches. All matched the earlier result digest.
To estimate the work under them, I counted the outermost match on
each call path and included the miss itself. A session ends when a
value store resets. Different sessions include different workers.

| Previous and current sessions | Outermost matches | Ordinary misses covered | Reverse misses covered | Checker steps covered |
| --- | ---: | ---: | ---: | ---: |
| Same | 27,983,244 | 11,992,696 | 40,556,001 | 1,046,663 |
| Different | 30,219,195 | 53,551,510 | 15,196,319 | 4,463,618 |

That covers 47.5% of 255,254,775 application misses but only 1.26%
of 438,153,892 checker steps. Many evaluations charge traversal
separately. Neither measure predicts the retired instruction count.
A digest match cannot establish equality. Sharing across sessions
would also need a way to validate scope and visibility and to represent
results whose original store has been reused. I kept this table
strictly diagnostic.

Within one session the largest group was a reverse evaluation
repeating another reverse evaluation. Those outer matches covered
38,907,253 reverse misses. I tested a direct-mapped table per store
that handled the entire narrow variable mask. The key included the
store epoch, expression id, effective substitution id and every
referenced argument value in mask order. Indexing by the expression,
substitution and first used value left the full comparison for hits.

The instrumented trial accepted full Mathlib. It had 23,105,416 hits
and cut reverse application misses from 83,642,466 to 43,527,566
(48.0%), including nested calls avoided. Ordinary misses went from
171,660,347 to 171,535,285. Of the hits, 22,973,832 needed at most
12 captured values. I also tried fitting each entry into 64 bytes
by keeping four words for the key metadata and result, and twelve
for captures. Larger sets of captures took the existing path.

For timing I removed the counters. Each pair shared 16 GiB with no
swap and ran eight workers per side, exchanging even and odd CPUs
on the second run. The 144-byte entries used CPUs 16–31 and the
64-byte entries used 0–15. The full-file trials overlapped on
different CPUs.

| Entry and input | Load | Steps, millions | CPU s | Elapsed s | Peak RSS KiB |
| --- | ---: | ---: | ---: | ---: | ---: |
| 144 B, 100k | 65.14 | 44.49 → 44.48 | 71.82 → 72.63 | 20.28 → 21.09 | 1,125,512 → 1,143,344 |
| 144 B, 100k | 69.89 | 44.52 → 44.57 | 74.12 → 69.45 | 19.98 → 19.48 | 1,128,956 → 1,151,112 |
| 144 B, full | 72.44 | 437.81 → 437.81 | 517.49 → 518.95 | 111.78 → 115.86 | 4,973,620 → 5,018,140 |
| 144 B, full | 78.91 | 437.90 → 438.01 | 529.21 → 513.70 | 111.24 → 110.22 | 4,998,648 → 5,005,472 |
| 64 B, full | 71.04 | 437.95 → 437.93 | 541.76 → 544.75 | 119.50 → 120.46 | 5,020,964 → 4,959,172 |
| 64 B, full | 88.15 | 438.05 → 437.97 | 530.69 → 518.92 | 113.56 → 111.36 | 5,038,772 → 4,969,336 |

Every pair accepted its input. For each table layout the CPU and
elapsed differences changed sign when the CPUs were exchanged.
I left out both versions. The reduction in reverse misses alone
does not establish an instruction saving. Hardware counters were
unavailable for these comparisons.

### How much evaluation consists of constant applications?

At `00afef5` I counted a tree if every application in it had a
constant head and its leaves were constants, bound variables, sorts
or literals. Such a tree can be evaluated without deciding whether
to apply a lambda at each node. It still needs the values of its
variables and the universe arguments of its constants.

On full Mathlib, 196,049,670 of 255,330,831 application misses
(76.8%) qualified on parallel workers. I counted only applications
with a narrow variable mask and excluded direct and scratch checks.
That included 122,016,162 ordinary and 74,033,508 reverse evaluations.
Only 2,955,060 qualifying requests had no captured variables.
In total the requests captured 671,061,737 values, counting each
used variable once per request.

I repeated the process-wide digest experiment for these trees. Both
the environment freeze and the set of validated built-ins had to
match. A previous entry needed a visibility bound no later than
the current bound. Among matching keys I kept the earlier bound.
The checker evaluated every tree. None of the 97,079,484 matching
keys led to a different result digest. These are diagnostic counts
only. Equal digests cannot authorize reuse.

I measured allocations by subtracting the starting value and argument
pool counts from the ending counts at each outermost match. A new
root means its id was allocated during the call. Nested misses are
included once in the work columns.

| Previous session | Outermost matches | Ordinary misses | Reverse misses | New values | New argument slots | New roots |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Same | 13,821,040 | 6,933,904 | 21,994,307 | 0 | 0 | 0 |
| Different | 37,368,417 | 42,120,255 | 29,563,660 | 33,506,350 | 76,463,098 | 13,032,852 |

The cross-session matches used 89,156,332 captures. A shared cache
would need to validate those captures and remap returned values
to the current store. In 30,723,349 of the matches the result was
open. I tried specializing the evaluator locally instead.

I recorded the arity of qualifying applications during bulk loading,
using the byte that normally holds binder information. Zero meant
use the original path, including for arities that did not fit. Both
evaluators retained their own memo checks. The ordinary evaluator
could dispatch nested applications directly. The first trial read
arguments from last to first, filling the value array as it went.
The second collected argument ids and evaluated them in source order.
On the prefix the first trial exposed the marker in the raw binder
field. The remaining packed trials used a property to hide the
marker from callers, a change to the binary interface.
A separate trial used no metadata and evaluated arguments of
constant heads from last to first, falling back to a rented buffer
for long lists.

I also tried a separate array of arity bytes in each block of loaded
terms. The workers read those arrays from the frozen arena. This kept
the original node fields and required a second read to find an arity.

I timed each trial against the same Release build on the first
100,000 declarations or all of Mathlib. Each pair ran concurrently
on disjoint sets of eight CPUs with a shared 16 GiB limit and no
swap. I exchanged even and odd CPUs in the second run. The packed
right-to-left trials ran on CPUs 16–31 and the others on 0–15.
Some pairs overlapped on different CPUs. Elapsed time includes the
reader, whose own elapsed time appears in the last column.

| Trial | Load | Steps, millions | CPU s | Elapsed s | Peak RSS KiB | Read s |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Packed, reverse order, 100k | 30.31 | 44.56 → 44.68 | 65.17 → 61.78 | 15.65 → 15.44 | 1,141,504 → 1,180,972 | 3.6 → 3.4 |
| Packed, reverse order, 100k | 30.94 | 44.53 → 44.64 | 67.45 → 60.86 | 16.49 → 16.53 | 1,139,300 → 1,212,740 | 3.5 → 3.7 |
| Packed, source order, 100k | 39.59 | 44.57 → 44.56 | 70.09 → 71.95 | 17.14 → 17.96 | 1,138,096 → 1,135,424 | 3.8 → 4.2 |
| Packed, source order, 100k | 43.44 | 44.59 → 44.56 | 69.57 → 69.44 | 17.66 → 16.65 | 1,153,732 → 1,132,116 | 5.0 → 3.8 |
| Packed, reverse order, full | 49.21 | 438.40 → 438.07 | 476.63 → 445.85 | 90.31 → 88.20 | 5,007,808 → 5,026,608 | 20.5 → 22.0 |
| Packed, reverse order, full | 48.73 | 438.29 → 438.27 | 481.42 → 463.21 | 92.06 → 91.01 | 4,985,848 → 5,046,188 | 20.3 → 19.8 |
| Packed, reverse order, full repeat | 47.73 | 438.11 → 438.26 | 466.82 → 498.55 | 91.91 → 102.60 | 4,996,228 → 4,995,404 | 21.1 → 27.1 |
| Packed, reverse order, full repeat | 52.46 | 438.18 → 438.18 | 475.21 → 408.09 | 89.91 → 83.01 | 4,999,776 → 4,963,628 | 20.1 → 20.6 |
| No metadata, full | 49.81 | 438.49 → 438.17 | 487.90 → 489.83 | 95.85 → 97.40 | 5,018,328 → 4,992,980 | 23.2 → 24.0 |
| No metadata, full | 52.54 | 438.30 → 438.45 | 498.66 → 498.87 | 96.00 → 98.22 | 5,045,560 → 5,044,368 | 20.9 → 23.8 |
| Separate array, full | 42.83 | 438.30 → 438.16 | 415.29 → 442.97 | 85.48 → 87.75 | 5,001,540 → 5,154,992 | 22.5 → 22.3 |
| Separate array, full | 40.73 | 438.22 → 438.07 | 432.17 → 414.17 | 83.09 → 82.70 | 5,028,656 → 5,125,036 | 18.6 → 21.5 |

All pairs accepted their inputs. The first two full runs of the
packed trial saved 6.5% and 3.8% of CPU time. On repetition, CPU
time increased by 6.8% and fell by 14.1% with the CPUs swapped.
The separate array added 94–150 MiB of peak RSS. The version without
metadata took longer in both pairs. I could not measure retired
instructions. I left out all three representations given the mixed
timings and the extra work needed to establish the effect of changing
argument order on errors, stack use and resource accounting.

### Which proof operations account for checking time?

On full Mathlib at `d6c7dfa` I timed 714,690 ordinary declarations
on eight workers, including session setup. Of 417.62 summed worker
seconds, 376.86 went to theorems. Statements across all kinds took
78.89 seconds, included in the total. I grouped declarations in
source order by the expression ids of the statement and body,
separating theorems from other declarations. The 59,923 later
occurrences cost only 5.23 seconds (1.25%). Even grouping by tree
shape, ignoring names, levels, variable and field indices and literal
payloads, gave 210,331 later occurrences costing 27.58 seconds.
These groups ignore context and cannot justify reusing a verdict.

For 51,993 bodies the first operation after the leading lambdas was
`Eq.mpr`. Their declarations cost 61.75 seconds including all subterms.
A second run timed individual calls to `InferApp` by the syntactic
head. I subtracted inference of immediate arguments and nonconstant
prefixes and excluded the large-spine fallback from the times. The
comparison column includes structural matching, instantiating the
expected domain when needed and testing definitional equality.

| Head | Calls, millions | Time after subtraction, s | Of which comparisons, s |
| --- | ---: | ---: | ---: |
| All | 52.42 | 413.38 | 247.88 |
| `congrArg` | 0.98 | 23.43 | 16.16 |
| `id` | 0.49 | 17.16 | 16.11 |
| `Eq.trans` | 0.71 | 14.75 | 9.02 |
| `Eq.mpr` | 0.34 | 6.56 | 4.27 |

These are sums of elapsed intervals. They include descheduling and
instrumentation, which differed between runs. In the second run
comparisons took 60% of the measured time across heads. Even the
largest single head accounted for under 6%. I tested a layout change
that affects the values used by all these comparisons.

Both trials reused the unfolding slot for binder domains, since only
constants and applications need an unfolding result. One kept a
16-byte value and a separate 16-byte memo. The other stored both in
a single 32-byte record. The reference uses 20 and 16 bytes respectively.
Each trial ran beside the reference with eight workers per process
under a shared 16 GiB limit with swap disabled. The separate arrays
ran on CPUs 16–31 and the combined record on 0–15, concurrently.
The second pair exchanged even and odd CPUs in each set.

| Layout | Load | Steps, millions | CPU s | Elapsed s | Peak RSS KiB | Read s |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Separate | 63.45 | 437.83 → 437.94 | 543.37 → 539.19 | 122.88 → 122.36 | 4,990,560 → 5,018,712 | 28.4 → 29.0 |
| Separate | 102.13 | 437.89 → 437.95 | 539.05 → 532.17 | 119.15 → 117.74 | 5,061,804 → 5,027,776 | 28.6 → 28.2 |
| Together | 71.18 | 437.98 → 437.96 | 544.94 → 544.30 | 121.38 → 118.47 | 5,006,560 → 4,959,348 | 29.2 → 28.8 |
| Together | 100.79 | 438.10 → 437.78 | 532.34 → 525.02 | 117.76 → 115.84 | 4,990,884 → 5,020,352 | 28.6 → 28.3 |

All eight runs checked 714,712 declarations with four axioms, zero
failures and zero declines. The combined record saved 1.6–2.4% of
elapsed time, less than the 3.0% spread between its reference runs.
Neither layout consistently reduced peak RSS. I could not measure
retired instructions. I kept the existing representation, which
keeps immutable forall domains independent of the unfolding cache.

### How many fields does a proof read?

On full Mathlib at `fc52b85`, I counted distinct field selections per
constructor value within each value store, at session resets and
scratch compactions. Of 6,316,884 values with a successful projection,
5,609,350 supplied just one distinct field. Altogether 8,305,973
projections selected 7,215,592 distinct fields out of 18,990,604.

I also recorded the call tree for ordinary application evaluation
and replayed it off the checking path. The completed sessions covered
171,102,342 of 171,601,078 misses. Removing parameter and unselected
field subtrees of projected constructors on the constant fast path
left 17,957,060 misses unreachable. Following each surviving cache
hit back to the most recent miss returning that value reduced this to
16,467,389. Retaining every argument when another call to `Whnf`
also returned the constructor left 16,389,248 (9.58%). This estimates
the opportunity. Different expressions can produce the same value,
and the trace does not model all uses outside ordinary evaluation.
The checker still performed every evaluation.

I tried recognizing definitions of the form `fun x₀ … xₙ => xᵢ.field`
at the point where reduction already unfolds them. The trial read
the source argument directly, built a projection and applied any
trailing arguments. It kept partial applications and opaque constants
on the normal path. A second trial combined this with the earlier
field selection through let bindings. Each worker remembered the
decoded selector and the syntax of the requested field, checking the
visible declaration or constructor and the arena epoch on reuse.
The combined trial accepted con-leche in 18.63 seconds on eight CPUs.

I separately counted 256,900,266 requests to intern applications.
Only 6,887,323 extended an existing application. The prefix supplied
26,655,182 of 897,259,479 argument positions. I tried an incremental
CRC32C hash as in
[Lean.jl](https://github.com/tani/Lean.jl/blob/3b04e6eb00129ae84e9868561b979ae11b3081d8/src/evaluate.jl).
The trial hashed just the added arguments, compared both ranges
exactly and copied them only on insertion.
The trial also checked whether a value mentions locals only when
inserting it. The next section measures that change separately.

Each pair shared a 16 GiB limit with no swap. Each process used eight
workers, swapping even and odd physical CPUs for the second pair.
The combined trial and its repeat used CPUs 16–31. The other trials
used 0–15. Some pairs overlapped on disjoint CPU sets.

| Trial | Load | CPU s | Elapsed s | Peak RSS KiB | Read s | Steps, millions |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Selector | 50.33 | 497.94 → 477.43 | 100.04 → 100.08 | 5,002,348 → 5,054,900 | 23.0 → 24.8 | 438.37 → 437.79 |
| Selector | 52.86 | 500.46 → 490.83 | 96.66 → 96.45 | 4,986,684 → 5,032,304 | 21.8 → 22.6 | 438.18 → 438.07 |
| Combined | 51.17 | 477.64 → 464.88 | 101.90 → 100.10 | 5,019,860 → 5,043,124 | 27.6 → 27.5 | 438.26 → 437.86 |
| Combined | 52.96 | 509.29 → 475.97 | 102.82 → 97.98 | 5,013,188 → 5,046,088 | 24.1 → 23.9 | 438.03 → 437.77 |
| Combined repeat | 44.69 | 469.60 → 455.51 | 97.40 → 94.17 | 4,998,696 → 5,051,052 | 27.9 → 26.5 | 438.04 → 437.82 |
| Combined repeat | 46.74 | 460.28 → 462.42 | 86.96 → 88.26 | 5,077,724 → 5,017,088 | 19.2 → 19.4 | 438.20 → 438.04 |
| CRC32C | 53.15 | 465.53 → 464.46 | 91.96 → 92.37 | 4,999,412 → 5,014,916 | 22.1 → 23.7 | 438.18 → 438.13 |
| CRC32C | 49.98 | 455.43 → 458.02 | 87.05 → 87.99 | 5,031,160 → 5,036,956 | 19.5 → 20.1 | 438.27 → 438.41 |

The combined trial cut ordinary application misses from 171,601,078
to 156,593,154 in separate instrumented runs. It finished sooner in
three of four pairs. Both elapsed and CPU time increased in the last
pair. I left out the two new caches given that reversal and the
absence of retired instruction counts. The selector alone made
little difference to elapsed time. CRC32C took longer in both pairs.

### Read the open flag only when inserting an application

In a counting build I evaluated both ways of computing the open flag
on full Mathlib. The old interner read the head and argument flags
while hashing, even on hits. The new one hashes only the ids. After
a miss it checks the head, then stops at the first open argument.
The unary and binary paths already stopped early. Their checks now
also run only on misses. The hash, exact comparison, allocation order
and stored flag are unchanged. See [design §3](design.md#3-the-checker)
for why a hit can use the stored flag.

The number of flag reads in these methods fell from 1,074,505,548
to 301,480,076 (71.9% fewer). Of the 773,025,472 avoided reads,
261,928,409 came from stopping early on insertion in `MkAppFlat`.
The diagnostic checked the two flag results against each other on
every insertion through that path.

I inspected the x64 code generated for Init Prelude with tiering off.
The main hash loop in `MkAppFlat` went from 12 or 13 instructions per
argument to five. On an insertion there is now a second loop of
up to 14 instructions per argument inspected. In the counting run
the hash loop processed 691,641,264 arguments. The new second loop
would have inspected 136,645,283. This comparison describes two
loops under one JIT configuration. I could not measure retired
instructions for the full run.

In the first trial the general path relied on the argument allocator
to ensure space. I restored the earlier capacity check so a failed
growth still precedes allocation of a value id. All pairs used full
Mathlib, eight workers per process, a shared 16 GiB limit without
swap and exchanged CPU sets. The first trial used CPUs 0–15. The
final code ran on 16–31 and concurrently on 0–15 for the repeat.

| Trial | Load | CPU s | Elapsed s | Peak RSS KiB | Read s | Steps, millions |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Open on miss | 44.65 | 441.77 → 449.74 | 88.81 → 88.27 | 5,006,496 → 4,978,648 | 21.8 → 21.3 | 438.14 → 438.21 |
| Open on miss | 43.53 | 431.51 → 415.05 | 84.10 → 80.69 | 5,039,644 → 5,004,572 | 19.2 → 19.3 | 438.34 → 438.07 |
| Preserve order | 33.37 | 480.83 → 463.65 | 90.84 → 87.69 | 5,046,036 → 4,989,608 | 19.0 → 19.5 | 438.39 → 438.29 |
| Preserve order | 47.11 | 500.10 → 485.02 | 97.73 → 98.10 | 5,002,344 → 5,013,372 | 24.8 → 27.1 | 438.12 → 438.33 |
| Preserve order repeat | 32.42 | 500.67 → 505.75 | 97.07 → 95.71 | 4,998,904 → 5,042,728 | 22.1 → 20.3 | 438.26 → 438.16 |
| Preserve order repeat | 46.72 | 498.11 → 484.62 | 94.39 → 93.13 | 4,978,320 → 4,990,216 | 20.2 → 21.3 | 438.46 → 438.26 |

I kept the change for the reduction in flag reads. CPU time fell
in three of the four final pairs. The timing differences were within
the spread between runs. This establishes no whole-file speedup.
Both new tests detected a fault that skipped the last argument,
one with a session reset and one with scratch compaction.

### How often conversion follows the same reductions

I traced full Mathlib at `77e6c41` with eight workers after identity
and the usual equality caches missed. Each comparison recorded its
uncached definition unfoldings, successful constructor field selections
and recursor reductions in `TryWhnfCoreStep`, and one marker per direct
child comparison that also missed. I subtracted each child's full cost
from its parent. The 8,635,385 roots and 38,773,971 child calls accounted
for 288,841,370 checker steps and 117,848,487 ordinary application
evaluation misses. The entire file took 438,097,992 steps and
171,701,235 ordinary misses.

Of those comparisons, 6,698,274 unfolded at least one definition.
They accounted for 77,516,581 ordinary misses. I ranked their event
sequences by these misses, grouping them by a 64-bit hash. The
sequence includes the event kind, arity or field index, and, where
indicated, declaration name. For the initial heads I used constant
names where available and value kinds otherwise.

| Grouping | Distinct hashes | Misses in top 10 | Top 100 | Top 1,000 |
| --- | ---: | ---: | ---: | ---: |
| Initial heads and named sequence | 738,552 | 3,354,358 | 8,805,031 | 20,790,866 |
| Named sequence alone | 562,287 | 3,800,072 | 9,738,667 | 23,433,335 |
| Sequence without names | 325,894 | 4,853,926 | 14,176,599 | 30,577,615 |

Even the 100 heaviest named sequences together covered only 5.7% of
ordinary misses on the file. Hash collisions can merge groups.
Repeated events do not imply equal arguments or results. A shortcut
would still need to validate the current definitions and compute the
result on the actual arguments. I left out a table of specialized
reduction sequences.

In a second run I counted application misses while the checker
evaluated two lambda bodies or instantiated two forall bodies.
I classified each pair by whether both operations returned the
same value id, before any further comparison. The counts can include
work inside a body that itself compares binders.

| Bodies | Same id | First side misses | Second side misses |
| --- | ---: | ---: | ---: |
| Lambda | Yes | 4,143,552 | 3,606,670 |
| Lambda | No | 4,775,250 | 4,554,475 |
| Forall | Yes | 2,117,765 | 3,709,585 |
| Forall | No | 3,445,718 | 8,801,941 |

An exact match against the first result could at best avoid the
second side's 7,316,255 misses on successes, before paying for the
match on all pairs. This run had 171,651,052 ordinary misses.

### Computing the type of a value in one pass

For an already evaluated application, `TypeOfCore` normally computes
the type of the head, then instantiates one forall per argument. I tried
walking the visible constant's declared type past as many syntactic
foralls as there were arguments. The shortcut required matching universe
arity and a binder for every argument. I evaluated the remaining type
with the application's arguments, either directly with `EvalRev` or by
building a trimmed frame and calling `Eval`. Argument checking in
`InferApp` stayed in place. A separate diagnostic ran both the frame
calculation and the original path. Both returned the same value id on
all 5,521,954 completed comparisons on Mathlib.

The direct version reduced ordinary application misses from 171.70 to
160.79 million in separate counting runs, while reverse misses rose
from 83.66 to 89.14 million. These runs accepted the file. For timings
I used simultaneous uninstrumented pairs on full Mathlib with eight
workers apiece, exchanging even and odd CPUs within 0–15 for the
direct path and 16–31 for the frame path. Each pair shared a 16 GiB
limit without swap. The frame trial overlapped the direct repeat.
CPU seconds include user and system time.

| Trial | Load | CPU s | Elapsed s | Peak RSS KiB | Steps, millions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Direct | 32.24 | 459.61 → 447.36 | 94.21 → 88.97 | 5,029,020 → 4,996,368 | 438.19 → 423.39 |
| Direct | 41.58 | 455.29 → 442.02 | 87.78 → 85.51 | 4,954,592 → 4,998,032 | 438.18 → 423.63 |
| Direct repeat | 41.06 | 457.69 → 454.41 | 88.74 → 88.84 | 5,005,644 → 5,009,916 | 438.20 → 423.42 |
| Direct repeat | 45.58 | 467.31 → 458.25 | 91.38 → 91.03 | 5,059,004 → 4,991,800 | 438.18 → 423.39 |
| Frame | 42.55 | 448.07 → 446.74 | 84.97 → 86.21 | 5,043,896 → 5,034,760 | 438.14 → 423.44 |
| Frame | 46.76 | 476.81 → 431.14 | 90.96 → 84.05 | 5,005,260 → 5,001,832 | 438.51 → 423.28 |

The reduction in steps repeated. The first two elapsed savings nearly
disappeared on the repeat, and the frame timings went in opposite
directions. I could not measure retired instructions. I left both out,
particularly because the direct version would send additional nested
types through the recursive reverse evaluator without the ordinary
evaluator's stack checks.

### Retaining environment pushes and measuring repeat checks

I added an exact table behind the direct cache for `EnvPush`. Every
store had its own table, cleared on both epoch changes. A hit required
both the same parent environment id and the same value id. On full
Mathlib with eight workers, 104,676,010 of 202,851,591 pushes missed
the direct cache. Only 2,502,024 of those found an earlier environment
in the extra table. The run accepted the file with 437.58 million steps,
170.62 million ordinary application misses and 83.52 million reverse
misses. The binder counting build above saw 438.15, 171.65 and 83.63
million respectively. This small difference in work did not justify
another growable table for each worker.

I also instrumented the checked branch of `Infer` after its closed
cache missed. For applications and projections in the shared part
of the arena, I recorded the expression id after a successful check
with no absent declaration read. I excluded direct calls and scratch
reduction. No observation supplied a verdict. Each row counts only
the outermost repeat on each path under that row's filter. The last
two rows split the repeats with no universe parameters by the thread
that recorded the earlier check.

| Match required | Calls | Steps | Ordinary misses | Reverse misses |
| --- | ---: | ---: | ---: | ---: |
| Expression id alone | 1,525,982 | 12,507,762 | 2,953,916 | 2,743,064 |
| Same freeze and built-ins, previous visibility bound no higher | 1,166,851 | 10,347,940 | 2,571,978 | 2,329,409 |
| Also no universe parameters, same thread | 124,618 | 1,237,743 | 304,016 | 293,935 |
| Also no universe parameters, other thread | 825,835 | 8,060,891 | 1,959,114 | 1,844,631 |

The second row covered 2.36% of 438,026,248 steps on full Mathlib.
It omits validation of universe parameters and includes the cost
of computing a type that the caller would still need. A mark lasting
past a freeze would also need protection against withdrawal and
replacement of declarations. I did not add shared marks.

### Repeated Boolean computations

In a full eight-worker run, all 67,350 readbacks in
`TryWhnfClosedIsConst` succeeded. None yielded a root id in a fork's
shared arena. Across workers, elapsed intervals summed to 0.97 seconds
for preparation and readback, 27.21 for the call to the classic
checker and 0.15 for clearing the readback memo and rolling back.
These intervals include descheduling. The classic call accounted
for 53,839,627 of 438,132,442 checker steps.

In a separate replay I grouped readbacks by a 64-bit digest of their
syntax and the target Boolean constant. I deliberately omitted universe
arguments, sort levels and binder annotations to estimate the scope
for reuse. Of 67,588 calls, 39,089 repeated a key in the same environment
freeze and accounted for 17,614,113 of 438,134,071 steps. An additional
1,681 repeated a key across freezes and accounted for 709,998 steps.
All comparisons still ran. This gives no basis for accepting a proof
from a digest. I left readback and rollback unchanged.

### Assigning common ids to closed values

I revisited cross-worker equality after the universe split change.
The earlier experiment grouped pairs of structural digests. This time
I assigned ids by interning tuples in shared dictionaries with locks.
For example, a constant starts with its name, then adds each universe
level in order. An application starts with its head, then adds each
argument id. Closures include the syntax id, universe substitution and
captured values at their positions. Forall closures also include the
domain value. I excluded open values, unsupported literal references,
syntax and levels outside the shared base, scratch reductions and
direct checks. Each worker memoized these ids until the store reset.

After the local equality caches missed, the diagnostic looked for a
previous successful comparison without an absent read, in the same
environment freeze with matching built-ins and a visibility bound no
higher than the current one. Every lookup still ran the normal checker.
On full Mathlib with eight workers, 4,145,344 of 4,344,609 candidate
pairs obtained ids on both sides. The experiment interned 1,764,623
tuples. No predicted match returned false.

| Earlier check | Outermost matches | Steps | Ordinary misses |
| --- | ---: | ---: | ---: |
| Same session | 4,618 | 26,856 | 1,950 |
| Earlier session in this store | 143,000 | 5,361,426 | 1,267,449 |
| Another store | 958,783 | 34,472,410 | 8,131,015 |

The last two rows covered 9.09% of 438,412,207 steps and 5.47% of
171,741,286 ordinary misses. These are gross figures. A comparison
can also populate local caches used later on.

I timed a second replay with eight workers. The outermost predicted
hits occupied 20.40 summed worker-seconds after subtracting nested
instrumented table operations. Computing ids, probing and recording
entries outside those hits took 10.81 summed worker-seconds. These
intervals include timing overhead and descheduling. The process used
425.75 CPU seconds and finished in 89.45 seconds. The difference
between the intervals does not establish an elapsed or instruction
saving. I left out this shared state. Using it to decide equality would
require proofs of context and lifetime isolation, including invalidation
on withdrawal, and tests of the effects on resource limits.

### Reducing expression lookups on full Mathlib

At `ccfa0b7`, an instrumented run with eight workers counted
8,008,478,620 indexer calls on loaded nodes after bulk loading and
444,614,738 on other nodes. The public support-mask method separately
read 678,731,275 loaded and 2,851,780 other nodes. These are calls
in the source. The JIT can combine accesses.

I tried three ways to remove calls.

* **Binder.** In the short constant application loop, keep the reference
  to the next forall node and forward a bound variable from the type
  check into the substitution, still charging its traversal. A counting
  run saw 156,925,913 argument checks, including 101,401,290 dependent
  arguments and 50,055,037 opportunities to forward a variable. The
  modified checker made 7,656,548,984 indexer calls on loaded nodes.
* **Signature.** Add a worker-local decoded signature to the binder trial.
  It matched by declaration object and arena epoch. The shapes included
  a variable, a sort and a unary constant applied to a variable. The
  counting run saw 33,995,481 checks in the last category.
* **References.** Pass the node by reference through evaluation, inference
  and support queries. The count for loaded nodes fell to 6,518,818,322
  indexer calls and 78,127,541 separate support reads. Neither CPU nor
  elapsed time improved consistently. I left out all three changes.

I also tried shortening the lookup itself. **Inline** forced the
existing block lookup into callers with a separate throw helper.
**Fixed shift** specialized the lookup for blocks of 2^18 nodes,
the reader's layout. **Overlay** added a contiguous copy of every
loaded node and kept the original blocks. This diagnostic did not
support cutting the prefix on rollback. **Compact** copied whole
blocks only, dropped the original references and restored blocks on
a cut. **Final** checks reported heap headroom before copying and
restores only the blocks a cut retains.

Each row compares concurrent Release builds on the same input,
each with eight workers, with a shared 16 GiB limit and no swap.
I exchanged even and odd CPUs for the second row of each pair.
Binder, Inline and Fixed shift used CPUs 0–15, the others 16–31.
Some trials overlapped on disjoint CPUs. Load is the one-minute
average at launch. CPU includes system time. Each run includes
loading and accepted all 714,712 declarations with all 24 built-ins.

| Trial | Load | CPU s | Elapsed s | Peak RSS KiB | Steps, millions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Binder | 42.43 | 465.86 → 474.56 | 97.87 → 97.93 | 5,037,852 → 4,985,636 | 438.16 → 438.03 |
| Binder | 53.56 | 534.14 → 521.88 | 111.44 → 110.52 | 5,039,088 → 5,034,668 | 438.30 → 437.83 |
| Signature | 54.96 | 504.00 → 505.42 | 104.44 → 105.54 | 4,969,764 → 5,055,120 | 438.17 → 437.85 |
| Signature | 62.63 | 509.61 → 514.67 | 110.79 → 109.44 | 5,004,656 → 5,038,432 | 437.99 → 438.09 |
| References | 69.13 | 472.25 → 475.78 | 106.46 → 104.37 | 4,989,732 → 5,020,184 | 437.92 → 438.09 |
| References | 62.57 | 465.37 → 451.80 | 94.03 → 95.02 | 4,975,256 → 4,977,236 | 438.31 → 438.02 |
| Inline | 64.95 | 530.19 → 533.09 | 109.37 → 112.52 | 4,964,116 → 4,989,596 | 437.95 → 438.02 |
| Inline | 84.00 | 519.55 → 501.93 | 103.65 → 101.10 | 5,017,088 → 4,982,448 | 438.12 → 438.07 |
| Fixed shift | 48.29 | 525.60 → 522.85 | 112.60 → 110.55 | 4,970,244 → 5,046,520 | 437.90 → 438.05 |
| Fixed shift | 78.12 | 519.71 → 502.50 | 102.26 → 97.80 | 4,989,836 → 5,032,508 | 438.39 → 438.28 |
| Overlay | 84.16 | 512.23 → 487.32 | 106.33 → 105.35 | 4,950,896 → 7,046,008 | 438.21 → 437.84 |
| Overlay | 91.45 | 512.21 → 489.74 | 112.46 → 112.23 | 4,971,224 → 7,073,560 | 438.03 → 437.85 |
| Compact | 43.79 | 458.25 → 428.77 | 101.09 → 93.09 | 4,989,432 → 6,359,456 | 437.89 → 438.06 |
| Compact | 56.05 | 484.12 → 448.39 | 111.00 → 107.44 | 4,952,048 → 6,271,144 | 437.73 → 437.94 |
| Final | 48.45 | 423.04 → 420.41 | 82.35 → 81.27 | 5,030,640 → 6,401,448 | 438.50 → 438.27 |
| Final | 44.58 | 476.72 → 442.41 | 89.04 → 86.37 | 5,022,944 → 6,366,488 | 438.03 → 438.28 |
| Final repeat | 43.63 | 492.06 → 429.17 | 108.14 → 102.64 | 5,006,144 → 6,382,596 | 438.24 → 438.15 |
| Final repeat | 52.60 | 412.34 → 388.14 | 91.75 → 91.05 | 4,991,688 → 6,373,480 | 438.26 → 438.25 |

I kept the final layout. Median paired reductions across the four
final comparisons were 6.5% CPU and 2.2% elapsed. The individual CPU
reductions ranged from 0.6% to 12.8%. Peak RSS rose by about 1.3 GiB
during the run. The complete blocks briefly exist in two copies during
the copy. The original arrays become collectible before checking.
The layout keeps the original blocks for budgeted loads.

I compared x64 full-optimization JIT listings with tiering disabled
on Init Prelude. At the first lookup in `ValueChecker.Eval`, from the
load of the arena reference up to the read of the tag, the old path
takes 28 instructions including the call and return. The contiguous
path takes seven. The generated body of `InferApp` grew from 4,795
bytes to 5,331, compared with 6,202 for forced inlining of ordinary
block indexing. These are counts from specific listings. They cannot
establish a total instruction saving or an Arena rank. Hardware
counters were unavailable.

The three Linux Release builds each passed 1,889 tests. In a separate
build I left the contiguous array attached across rollback. The four
cases that cut it caught a discarded id still resolving. The case at
its end continued to pass. On the default profile I verified all 278
input hashes at Arena revision `f4fb1316` and replayed them under a
16 GiB limit without swap. All exit codes and declaration, recursor
and built-in counts matched, including the 30 corner cases and all
eight libraries.

### How many environments does each open term need?

At `5bbade2` I counted lookups on full Mathlib with eight workers.
The growable table stores every exact triple of expression id,
environment id and universe substitution id. The direct-mapped
table holds one candidate for an expression and substitution. A
candidate with a different environment requires an agreement check
on the variables used in that expression. Inference also checks
declaration visibility and universe parameters before reuse.

| Operation | Lookups | Exact hits | Exact hits also in the direct slot | Writes | New triples |
| --- | ---: | ---: | ---: | ---: | ---: |
| Evaluation | 367,421,829 | 94,520,431 | 85,407,398 | 209,766,796 | 209,766,796 |
| Checked inference | 235,910,890 | 36,189,596 | 35,439,516 | 55,147,232 | 55,115,740 |

A second counting run grouped triples by expression and substitution
in each store, clearing both indices on session reset and scratch
compaction. I estimated the cost of searching a list of environments
in reverse insertion order, with no collisions between groups. A hit
costs one inspection for the matching entry plus one for each newer
entry. A miss inspects the entire list. Updates keep the old position.

| Operation | Groups | With only one environment | Reads with no group yet | List entries inspected on reads |
| --- | ---: | ---: | ---: | ---: |
| Evaluation | 100,553,770 | 76,998,944 | 100,554,543 | 8,046,027,995 |
| Checked inference | 51,585,921 | 49,719,849 | 176,663,561 | 84,443,221 |

The long lists make a linear search particularly costly for evaluation.
I tried storing the latest result in a growable table indexed by the
group. As soon as a second environment appeared, I also stored both
results and all subsequent writes in a table indexed by the full triple.
The second table is consulted only for a group with several environments
when the latest environment differs. I tested each operation separately.

For inference I also tried a single table. The first entry for a group
is found by hashing the pair. Additional environments use a second
probe sequence starting from the hash of the triple. The first entry
provides the candidate for the agreement check after an exact miss.
Rehashing can change which environment is first. All three trials
kept the support, visibility and universe checks.

Each pair ran concurrently on full Mathlib with eight workers per
process, a shared 16 GiB limit and no swap. I exchanged even and odd
CPUs on the second run. Inference trials used CPUs 16–31 and evaluation
used 0–15. Some trials overlapped on disjoint CPUs.

| Trial | Load | CPU s | Elapsed s | Peak RSS KiB | Steps, millions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Inference, two tables | 40.95 | 412.97 → 393.70 | 93.21 → 92.24 | 6,379,844 → 6,306,272 | 438.29 → 436.87 |
| Inference, two tables | 61.82 | 445.38 → 464.67 | 100.89 → 100.06 | 6,431,888 → 6,372,844 | 438.27 → 436.91 |
| Evaluation, two tables | 48.26 | 504.70 → 506.29 | 107.42 → 108.07 | 6,365,528 → 6,375,600 | 438.13 → 438.23 |
| Evaluation, two tables | 64.50 | 486.96 → 478.96 | 100.60 → 96.93 | 6,412,904 → 6,367,496 | 438.14 → 438.20 |
| Inference, one table | 59.82 | 444.88 → 445.49 | 97.47 → 96.54 | 6,359,592 → 6,363,044 | 438.02 → 437.44 |
| Inference, one table | 54.65 | 366.68 → 362.18 | 81.57 → 82.31 | 6,430,912 → 6,439,120 | 438.05 → 437.24 |

Every run accepted all 714,712 declarations and matched the archived
verdict counts. Using two tables for inference cut steps by about
0.3%. For every design the CPU difference changed sign when the
CPUs were exchanged. I dropped all three. Hardware instruction
counts were unavailable.

### Do comparisons converge on the same pair during reduction?

I recorded unordered pairs of value ids in each store on full Mathlib
with eight workers. The diagnostic ran after the existing equality
cache checks, after a change during cheap weak-head reduction and
after an unfolding step in ordinary lazy delta reduction. I excluded
the delta steps comparing projection targets. Equal fields need not
come from equal records. I also excluded direct and scratch checks.

A successful comparison with no absent declaration read recorded
its initial and intermediate pairs until session reset or scratch
compaction. A later visit only measured work. The checker still
ran the comparison. I counted the rest of the comparison after
its first match, including nested calls once, for successful checks
with no absent read.

| First match in the later comparison | Matches | Remaining steps | Ordinary application misses | Reverse application misses |
| --- | ---: | ---: | ---: | ---: |
| Entry | 232,478 | 963,738 | 97,067 | 1,435 |
| Cheap weak-head reduction | 27,762 | 111,599 | 4,193 | 29 |
| Lazy delta reduction | 568,429 | 1,549,163 | 26,993 | 1,551 |

These intervals covered 2,624,500 of 438,293,218 steps (0.60%) and
128,253 of 171,684,619 ordinary application misses (0.075%). There
were no false predictions in this run. I left out the extra tables.
The coverage was small even before paying for the lookups or proving
that an intermediate pair could safely supply an equality verdict.

### Where can the checker avoid a lookup?

At `c8a9757` I ran three diagnostics on full Mathlib with eight
workers. All three made predictions and let the original checker
compute every answer.

**Partial applications.** When the checker walks an application
toward its head, it can reuse the checked type of a prefix. I kept
an exact set of expression ids passed to the open checked-type cache
for insertion, clearing it on every store reset and compaction.

| Prefix probes | Lookups | Hits |
| --- | ---: | ---: |
| Checking, id absent from the set | 123,841,515 | 0 |
| Checking, id present | 673,347 | 460,527 |
| Inference without checking | 1,073,226 | 331 |

I tried a bitset in front of just the first two cases. Each worker
used one 64-bit word per slot in its open inference support table,
64 KiB in the main store. Insertion sets the bit for the low bits of
the expression id. The store clears the bits together on reset or
compaction. Collisions only send extra requests to the usual cache,
which still checks the expression, substitution, environment,
visibility and universe parameters. The walk still stops at a closed
prefix with no universe substitution.

**Nested applications.** In the same run I counted incoming child
edges in the contiguous loaded expression array. I looked at ordinary
evaluation of a constant-headed application as an argument to another
constant-headed application on the stack path. I required one edge
to the child and one to each intervening partial application, equal
narrow variable masks for child and parent, and the same flag for
universe parameters. Of 30,301,138 such child lookups, 29,727,027
missed. That still leaves 574,111 hits. Counting edges misses other
entry points such as a separate request from inference or a use in
the final partial block. I kept memoization at these children.

**Complex result types.** On the short constant path in `InferApp`,
10,066,294 result expressions were constant applications with at
least one argument other than a variable, constant or sort.
Instantiating these results accounted for 213,272,668 of 391,196,974
calls to `EvalRev` and 47,669,342 of 83,646,461 reverse application
misses. I tried the earlier reverse evaluation cache only at the
root of these results. Each store keyed entries by epoch, expression,
effective universe substitution and every variable in the narrow
support mask, with no references to the caller's stack buffer.

Of 10,045,055 eligible lookups, 3,508,212 predicted a value. All
matched the eventual id. Together they covered 56,485,354 calls and
13,180,467 reverse application misses. These are counts inside the
original evaluations. A hit also omits any entries that the original
evaluation would have added to other caches.

I timed both the partial application filter and the result cache
against the same Release build. Each pair ran concurrently under
a shared 16 GiB limit without swap, with eight CPUs per process.
The result cache started on CPUs 16–31 and the filter on 0–15.
I switched even and odd CPUs in the second pair, then exchanged
the two CPU sets for a repeat of each experiment. The experiments
overlapped. CPU seconds include user and system time.

| Trial | Load | CPU s | Elapsed s | Peak RSS KiB | Steps, millions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Result | 44.83 | 417.80 → 412.99 | 106.78 → 106.50 | 6,460,208 → 6,420,236 | 437.88 → 438.11 |
| Result | 86.57 | 431.96 → 407.53 | 93.76 → 96.45 | 6,371,760 → 6,354,160 | 437.98 → 438.09 |
| Result repeat | 52.49 | 433.52 → 428.95 | 86.85 → 87.00 | 6,368,372 → 6,355,332 | 438.28 → 438.25 |
| Result repeat | 60.10 | 442.72 → 454.09 | 88.81 → 89.86 | 6,386,580 → 6,423,840 | 438.31 → 438.15 |
| Filter | 49.65 | 429.46 → 425.77 | 89.06 → 88.65 | 6,338,300 → 6,398,604 | 438.10 → 438.22 |
| Filter | 82.18 | 438.77 → 418.83 | 88.81 → 85.58 | 6,361,004 → 6,436,224 | 438.18 → 438.12 |
| Filter repeat | 52.49 | 430.70 → 403.26 | 97.10 → 91.37 | 6,378,256 → 6,363,304 | 438.16 → 438.11 |
| Filter repeat | 61.14 | 406.82 → 410.56 | 94.20 → 95.56 | 6,378,804 → 6,446,176 | 438.08 → 438.25 |

The result cache took longer in three pairs. The filter finished
sooner in three pairs. For each trial, both CPU and elapsed time
increased in the last pair. I left both changes out. All 19 full
runs, including the three diagnostics, accepted the file and
matched the archived counts. Hardware instruction counters were
unavailable.

### Do gaps between bound variables hide repeated checks?

For example, the same function applied to variables 1 and 7 can
be applied instead to variables 0 and 3 in a different context.
The indices no longer differ by a uniform shift. I tested how
often this generalization helped predict the result of a checked
inference cache miss on an open application without universe
substitution. Direct and scratch calls were excluded.

Within each checker session I assigned one template id to all
bound variables and used the original expression id for a closed
subtree. For open constant applications with narrow support, I
interned the pair of child templates and the positions of each
child's variables in the parent's ordered set of variables. This
preserves argument order and repeated occurrences. The diagnostic
matched the template and the exact list of captured value ids,
checking the earlier entry's visibility and universe requirements.
It recorded the latest eligible result with no absent read.

Of 45,570,204 candidate misses, 32,175,031 qualified. The diagnostic
visited 140,971,516 distinct expression ids summed over sessions
and looked up 120,524,324 captures. I classified predictions by the
latest matching entry and counted nested work only at the outermost
prediction. Every predicted type id matched the result in this run.

| Relationship to earlier expression | Predictions | Outermost | Steps | Ordinary misses | Reverse misses |
| --- | ---: | ---: | ---: | ---: | ---: |
| Same expression id | 194,771 | 144,678 | 235,644 | 19,253 | 132,850 |
| Different id, same spacing | 13,654,058 | 6,011,919 | 19,040,921 | 2,452,565 | 19,562,296 |
| Different spacing | 103,655 | 64,883 | 352,573 | 50,326 | 222,775 |

The last row covered 0.08% of 438,012,234 steps. This classification
does not rule out an older match with the same spacing. I left out
the more general index.

### Comparing function types during application checking

At `df626ba` I counted arguments on the short constant path in
`InferApp` on full Mathlib. For a syntactic forall in the expected
domain there were 3,567,492 lambda arguments and 3,541,085 other
arguments. After inferring the argument's type, matching and checking
it cost 20,740,030 steps for the lambdas and 5,907,773 for the rest.
The file used 438,087,341 steps.

I tested a structural comparison after the normal match failed.
The trial still inferred and cached the checked type of each argument.
Given a function type on each side, it matched the actual domain
against the expected domain expression, then opened both bodies with
the same local. The expected side used the earlier arguments extended
with that local. The trial used the ordinary path if the match failed
or the existing argument buffer size would have been exceeded.

A counting build ran the comparison and then always evaluated the
expected type and ran the original check. The comparison can populate
caches used by that check, so the steps in the final column do not
predict a saving.

| Argument | Prediction | Calls | Steps in probe | Steps in subsequent check |
| --- | --- | ---: | ---: | ---: |
| Lambda | Match | 847,458 | 427,834 | 375,449 |
| Lambda | Inconclusive | 1,047,578 | 754,822 | 19,143,704 |
| Other | Match | 2,090,620 | 83,174 | 182,978 |
| Other | Inconclusive | 395,792 | 14,925 | 5,637,399 |

I ran two simultaneous pairs of uninstrumented Release builds with
eight CPUs each and a shared 16 GiB limit without swap. I exchanged
even and odd CPUs within 0–15 in the second pair. Other diagnostics
ran on disjoint CPUs.

| Load | CPU s | Elapsed s | Peak RSS KiB | Steps, millions |
| ---: | ---: | ---: | ---: | ---: |
| 30.47 | 441.26 → 390.94 | 87.50 → 80.01 | 6,423,324 → 6,325,156 | 438.54 → 437.64 |
| 34.04 | 413.09 → 429.54 | 83.76 → 84.65 | 6,411,256 → 6,382,184 | 438.29 → 437.81 |

The timing reversed with placement. Steps fell by less than 0.3% in
both pairs. I left out the extra comparison.

A separate diagnostic split the work of `IsDefEqForall` across all
callers. It counted work in nested function-type comparisons in the
phase of the outermost call. The last four rows concern the results
after opening the binders. They distinguish identical ids, applications
with the same head value, applications with different heads and other
pairs. The numbers cover completed phases only. An abandoned comparison
can interrupt a phase.

| Phase | Occurrences | Steps | Ordinary application misses |
| --- | ---: | ---: | ---: |
| Compare domains | 4,857,018 | 6,634,894 | 2,834,955 |
| Instantiate a type inferred from a lambda closure | 2,109,453 | 2,009,880 | 94,312 |
| Other instantiations | 7,494,803 | 1,786,424 | 15,756,670 |
| Identical results | 1,714,859 | 0 | 0 |
| Applications with the same head | 889,048 | 39,942,537 | 17,346,581 |
| Applications with different heads | 82,784 | 4,646,470 | 2,022,690 |
| Other results | 84,093 | 960,748 | 402,696 |

Comparing different applications of the same head took 71% of
the 55,980,953 steps in these phases. Even an exact match on
every binder domain would leave these comparisons to do.

### What happens to early comparisons of projection arguments?

I measured the outermost calls that start an early argument comparison.
A nested call runs under its parent's allowance and its work is included
there. I grouped the heads by syntax, leaving the checking path unchanged.
The projection group consists of definitions whose body under its leading
lambdas selects a field of one of the bound variables, with at least as
many arguments as lambdas. The table gives one full Mathlib run with
eight workers. It covers all early argument comparisons, including
those outside function-type comparison.

| Result | Heads | Calls | Steps | Ordinary application misses |
| --- | --- | ---: | ---: | ---: |
| Equal | Projection definitions | 2,573,919 | 60,014,352 | 30,467,574 |
| Equal | Other | 1,436,547 | 31,706,877 | 21,595,473 |
| Finished without establishing equality | Projection definitions | 106,108 | 12,154,020 | 3,479,230 |
| Finished without establishing equality | Other | 35,479 | 2,223,654 | 478,212 |
| Abandoned | Projection definitions | 106 | 13,159,696 | 415,477 |
| Abandoned | Other | 15 | 1,726,462 | 45,155 |

The 121 abandoned comparisons accounted for 14,886,158 steps but
only 460,632 ordinary misses out of 171,702,615. I checked whether
the classic closed Boolean machine was responsible. Its calls took
56,029,109 steps overall and zero in the abandoned comparisons.
The syntax test also selects many successful comparisons, so I left
the early comparison and its allowance unchanged.

All nine runs in these two experiments accepted Mathlib and matched
the archived counts. Hardware instruction counts were unavailable.

### Full Mathlib against the Arena submission

I compared the submitted revision `79909545` with `df626ba` on the
export with the SHA-256 recorded above. I verified the hash against
[Arena results](https://arena.lean-lang.org/results.json) at
`f4fb1316`. Both builds used Release publish with SDK 11.0.100 and
ran through `dotnet diesis.dll --check-export FILE --jobs 8`.
Each process had a separate 16 GiB memory limit with swap disabled.

I ran two simultaneous pairs at a time, one per NUMA node, then
swapped even and odd physical CPUs on each node. The submitted
build started on even CPUs within 0–15 and odd CPUs within 16–31.
Figures run from submitted to current. CPU time is user plus system
time. The reader interval is included in elapsed time.

| CPUs | Load | Elapsed s | CPU s | Reader s | Peak RSS KiB | Steps, millions |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0–15 | 33.44 | 97.53 → 93.61 | 570.58 → 468.70 | 16.1 → 21.0 | 5,243,588 → 6,394,068 | 515.22 → 438.39 |
| 16–31 | 33.44 | 92.62 → 89.40 | 529.20 → 445.10 | 16.5 → 20.5 | 5,467,368 → 6,457,636 | 515.37 → 438.16 |
| 0–15 swapped | 45.96 | 94.44 → 94.02 | 533.33 → 461.74 | 16.7 → 21.4 | 5,384,372 → 6,383,420 | 515.42 → 438.17 |
| 16–31 swapped | 46.82 | 95.46 → 93.83 | 523.73 → 458.62 | 16.4 → 21.2 | 5,116,248 → 6,414,752 | 515.50 → 438.02 |

All eight runs accepted the file and matched the official declaration,
recursor and built-in counts. The median of the four paired reductions
was 2.6% for elapsed time and 14.7% for CPU time. Subtracting the
reported reading interval from each elapsed time gives a median paired
reduction of 8.8% for the rest of the command. Retired instruction
counts were unavailable. Neither time ratio establishes an Arena score.

### Checking application prefixes in one pass

I compared Release builds against `5c72558` on full Mathlib. In
`InferApp`, the checker follows an application back to its head or a
prefix whose type it already knows. The trial collected the arguments
during this walk, keeping the existing fallback for more than 32.
It also used the bit filter described in [design §3](design.md#3-the-checker)
to skip known misses in the open checked-type tables.

A diagnostic still ran every lookup. The filter ruled out 121,676,984
of 125,577,354 probes without dropping any of the 461,180 hits.
It also compared the collected arguments and stopping point against
the old second walk. All 183,027,045 arguments in 52,411,020 short
applications agreed.

I inspected the x64 JIT output on Init Prelude with tiering disabled.
For an open expression in the contiguous array, inline support and
an empty first bucket in both tables, I counted 145 instructions in
`TryLookupCachedInfer` from entry to return on a checked miss. The
clear-bit path in the trial's caller took 16 instructions from the
mode test to the jump over the lookup. This comparison excludes
insertion, clearing the bitset, and the rest of the caller. Hardware
instruction counters were unavailable.

I also tried three independent changes.

* **Early comparison** tried the usual forward argument comparison
  on applications of the same inductive at identical levels and arity.
  A failure went through ordinary conversion again.
* **Direct comparison** also required the existing test that the
  application cannot be a proof. It recorded both applications as
  already reduced in the core reduction cache when no declaration
  read was absent. It went directly to the ordinary application
  comparison and its fallbacks, avoiding a repeat after failure.
* **Deferred support** read the variable mask for open evaluation
  and checked inference only when the second table produced a
  candidate in a different environment.

In a diagnostic on the original conversion path, 6,868,270 pairs
of applications of the same inductive reached argument comparison
unchanged. Between the shared-head test and comparison the checker
spent 16,273,516 steps and made 36,874,674 constant lookups. Of these
pairs 6,062,746 passed argument comparison and 805,401 failed it.
The rest did not return normally from that comparison.

Each pair ran concurrently with eight physical cores per process
under a shared 16 GiB limit without swap. The second run exchanged
even and odd CPUs. Early and direct comparison and the final
prefix build used CPUs 0–15. The first prefix trial and deferred
support used 16–31. Other experiments, tests and builds overlapped
on this shared host. CPU is user plus system time.

| Trial | Load | CPU s | Elapsed s | Peak RSS KiB | Steps, millions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Early comparison | 56.46 | 454.05 → 418.63 | 90.04 → 85.20 | 6,391,136 → 6,480,464 | 438.15 → 433.50 |
| Early comparison | 49.38 | 458.65 → 491.31 | 92.98 → 94.63 | 6,358,152 → 6,383,232 | 438.16 → 433.55 |
| Direct comparison | 41.68 | 470.01 → 450.51 | 94.59 → 92.33 | 6,401,984 → 6,481,220 | 438.39 → 422.36 |
| Direct comparison | 62.59 | 468.57 → 480.43 | 100.68 → 103.71 | 6,343,284 → 6,432,224 | 438.15 → 422.15 |
| Deferred support | 47.88 | 397.52 → 428.07 | 99.13 → 88.38 | 6,363,620 → 6,329,484 | 438.26 → 438.08 |
| Deferred support | 44.26 | 466.99 → 439.24 | 107.47 → 108.26 | 6,418,912 → 6,426,324 | 438.21 → 437.98 |
| One pass | 49.94 | 467.97 → 446.32 | 95.36 → 93.24 | 6,384,428 → 6,359,436 | 438.02 → 437.98 |
| One pass | 53.50 | 450.86 → 434.88 | 99.02 → 98.29 | 6,340,208 → 6,369,184 | 438.14 → 438.08 |
| One pass, final | 67.38 | 480.52 → 437.49 | 101.08 → 92.44 | 6,411,472 → 6,375,676 | 438.24 → 438.12 |
| One pass, final | 52.37 | 433.63 → 438.14 | 86.72 → 86.41 | 6,388,380 → 6,341,248 | 438.42 → 438.32 |

Median paired reductions for the two one-pass builds together were
4.1% in CPU time and 1.5% in elapsed time.
Elapsed time fell in all four pairs. CPU time rose by 1.0% in the last
pair. I kept the single walk and filter because they remove the
second traversal on short applications and avoid almost all prefix
probes. I left out the other changes. Their timing differences changed
sign when I swapped CPUs, even though direct comparison saved about
16 million checker steps in both pairs.

All three Linux profiles built with zero warnings and passed 1,895
tests apiece. The first runs on 4.36.0 and 4.37.0 placed the binaries
outside their checkout, so five tests could not locate the measurement
script. The same test assemblies passed under their checkout. A fault
build omitted the filter insertion and collected the last argument in
place of earlier ones. Both filter tests and all four argument order
cases caught these faults. The suppression check passed.

On the default profile I verified all 278 input hashes at Arena
revision `f4fb1316` and replayed them with eight workers and a 16 GiB
limit without swap. All exit codes and declaration, built-in and
recursor counts matched. This includes 150 required acceptances,
98 required rejections and 30 corner cases. The separate full Mathlib
replay took 82.28 seconds and peaked at 6,374,680 KiB RSS.

### Evaluator dispatch and a software instruction count

On full Mathlib at `b3f4273`, a diagnostic counted 336,149,227 visits
to application nodes in `Eval`, 336,874,872 in `EvalCompound` (including
let bodies) and 207,735,082 in `EvalArg`. Passing a node by reference
through all three paths could remove about 881 million repeated source
reads. The JIT can already combine some of these reads. Of 336,874,872
application evaluations, 171,485,727 missed the cache.

I compared four experiments against that build on the same file. Each
row gives two pairs, swapping even and odd physical CPUs between pairs.
The two processes used eight workers apiece and shared a 16 GiB limit
without swap. Other jobs ran on this host, including instrumentation on
sibling threads during the second direct pair. All 16 timed runs and the
diagnostic accepted Mathlib with the expected counts.

| Change | CPUs | CPU s, pair 1 | CPU s, pair 2 | Elapsed s, pair 1 | Elapsed s, pair 2 |
| --- | --- | ---: | ---: | ---: | ---: |
| Pass application nodes directly | 0–15 | 437.80 → 446.87 | 475.87 → 475.58 | 89.24 → 93.15 | 96.50 → 97.36 |
| Combine cache handling for applications, projections and foralls | 16–31 | 433.93 → 425.95 | 423.12 → 426.52 | 102.03 → 98.65 | 94.72 → 94.63 |
| Also share the dispatch for nonvariables | 0–15 | 452.33 → 449.03 | 454.64 → 463.80 | 94.25 → 92.80 | 93.76 → 96.66 |
| Inline variable cases in reverse evaluation and matching | 16–31 | 468.83 → 463.57 | 421.88 → 430.91 | 107.29 → 104.71 | 97.77 → 98.28 |

**Correction.** The JIT fell back to minimal optimization in a reproduction
of this Cachegrind setup. Disregard the table below for performance
decisions. See [the corrected measurements](#checking-the-jit-under-cachegrind).

I also counted guest instructions with Cachegrind 3.26.0 on the first
855,711 lines of the same export (10,000 declarations). A temporary
driver ran `CheckExport.Run` twice with one worker, collecting garbage in
between. I disabled tiering and enabled instrumentation only around the
second call, including its reader. Ten attempts with the default
generated-code tracking aborted before measurement. Six native control
checks passed. With `--smc-check=all`, both passes matched the native
verdict and counts for every build below.

| Build | Guest instructions, billions |
| --- | ---: |
| Submission `79909545` | 9.496 |
| Direct record reader `3dbb398` | 9.244 |
| Before the prefix filter `5c72558` | 9.346 |
| With the filter `b3f4273` | 9.073 |
| Pass nodes directly | 8.880 |
| Combine cache handling | 8.844 |
| Also share dispatch | 8.872 |
| Inline variable cases | 9.065 |
| Direct inductive argument comparison from the preceding experiment | 9.031 |

The submission, direct record reader and filter figures are means of
two runs each. Within each pair the counts differed by less than 0.01%.
The other builds ran once each. Combining cache handling saved 2.5% on
this sample. I left the experiments out because CPU results on full
Mathlib were mixed and the sample was a poor predictor of whole-file
savings. For example, from the submission to the direct record reader
the sample saved 2.7%. The earlier full-file hardware counts above
fell from 1,347.76 billion to a mean of 1,134.05 billion, a 15.9%
reduction. The prefix also misses much of the change in checker work.
It went from 1.59 to 1.56 million steps between the submission and
`b3f4273`, compared with roughly 515 to 438 million on the full file.

### Full Mathlib after the prefix change

I repeated the [submission comparison](#full-mathlib-against-the-arena-submission)
with `79909545` and `b3f4273`. I verified the input hash and the submitted
commit against Arena revision `f4fb1316`. Both builds used Release
publish with SDK 11.0.100, eight workers and a separate 16 GiB memory
limit per process with swap disabled. Figures run from submission to
candidate. Each pair started together. On each node I exchanged cores
for the second pair. The first four pairs overlapped software profiling
on sibling threads. I repeated the comparison on CPUs 16–31 without
that overlap. Other workloads remained active throughout.

| CPUs | Load | Elapsed s | CPU s | Reader s | Peak RSS KiB | Steps, millions |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0–15 | 48.54 | 133.20 → 123.70 | 623.65 → 526.33 | 24.7 → 30.6 | 5,386,540 → 6,360,292 | 514.85 → 437.97 |
| 16–31 | 48.54 | 141.58 → 136.60 | 613.05 → 519.24 | 24.0 → 28.1 | 5,389,872 → 6,328,376 | 514.62 → 438.08 |
| 0–15 swapped | 101.85 | 117.73 → 113.28 | 589.57 → 498.41 | 23.3 → 27.0 | 5,249,888 → 6,385,700 | 515.15 → 438.00 |
| 16–31 swapped | 101.78 | 120.89 → 112.99 | 579.77 → 486.24 | 21.0 → 26.2 | 5,450,208 → 6,389,964 | 514.98 → 437.77 |
| 16–31 repeat | 83.91 | 96.49 → 96.35 | 518.30 → 424.82 | 20.1 → 26.0 | 5,297,128 → 6,408,724 | 515.28 → 438.23 |
| 16–31 repeat swapped | 59.82 | 102.70 → 93.81 | 541.40 → 437.58 | 16.9 → 22.3 | 5,544,248 → 6,395,876 | 514.97 → 438.02 |

All 12 runs accepted Mathlib and matched the official declaration,
recursor and built-in counts. The median paired reduction was 5.2%
for elapsed time and 15.9% for CPU time. The reader took 24.3% longer.
The rest of the command finished 10.9% sooner. Peak RSS rose by 17.7%.
The last two pairs alone saved 4.4% elapsed and 18.6% CPU.

At that Arena revision Diesis placed 13th with 1,329.83 billion retired
instructions. To move past `kefir` at 980.85 billion would take over a 26.24%
reduction. If instruction count fell in proportion to CPU time, the
candidate would use about 1,119 billion and remain 13th. Scaling by
elapsed time gives 1,261 billion and the same place. These are scenarios.
Hardware counters were unavailable for this comparison.

### Counting work in Diesis and Leck on the same export

Leck placed third at Arena revision `f4fb1316` with 307.91 billion
instructions, close to the leader's 292.59 billion. I added temporary
per-worker counters to the Arena's Leck revision `0912109` and to the
Diesis code at `b3f4273`. Both ran the full Mathlib export locally on
eight workers. Leck normally uses four on the Arena. The following
figures are millions of events in the main value engines.

| Event | Leck | Diesis | Diesis / Leck |
| --- | ---: | ---: | ---: |
| Requests to intern an application spine | 213.40 | 256.63 | 1.20 |
| New application values | 114.22 | 119.76 | 1.05 |
| Arguments stored in those applications | 450.57 | 472.73 | 1.05 |
| New values of all kinds | 186.81 | 215.93 | 1.16 |
| Environment pushes | 410.85 | 203.24 | 0.49 |
| Checked application inferences | 28.79 | 52.13 | 1.81 |
| Arguments in checked application inferences | 125.18 | 181.80 | 1.45 |
| Arguments in application inferences without checking | 46.12 | 27.20 | 0.59 |
| Entries into the comparison body | 32.98 | 47.39 | 1.44 |
| Full weak-head reduction calls | 11.99 | 97.01 | 8.09 |
| Weak-head calls leaving definitions folded | 104.73 | 190.50 | 1.82 |

For applications I counted `reg` and the flat spine probes in
`MkApp1`, `MkApp2` and `MkAppFlat`. Leck counts the full argument
vector at `infer_app`. Diesis counts the suffix after any cached
prefix in `InferApp` and includes `TypeOfCore` applications in the
unchecked row. Comparisons count `compare` and `IsDefEqBody`. The
engines have different boundaries for admission, the separate machines
for scalar computations and the work within a call. These counts
cannot assign instructions to methods. They do show that a fourfold
difference in the number of newly built applications cannot explain
the score gap.

In a second Leck run with four workers, 46.72 million of 72.87 million
calls to `check` on applications found a verified type. For 37.76
million the type id already equalled the expected id. Leck preserves
let values and beta arguments through this check.

I measured a related opportunity in Diesis without making any checking
decision from it. The short constant application path checked 77.08
million arguments that were themselves applications. Of those, 41.97
million also needed a value for substitution. In a temporary table
cleared with each store, 32.26 million repeated a previous value and
inferred type. Only 3.65 million of the repeats entered checked
application inference again. Counting the work under the outermost
matching arguments through the domain comparison, before evaluating
the argument for substitution, gave 41.17 million of 438.14 million
steps and 13.17 million of 256.86 million application probes.

Another 1,200 repeats of a value had a different inferred type id.
Even agreement on both ids would be insufficient evidence that the
argument was checked. Evaluation can erase an ill-typed argument of
a constant function or a let. A checked-type cache keyed by values
would need a representation that preserves these obligations.

### Avoiding weak-head reduction on values already in normal form

The largest apparent discrepancy in the table came from asking for
weak-head normal forms. A separate Diesis run counted 97.14 million
full calls. In 79.41 million the input was neither a constant, an
application nor a projection. None of those calls changed the value.
Of the remaining calls, 9.85 million missed the memo. The four-worker
Leck run had 8.68 million full misses. For reduction with definitions
folded, excluding everything except applications and projections left
60.89 million misses in Diesis. Leck recorded 62.23 million misses.

The value checker now returns immediately for kinds without a rule.
Evaluation already handles beta and let reduction. Core reduction can
act on applications and projections, and full reduction can also
unfold a constant. The existing reduction loops still check the stack,
fuel, cancellation and memory budget. A declaration whose type needs
no steps to infer and recognize as a sort is charged one step so it
also observes cancellation. The first prototype missed this case and
failed the fork cancellation test on all three profiles.

These local timings compare `b3f4273` with three separate prototypes on
the full file. Each pair shared a 16 GiB memory limit without swap,
used eight workers per build and exchanged CPU sets on the second run.
All twelve runs matched the Arena verdict and counts. Other jobs ran
on this host.

| Prototype | CPU s, pair 1 | CPU s, pair 2 | Elapsed s, pair 1 | Elapsed s, pair 2 |
| --- | ---: | ---: | ---: | ---: |
| Filter exact open evaluation lookups by previous environments | 503.70 → 517.23 | 489.26 → 494.38 | 118.82 → 120.55 | 114.86 → 114.73 |
| Also defer exact table insertion until the first conflict | 523.98 → 511.55 | 480.98 → 473.35 | 132.47 → 128.81 | 128.71 → 133.35 |
| Skip trivial weak-head calls, before the cancellation fix | 433.73 → 418.21 | 401.32 → 386.93 | 98.02 → 87.82 | 81.43 → 82.79 |

I left both table experiments out. The second complicates session
accounting for a small CPU reduction and mixed elapsed results.
The weak-head change saved 3.6% CPU in each pair and reduced steps
from about 438 million to 413 million.

### Checking the JIT under Cachegrind

I repeated the [10,000-declaration experiment](#evaluator-dispatch-and-a-software-instruction-count)
with `DOTNET_JitDisasm` enabled for `Eval`, `InferApp`, the expression
indexer and `CountTraverse`. At Valgrind's default minimum guest
address, the listings showed the JIT retrying all four with
`MinOpts`. That reproduced the old result of 9.073 billion guest
instructions for `b3f4273`.

With `--aspace-minaddr=0x100000000` in addition to `--smc-check=all`,
the final listings for `Eval` and `InferApp` showed `FullOpts` in
every run. I kept tiering off and measured the second invocation
of the checker in the same process, including the reader. Each row
gives the mean of two runs. The largest difference within a pair was
0.004%. All passes matched the reference verdict and counts.

| Build | Guest instructions, billions | Change from submission |
| --- | ---: | ---: |
| Submission `79909545` | 5.2271 | — |
| Before the weak-head change, `b3f4273` | 4.3538 | −16.71% |
| Weak-head change including the cancellation fix | 4.3156 | −17.44% |
| Separate experiment combining evaluation cache handling on `b3f4273` | 4.2590 | −18.52% |

The weak-head change alone saved 0.88% on this sample. Combining
cache handling saved 2.18% and remains an experiment. The sample uses
one worker and omits startup and most of Mathlib. A full-file hardware
measurement is still needed to compare with Arena scores.

### Full Mathlib after the weak-head change

I compared the corrected build with the submitted `79909545` using
Release builds on SDK 11.0.100. Each pair started together on CPUs
0–15, eight workers and a 16 GiB memory limit without swap per process.
I exchanged CPU sets for the second pair. The first pair overlapped
the rest of the Arena replay and profiling on sibling threads.
Other workloads remained active. The input hash and all four reports
matched Arena revision `f4fb1316`.

| Pair | Elapsed s | CPU s | Reader s | Peak RSS KiB | Steps, millions |
| --- | ---: | ---: | ---: | ---: | ---: |
| First | 87.28 → 82.15 | 498.66 → 406.86 | 16.3 → 20.8 | 5,282,992 → 6,364,264 | 515.28 → 412.85 |
| Swapped | 79.51 → 76.48 | 453.03 → 372.69 | 16.3 → 20.3 | 5,533,636 → 6,441,468 | 515.21 → 412.74 |

The median paired reduction was 18.1% in CPU time and 4.8% in elapsed
time. Peak RSS rose by 18.4%. Applying the CPU ratio to the submission
gives a hypothetical 1,090 billion instructions. The elapsed ratio
gives 1,265 billion. Both would place 13th on the board checked at
00:50 UTC on 19 December 2026. Hardware counters were unavailable.

The corrected build passed all 1,896 tests on each of the three Lean
profiles. Disabling full reduction of projections in a test build
caused the new applied-field test to fail. On all 278 Arena inputs
the corrected build matched the published exit codes and counts,
including 150 required accepts, 98 required rejections and 30 cases
where the Arena permits either result.

### Six experiments on application checking and lookups

I tested six separate Release builds from `1a538bf` on SDK 11.0.100.
The two prefix columns use the warm Cachegrind procedure above, including
the reader. I checked the optimized JIT listings and both passes on each
prefix. The 10,000-declaration prefix has 784,177 terms. The longer one
ends at line 2,622,453 and has 2,438,940 terms.

Each experiment in the last two columns ran once on full
Mathlib using four workers, normal tiering and a 16 GiB memory limit
without swap. CPU includes system time. The control row gives medians
of three runs on CPUs 28–31. The experiments used CPUs 0–3 through
20–23 in table order under varying load, so these times cannot
isolate a change's effect.

| Build | 10,000 declarations | 25,000 declarations | Full CPU s | Full elapsed s |
| --- | ---: | ---: | ---: | ---: |
| Control, guest instructions | 4,315,816,835 | 16,327,304,994 | 370.15 | 118.54 |
| Use inline arrays for short application buffers | +0.20% | +0.20% | 341.87 | 114.86 |
| Remember declared universe checks by level and parameter set | −1.35% | −0.63% | 383.22 | 123.78 |
| Check application heads first and reuse constant and closed matches | −0.58% | −0.63% | 392.52 | 125.59 |
| Intern environment pushes exactly | +0.28% | −0.30% | 429.30 | 137.66 |
| Read a universe node in one checked lookup | −1.61% | −1.28% | 413.39 | 136.29 |
| Inline expression block lookup, read level flags directly and reuse constant matches | −2.72% | −1.44% | 387.92 | 130.10 |

The constant match alone saved 0.47% on the shorter prefix. A separate
lookup for closed compound patterns cost 0.17%. Neither variant was
timed on the full file. Exact interning reduced full-file steps from a
median of 410.81 million to 410.18 million. Its instruction change
switched sign between prefixes. The inline array experiment aimed to
enable dynamic profiling on methods with loops and `stackalloc`. The
prefix runs disabled tiering, so they measure only the buffer change.

I repeated the last two experiments alongside the control and exchanged
CPU sets for the second pair. The universe node runs used CPUs 8, 10–12
and 13–16. The combined lookup runs used 20–23 and 19, 24, 26–27.
Other jobs ran on this machine throughout.

| Experiment | CPU s, first pair | CPU s, swapped | Elapsed s, first pair | Elapsed s, swapped |
| --- | ---: | ---: | ---: | ---: |
| Universe node | 387.97 → 366.99 | 342.69 → 371.59 | 124.17 → 122.27 | 115.64 → 118.19 |
| Combined lookups | 359.12 → 342.25 | 349.34 → 324.26 | 115.03 → 109.35 | 112.42 → 105.81 |

I kept the combined lookup change. Both pairs used less CPU (4.7%
and 7.2%) and elapsed time (4.9% and 5.9%) for similar work. The
universe node change alone reversed direction in the second pair.
All six builds matched the published Mathlib counts and exit code.

The expression indexer still checks the live count before accessing
a block. The level flag lookup reads a node in place only in the
main arena or in the shared part below the fork boundary. Other ids
use the existing checked lookup. For a constant in an argument type,
the matcher can reuse an evaluation only when the expression,
effective universe substitution and session all match. A test build
that always used the empty substitution accepted a proof of
`P.{u} → Q` that applied a function of type `P.{0} → Q` to its premise.
The new regression test caught that fault.

A separate experiment combined evaluation cache handling, reuse of
argument slots and faster pattern matching. It saved 3.28% and 3.37%
on the two prefixes. Its single full run took 374.02 CPU seconds and
119.79 seconds elapsed. I left it out. These experiments overlap,
so their percentage changes cannot be added.

### Inline arrays under tiered compilation

With tiering on, the JIT listings for `InferApp`, `EvalNeutral`,
`EvalAppMulti` and `EvalRevAppMulti` changed from immediate
`FullOpts` to instrumented code followed by Tier 1 with synthesized
profile data. On the 10,000-declaration sample, the first comparison
gave 11.064 billion guest instructions for the control and 8.054
billion for inline arrays. The number of compilations varied during
the measured window. In three fresh comparisons the control used
8.263–8.604 billion and the trial used 7.455–9.036 billion. The
paired changes were −1.04%, +5.02% and −9.77%. The first saving
of 27.2% did not reproduce.

Two native four-worker pairs on CPUs 16–19 and 20–23 also changed
direction after swapping CPU sets. CPU time went from 469.16 to
451.61 seconds, then from 456.32 to 464.98 seconds. Elapsed time
went from 148.53 to 141.61 seconds, then from 143.15 to 144.99
seconds. I left the inline arrays out.

### Comparing the combined lookups with the Arena submission

I kept only the three changes in the combined lookup build. I repeated
the eight-worker comparison against `79909545` on CPUs 0–15, alternating
even and odd CPU sets. The first pair overlapped the Arena replay and
the second overlapped testing. All four reports matched the published
Mathlib counts. Each process had a 16 GiB limit without swap.

| Pair | Elapsed s | CPU s | Reader s | Peak RSS KiB | Steps, millions |
| --- | ---: | ---: | ---: | ---: | ---: |
| First | 94.08 → 85.67 | 504.74 → 379.71 | 16.5 → 20.7 | 5,496,676 → 6,307,480 | 515.07 → 412.66 |
| Swapped | 94.48 → 90.32 | 498.08 → 409.29 | 17.4 → 21.2 | 5,303,844 → 6,450,588 | 514.80 → 412.56 |

The median paired reductions were 21.3% in CPU time and 6.7% in elapsed
time. Peak RSS increased 18.2%. Multiplying the submission's instruction
count by the respective time ratios gives 1,047 billion and 1,241 billion.
Both estimates would rank 13th at `f4fb1316`. Hardware instruction
counts were unavailable. The Arena still ranks the submitted build.

The build matched all 278 published exit codes and counts on inputs
verified by SHA-256, including the 98 required rejections. All 1,897
tests passed on Lean 4.36.0, 4.37.0 and 4.37.1.

### Where the instructions differ from Leck

I compared `915b3ce` with a local Release build of Leck `0912109` on
the same two prefixes of the Mathlib export. Both used one worker.
I copied the input through declaration 10,000 and 25,000 respectively
without changing any proof. The two files contain 784,177 and 2,438,940
terms. Diesis ran the checker twice in one process with tiering off.
I counted the second invocation, including loading, with Cachegrind.
For Leck I counted the whole command with Callgrind. Both tools were
Valgrind 3.26.0. The different starting points favor Diesis. These
are local guest instruction counts. They omit most of Mathlib and
cannot establish a hardware score or a rank.

| Declarations | Diesis | Leck | Ratio |
| ---: | ---: | ---: | ---: |
| 10,000 | 4,198,754,737 | 1,660,357,942 | 2.53 |
| 25,000 | 16,092,472,269 | 6,340,391,884 | 2.54 |

I repeated the shorter comparison using Callgrind with instruction
addresses on both sides. I summed the execution counts at each address,
excluding the inclusive cost lines after `calls=`. The sums matched
each run's reported total. I matched addresses against disassembly of
the Leck executable and the code records in the runtime JIT dump whose
names contain `Diesis.`. The table gives millions of executed x64
instructions, classified by mnemonic. It includes the final evaluator
experiment described below.

| Instruction group | Leck | Diesis before | Diesis after |
| --- | ---: | ---: | ---: |
| Push, pop, call and return | 172.45 | 472.11 | 376.03 |
| Moves (`mov*` and `vmov*`) | 565.47 | 1,410.13 | 1,338.93 |
| Address calculation (`lea`) | 61.97 | 258.18 | 235.02 |
| Compare, test and jumps | 441.69 | 1,038.62 | 1,050.97 |
| Other classified instructions | 371.21 | 578.72 | 544.17 |
| Outside the disassembly matched above | 47.55 | 424.81 | 424.21 |
| Total | 1,660.34 | 4,182.56 | 3,969.33 |

Moves, comparisons and jumps together accounted for 1,442 million
of the 2,522 million extra instructions in the original comparison.
The groups describe guest instructions. A move can serve many
purposes, and many comparisons are required by the kernel. The counts
do not say how much work can safely be removed.

The original Diesis profile attributed 1,818 million instructions to
`ValueChecker` methods and 659 million to `ValueStore` methods,
counting only instructions in the methods themselves. The largest
individual method was `InferApp` at 205 million, or 4.9% of the run.
The more useful clue was the 44.60 million calls across the matched
Diesis code, against 15.95 million across Leck's executable. For
example, `Eval`, `EvalCompound` and `EvalApp` each saved six registers
and looked up the same expression on the path through all three.

### Sharing argument lists and reducing evaluator calls

I tested three ways to reduce the work per application.

* **Shared argument lists.** During loading I decoded short applications
  of constants into reverse argument lists. A partial application can
  use a suffix of a longer list. Negative entries encode bound variables
  directly. Ordinary evaluation, reverse evaluation and structural
  matching read the same lists. A diagnostic stopped counting around
  the preparation pass only, keeping the lists for checking.
* **Combined evaluation.** Pass the node by reference and use one cache
  lookup and insertion path for applications, projections and function
  types. A separate variant kept the newest result in the direct slot
  and inserted only displaced results into the exact table. A bit filter
  ruled out probes for environments that could not have been displaced.
* **Fewer calls.** On top of combined evaluation I asked the JIT to inline
  expression access, environment lookup and evaluation dispatch, moved
  exceptions out of two hot paths and compared bound variables directly
  inside the argument matcher. Let bodies still use the current stack
  frame. The evaluator retains the depth guard, checks the same cache
  keys and evaluates arguments in their original order.

Each row compares the second invocation with the Cachegrind control
above. The preparation diagnostic omits work and measures only the
potential benefit of having the lists available.

| Change | 10,000 declarations | 25,000 declarations |
| --- | ---: | ---: |
| Shared argument lists | +0.31% | +0.82% |
| Shared lists excluding preparation | −1.33% | −0.24% |
| Combined evaluation | −2.18% | −2.41% |
| Combined evaluation with displacement | −2.38% | −2.42% |
| Fewer calls | −5.05% | −5.33% |

All passes agreed on verdicts and counts. The fuel totals stayed at
1,451,863 and 6,678,238. The diagnostic attributed about 69 million
and 172 million instructions to preparing the lists. Even free
preparation would save only 0.24% on the larger sample. The extra
displacement logic saved 2.33 million instructions over combined
evaluation alone on that sample, about 0.015%.

I also ran concurrent pairs of eight-worker Release builds with tiering
enabled on full Mathlib. Each process had 16 GiB and no swap. I used
CPUs 16–23 and 24–31 for the lists, 0–7 and 8–15 for the other two
experiments and swapped sets on the second run. Other measurements ran
on this host. All twelve runs matched the published Mathlib verdict and
counts. CPU includes system time.

| Change | CPU s, first | CPU s, swapped | Elapsed s, first | Elapsed s, swapped |
| --- | ---: | ---: | ---: | ---: |
| Shared lists | 479.09 → 492.85 | 487.81 → 508.81 | 103.25 → 112.09 | 109.20 → 119.26 |
| Combined evaluation with displacement | 461.60 → 470.23 | 430.39 → 403.74 | 118.60 → 116.56 | 96.91 → 95.06 |
| Fewer calls | 414.25 → 418.25 | 456.10 → 437.15 | 83.96 → 84.71 | 90.82 → 89.41 |

I kept the version with fewer calls based on both prefix instruction
counts and the simpler cache handling. It reduced calls in matched
code to 38.21 million. The change in pushes, pops, calls and returns
accounted for 96 million of the 213 million guest instructions saved
in Callgrind. The tradeoff is code size. With tiering off, the JIT
listing for `InferApp` grew from 6,490 to 11,134 bytes. The two native
pairs changed direction, so a speedup on the full input remains
unconfirmed. Full-file retired instruction counters were unavailable.

The new regression test supplies a proof of `P Y` where a function
expects `P X` under two binders. A fault that always selected the
most recent argument made the checker accept the ill-typed application
and the test failed. With the correct index, all 1,898 tests passed on
each of Lean 4.36.0, 4.37.0 and 4.37.1. I also verified all 278 input
hashes against the published results and matched every exit code and
count, including all 98 required rejections.

### Full Mathlib against the submission after reducing calls

I repeated the eight-worker comparison against `79909545`, swapping
the even and odd CPUs within 0–15. Each process had 16 GiB without
swap. Both pairs overlapped other work, including tests. All four
runs matched the published counts.

| Pair | Elapsed s | CPU s | Reader s | Peak RSS KiB | Steps, millions |
| --- | ---: | ---: | ---: | ---: | ---: |
| First | 91.76 → 86.64 | 509.99 → 405.48 | 17.6 → 23.4 | 5,349,408 → 6,470,540 | 515.40 → 412.57 |
| Swapped | 105.39 → 100.01 | 546.82 → 462.39 | 22.0 → 25.9 | 5,418,640 → 6,401,840 | 515.15 → 412.67 |

The median paired reduction was 18.0% for CPU time and 5.3% for
elapsed time. Peak RSS increased 19.6%. Scaling the submission's
1,329.83 billion instructions by those time ratios gives 1,091 billion
and 1,259 billion respectively. Both would place 13th on the board at
`f4fb1316`. The CPU estimate changed from 3.58 to 3.73 times the leader
between sets of runs. Timing varies enough that these estimates cannot
resolve the effect of the evaluator change. The official entry remains
`79909545`.

### Reusing checks between declaration signatures

I measured how often the result of one constant application supplies
an argument to another at `aaa3f1f`. The diagnostic ran on full Mathlib
with eight workers. It considered newly inferred results in the short
constant path where the result and the expected domain were both
applications. It tracked later reads of the same checked result through
both cache routes after the visibility and universe checks. A result
with no later hit might still have another use after eviction.

There were 17,908,972 cases. Grouping by producer name and arity,
consumer name and argument position gave 711,369 keys. Of those,
388,584 occurred once. The 233 keys seen at least 10,000 times
accounted for 8,005,028 cases. A key describes a potential program
for comparing types. It cannot establish that two instances agree.

Of 14,085,511 structural matches, 4,196,373 cached results had another
13,865,581 reads. I split the remaining matches by whether walking the
two expressions in parallel reached only pairs of bound variables,
sorts or constants with the same name, descending through applications
headed by constants. This classification ignores the actual argument
values and universe comparisons. It only estimates which checks might
reduce to a list of slot and level comparisons.

| Matched results without another cache hit | Cases | Calls to `EvalRev` building results | Open application misses |
| --- | ---: | ---: | ---: |
| Paired syntax as above | 6,611,695 | 23,266,275 | 6,824,265 |
| Other shapes | 3,277,443 | 54,749,506 | 12,814,642 |
| Whole run, all uses of `EvalRev` | | 391,172,617 | 83,640,907 |

In the first row only 64,576 cases had no level pairs to consider.
The second row accounted for 70% of the calls in these two groups.
The 100 expected domain expression ids with the most such work
covered 39,027,269 calls, compared with 17,977,808 for the top 100
pairs of result and domain expression ids.

That concentration suggested reversing the comparison. For instance,
when a consumer expects `Eq α x y` with all three arguments in its
environment, the values of those arguments are already available.
Walk the producer's result arguments against these values in the
producer's environment. Check the constant name, arity and instantiated
levels. An unsupported case or a mismatch requires the usual path.

I tested this as a prediction in a second full run. The ordinary
checker still built and checked every result. Of 17,911,202 cases,
15,221,031 expected a constant applied to bound variables. The reverse
comparison predicted 12,194,342 matches. Every positive prediction
agreed with the ordinary structural check on this input. The support
masks of these results indicated 21,270,950 argument slots to capture,
an average of 1.74 per prediction, before storing the expression,
substitution and cache metadata.

Among the positive predictions, 8,478,843 had no later cache hit.
Constructing them accounted for 52,080,070 of 391,160,509 reverse
calls (13.31%) and 13,679,774 of 83,639,743 reverse application
misses (16.36%). These are shares of evaluator work before the cost
of matching and retaining a deferred type. The experiment measures
neither an instruction saving nor soundness on other inputs. Any
implementation would still need to check every argument and preserve
the cached judgment, including visibility and universe checks, so a
shared proof cannot cause exponential rechecking.

I tried two changes to the common argument checks independently in
scratch builds. The first cached a decoded rule for a binder in the
loaded part of the arena. It handled variable domains and applications
of a constant to one or two variables, keeping the usual head and
universe checks. The second recognized just a variable domain directly
and read the body once to decide whether the argument was needed.
Neither trial deferred results or changed how checked types were stored.

| Version | Warm 10k guest instructions | Warm 25k guest instructions |
| --- | ---: | ---: |
| Baseline | 3,986,414,588 | 15,233,533,151 |
| Cached binder rule | 3,997,216,454 (+0.27%) | 15,263,206,651 (+0.19%) |
| Direct variable check | 3,982,871,566 (−0.09%) | 15,224,711,256 (−0.06%) |

These were single-worker second passes under Cachegrind with tiering
off, including the reader. All six passed with identical fuel within
each prefix. I also ran each trial against the baseline with eight
workers per process, swapping CPUs 0–7 and 8–15 for the second pair.
Each had 16 GiB without swap on a busy host. CPU includes system time.

| Change | CPU s, first | CPU s, swapped | Elapsed s, first | Elapsed s, swapped |
| --- | ---: | ---: | ---: | ---: |
| Cached binder rule | 408.35 → 422.60 | 422.86 → 413.83 | 85.65 → 87.02 | 85.45 → 85.87 |
| Direct variable check | 392.92 → 395.08 | 394.36 → 394.42 | 82.19 → 82.40 | 82.27 → 83.56 |

All eight paired runs and both diagnostics matched the published
Mathlib verdict and counts. I dropped both changes. The rules cost
more guest instructions on both prefixes and the direct check saved
less than 0.1% on either. Full Mathlib retired instruction counts
remain unavailable.

### Caching the judgment after a reverse match

I tested two implementations of the preceding prediction on scratch
copies of `0bbd150`. Both passed the expected domain, its argument span
and the universe substitution into inference. When the expected domain
was a constant applied to bound variables, the checker tried to match
each producer result argument against the corresponding consumer value.
The head, arity and instantiated universes also had to agree. Both
trials checked the producer's arguments first and retained the ordinary
fallback, including for spines longer than the stack buffer.

* The immediate version interned the producer head applied to those
  consumer values. The caller still checked the resulting type.
* The deferred version stored a tagged index in the checked type slot.
  A successful match completed the caller's comparison. The index
  referred to the head and a copy of the argument values in the same
  store. A later cache hit after the normal scope checks interned the
  application once and retained its id for both cache routes. Session
  reset and compaction discarded the records.

Both passed all 1,898 tests on Lean 4.36.0. I also repeated the
shared proof test at nine depths from 6 to 24. Both matched the
baseline throughout. At depth 14 the closed proof cost 45 steps
and the open proof 31, compared with 49,152 and 16,387 in the older
trial that dropped the judgment. At depth 24 the costs were 75 and
51. Preserving the judgment addressed the exponential rechecking.

A separate eight-worker diagnostic ran the ordinary reverse evaluator
on every successful match and compared its value id with the interned
head and arguments from the deferred record. All 12,190,200 matches
in 27,284,937 attempts agreed. In that run 3,715,207 records were
requested later, with 12,111,744 reads. The other 8,474,993 had no
later read. Each record held three words plus its arguments. They
used 18.48 bytes on average, 214.85 MiB cumulatively and at most
315.47 KiB of live entries in one store. These figures exclude spare
capacity. The diagnostic itself constructed the values for verification.

I measured guest instructions with the same single-worker warm
Cachegrind setup as above, including the reader.

| Version | 10k declarations | 25k declarations |
| --- | ---: | ---: |
| Baseline | 3,986,418,095 | 15,233,325,388 |
| Immediate | 4,022,612,206 (+0.91%) | 15,351,372,720 (+0.77%) |
| Deferred | 4,010,756,629 (+0.61%) | 15,321,896,731 (+0.58%) |

A control passed the same expectation as the immediate trial and
called a non-inlined helper that always fell back. It used 4,010,003,052
instructions (+0.59%) on the 10k prefix. This includes the call, the
new branches and any differences in generated code. That alone cost
almost as much as the net increase for the deferred trial. Deferred
construction changed fuel from 1,451,863 to 1,451,799 on the shorter
prefix and from 6,678,238 to 6,679,159 on the longer one. The immediate
version matched baseline fuel on both.

On full Mathlib I ran the three builds concurrently, rotating through
CPUs 0–7, 8–15 and 16–23. Each used eight workers and had 16 GiB
without swap. These are means of the three runs per build. CPU
includes system time.

| Build | CPU s | Elapsed s | Peak RSS KiB | Steps, millions |
| --- | ---: | ---: | ---: | ---: |
| Baseline | 467.65 | 113.02 | 6,391,920 | 412.55 |
| Immediate | 481.41 | 111.53 | 6,401,064 | 412.66 |
| Deferred | 473.48 | 111.43 | 6,367,205 | 412.49 |

All nine runs and the diagnostic matched the published verdict and
counts. Other work overlapped the comparisons, including the diagnostic
on sibling CPUs 32–39 during parts of the last two rotations. The
timing differences changed sign. Hardware counters were unavailable.
I dropped both implementations because neither reduced instructions
on either prefix. Any further trial would need to avoid carrying the
expected domain through the common inference path and check how
delayed value construction affects traversal limits and cache lifetimes.

### Checking open cache candidates

At `44bff06` the checker read an expression's support mask before
looking for an open cache entry. The mask says which bound variables
the two environments must agree on. It is needed only when the
expression and substitution match but the environment ids differ.

In an eight-worker full Mathlib diagnostic with the original indexing,
166,636,720 of 482,733,708 lookups found no candidate and 130,594,426
matched the environment id. Together these account for 61.57% of
lookups. Of the other 185,502,562 candidates, 82,209,046 passed the
agreement test. These are counts of table queries. Some inference
queries previously shared a mask read.

I made three cumulative changes. The store returns a candidate and
the checker tests environment agreement before using it. The comparison
shifts the mask as it consumes pushes and visits only the indicated
entries in a pair of dense frames. Finally, the index for a triple
starts with the hash of the expression and substitution, which is
also the key for the direct table. Both tables still verify their keys.
Changing the index changes which direct entries collide and can change
the number of steps.

| Warm Cachegrind run, one worker | 10k declarations | 25k declarations |
| --- | ---: | ---: |
| Baseline | 3,986,667,024 | 15,233,990,310 |
| Defer support lookup | 3,939,786,672 (−1.18%) | 15,058,579,550 (−1.15%) |
| Also simplify agreement | 3,912,845,466 (−1.85%) | 14,927,591,924 (−2.01%) |
| Also share the hash calculation | 3,884,583,807 (−2.56%) | 14,807,528,685 (−2.80%) |

On full Mathlib the first two variants and baseline rotated through
CPUs 0–7, 8–15 and 16–23. Mean CPU seconds including system time
were 470.49, 475.38 and 476.00 respectively. With all three changes
the two pairs on 0–7 and 8–15 gave 477.62 → 467.48 and 429.68 → 434.88
CPU seconds. Elapsed seconds were 108.35 → 108.59 and 90.49 → 91.83.
Each process used eight workers with 16 GiB and no swap. Other work
overlapped these measurements. I kept the changes on the strength of
the two instruction samples. They establish no full-file speedup or
hardware instruction count.

Both versions with the simpler comparison passed 1,905 tests on
each of Lean 4.36.0, 4.37.0 and 4.37.1 and matched the published
exit codes and counts on all 278 hash-verified Arena inputs, including
98 required rejections. Omitting the inferred type's environment check
in a faulty build let ill-typed applications through at six binding
depths. A second fault lost the offset when one side reached a frame
first. The new tests caught all seven cases.

### Which application values need a second representation?

I instrumented the entire eight-worker Mathlib check at `44bff06`.
The normal checker decided every case and matched the published
verdict and counts. Each newly interned application got two kinds
of observations for its lifetime in the store.

* Did another application interning request find this same value?
* Which parts of the checker accessed its value node? I counted
  direct node accesses in the value checker, the store's kind accessor
  and the application builder's head checks. A kind test counts even
  if no argument is read. Reads through the checker files for reduction
  and definitional equality form the conversion group below.

The store created 119,998,591 applications holding 473,516,094 argument
slots. There were 136,995,772 subsequent interning hits, concentrated
on 34,549,478 of those applications. The table partitions the new
applications by recorded use.

| Node access | No later interning hit | At least one later interning hit |
| --- | ---: | ---: |
| None recorded | 18,434,422 | 12,151,503 |
| Conversion only | 47,075,276 | 10,673,931 |
| Any other access | 19,939,415 | 11,724,044 |

The first two rows of the first column account for 65,509,698
applications and 276,980,388 argument slots. This suggests testing
a conversion engine that works on a source expression, environment
and universe substitution together. It could inspect the head and
follow an argument without interning the whole application first.
It would have to represent both sides this way through unfolding
and reduction to reach the second row.

These are retrospective counts. They do not show that the checker
can identify the group in advance or save the same fraction of
instructions. The diagnostic did not count uses of ids alone, memo
lookups, openness bits or the effects on interning of parent terms.
An alternative representation still needs a way to recognize shared
results and must preserve checking of erased arguments.

### Reducing and comparing applications straight from the export

At `7f87ebc` I tested the design suggested by the preceding counts.
On an ordinary evaluation miss for an open application of a constant,
the prototype kept the evaluated head, source argument ids, environment
and universe substitution together. It used this representation for
up to 32 arguments in open environments outside scratch and direct
calls. Other cases used the existing evaluator. A projection could
read one slot and an unfolded lambda could skip an unused binding.
Argument comparison, recursors and the other readers evaluated each
requested slot once and wrote the result back. Argument type checking
still ran.

The open evaluation table continued to share the same expression under
equivalent environments. Different expressions that evaluated to the
same application could now acquire separate ids. I tested two ways
of recovering that sharing.

* **Merge on comparison.** Before general conversion, look for identical
  heads and arities and recursively check every argument for exact
  agreement. Link matching applications to a common representative.
* **Remember demand.** Record which source expressions reached argument
  comparison or the conversion body. On a later evaluation miss for
  such an expression, use the original eager evaluator and interner.

All four instrumented runs matched the verdict and counts on the first
100,000 declarations with eight workers. Records include newly interned
applications and deferred applications. Comparisons count entries into
`IsDefEqBody`. The table gives millions of events.

| Version | Records | Deferred slots | Slots never evaluated | Comparisons | Fuel |
| --- | ---: | ---: | ---: | ---: | ---: |
| Original | 13.53 | 0 | 0 | 5.07 | 41.90 |
| Source arguments | 36.84 | 104.53 | 22.96 | 22.79 | 88.15 |
| Merge on comparison | 33.22 | 95.61 | 18.83 | 12.66 | 69.13 |
| Remember demand | 25.13 | 37.88 | 12.19 | 14.93 | 67.12 |

With the counters removed, the source argument version used 4,569,370,148
guest instructions against 3,883,752,623 on the 10k prefix (+17.65%)
and 18,363,429,256 against 14,807,447,088 on 25k (+24.01%). These
were warm single-worker Cachegrind measurements with tiering off,
including loading. They precede the copy fix below.

The first prototype passed all 1,905 tests on Lean 4.36.0 but failed
on full Mathlib. The single-worker retry reported an internal error
at `ModularGroup.T_S_rel`, declaration 247,252. Reduction of an initially
closed term could reach a deferred application before switching stores.
Marking the application open at construction did not prevent the copy.
I changed the prototype to resolve its arguments in the source store
before transferring the application.

The corrected build passed the same 1,905 tests. On full Mathlib
the eight-worker pass fell back to one worker after reporting 400,000
checks. The retry passed the earlier failure and exhausted its stack
on `Int64.ofInt_eq_ofNat`, declaration 282,634, after 281,373,387
traversal steps on that declaration. I stopped the experiment there.
The original checker matched the published Mathlib verdict and counts.
Its most expensive accepted declaration took 7,125,669 traversal steps.

I dropped all three variants. The 22.96 million untouched slots on the
100k prefix came with 23.31 million extra application records. Recovering
sharing during comparison or on a later evaluation left substantial
repeated work. The next design should recognize identical applications
before using their ids as keys for other computations.

### Returning a canonical term together with its checked type

At `7b8fb94` I asked inference to produce a value wherever a later
argument or the result type would need it. An earlier trial could do
this when the signature already required every argument. In this trial
the request propagated through nested applications. Inference checked
every argument as usual, filled the complete argument buffer on demand
and interned the head and arguments through the ordinary value store.
It recorded the optional value alongside the checked type, keeping the
existing visibility, universe, absent-read and environment checks.
Other cases fell back to ordinary evaluation.

The first build kept separate evaluation and inference tables. A second
build combined their exact entries for open expressions. An evaluation
entry alone could never establish a type. Inference could reuse the
value while still checking the expression. The direct tables for
different environments remained separate.

| Instrumented full Mathlib, millions of events | Original | Type and value | Combined table |
| --- | ---: | ---: | ---: |
| Ordinary evaluation calls | 1,042.42 | 944.22 | 916.10 |
| Compound evaluation calls | 392.92 | 354.40 | 337.30 |
| Reverse evaluation calls | 391.07 | 390.94 | 391.15 |
| New application values | 119.95 | 119.82 | 120.09 |
| Application interning hits | 136.95 | 148.72 | 142.04 |
| Entries into the conversion body | 47.46 | 47.41 | 47.45 |

Each run used eight workers and matched the published Mathlib counts.
A separate run compared all 101,581,525 values supplied by the first
build at argument positions with ordinary evaluation. All ids agreed.
In another run 8,582,369 of 15,700,894 applications built by inference
were already interned. Just 300,541 of the 15,700,894 were available
through the ordinary evaluation lookup at construction time.

| Warm Cachegrind, one worker | 10k declarations | 25k declarations |
| --- | ---: | ---: |
| Original | 3,884,527,744 | 14,807,382,270 |
| Type and value | 3,865,383,635 (−0.49%) | 14,759,216,044 (−0.33%) |
| Combined table | 3,843,810,690 (−1.05%) | Unmeasured |

These local guest counts include loading and use the second invocation
with tiering disabled. Both builds passed 1,905 tests on Lean 4.36.0.
I also verified the 278 input hashes and replayed all inputs on the
first build. Every exit code and count matched, including the 98
required rejections. I left both versions out. Even the combined
table changed little of the work in reverse evaluation or conversion
and required a second way to obtain a term value. The samples do
not establish a full-file instruction gain.

### How much of conversion repeats after checking the arguments?

I ran the original checker with a diagnostic table cleared on each
store reset. For each completed short constant application outside
direct and scratch calls I recorded the constant name, instantiated
level list, every inferred argument type id and the exact values used
by the dependent signature. Unused positions held the ordinary dummy
value. I counted the work of comparing each argument after inference
and of instantiating the result. The table made no decisions.

| Full Mathlib | First occurrence | Repeat |
| --- | ---: | ---: |
| Applications | 19,489,144 | 22,465,096 |
| Argument positions | 82,862,830 | 72,870,899 |
| Fuel comparing arguments | 200,805,364 | 156,314 |
| Ordinary application misses comparing arguments | 83,673,297 | 12,229 |
| Reverse evaluation calls instantiating results | 180,795,569 | 95,940,232 |

All repeated keys gave the same result type id. They accounted for
53.55% of applications but only 0.078% of argument comparison fuel.
Much of their remaining work went into building result types. Across
comparison and result construction together they accounted for
27,083,710 of 256,855,061 application interning requests on the file.
These figures exclude the cost of producing the key and validating
reuse. They also leave the work of checking each argument in place.

### Can one reduction justify a whole family of comparisons?

At `7b8fb94` I grouped pairs of values at the outermost conversion
cache miss, outside direct and scratch checks. I walked application
and projection edges on both sides. Each nonconstant value shared
between the two sides became a slot. Repeated references to a slot
had to agree. The key included arities, field selectors, constant
names and universe argument counts. Other leaves contributed only
their kind and sharing. The table spanned all eight workers and
never supplied a verdict.

Of 8,631,940 completed comparisons on Mathlib, 7,523,996 repeated
a shape. The repeats covered 164,580,294 of 274,335,442 conversion
steps (59.99%) and 72,811,671 of 117,865,641 ordinary application
misses under conversion (61.78%). The latter were 42.41% of the
file's 171,697,864 ordinary misses. These keys deliberately hid
information that could change the result.

In a second full run I included the actual universe ids in each key
and excluded keys containing fork-local levels from reuse. I rebuilt
each pair in a separate store, replacing the slots and other unsupported
leaves with distinct opaque variables. I tried equality by reduction
and congruence, with the original comparison's fuel as the deadline.
The trial could unfold definitions and reduce projections. It stopped
on a call to ordinary conversion and disabled K reduction and structure
eta expansion in the recursor path. The original checker still decided
every comparison.

| Outcome on a repeated key | Comparisons | Original fuel |
| --- | ---: | ---: |
| Stuck or missing a required declaration | 4,459,994 | 107,959,831 |
| Solved on the abstract pair | 538,649 | 10,124,303 |
| Abandoned | 2,013,065 | 31,858,559 |

A repeat means an earlier concrete success on that key. It does
not require an earlier abstract success. The solved repeats covered
3.69% of the 274,350,843 conversion steps and 2.45% of the 412,663,705
steps on the file, before the cost of matching. Both runs matched the
published verdict and counts. I did not introduce a cache. Using such
a result would require proving that the reductions remain valid under
substitution and checking the current universes, visibility and
dependencies. Neither run measured an instruction saving.

### Compiling recurring application trees for both evaluators

I tried compiling a sequence of operations for a tree of open
constant-headed applications in the compacted part of the expression
arena. A sequence reads variables and constants, checks the original
memo entries for nested applications, jumps past a subtree on a hit
and interns each result on a miss. Both evaluators use the same code
with their own variable lookup, traversal counts and memo rules.
The program contains syntax ids. All universe substitutions and
argument values come from the current evaluation. If an expression
does not fit the temporary buffers or has unsupported syntax, the
ordinary evaluator handles it.

At `b0b7266` the first trial compiled on the second sighting in a
16,384-slot table per checker. The second used a larger table shared
by forks of the same compacted arena. It waited for about six visits
before compilation. The visit counters were hints. A hit required
an exact root id in the published immutable program. Rolling the arena
back into its compacted prefix detached the table.

| Instrumented full Mathlib | Per checker | Shared |
| --- | ---: | ---: |
| Compilation attempts | 21,997,917 | 1,449,803 |
| Successful compilations | 12,619,307 | 756,023 |
| Executions | 70,434,286 | 79,696,260 |
| Interning requests from programs | 122,067,452 | 140,147,121 |
| All application interning requests | 256,755,923 | 256,790,269 |
| Ordinary evaluator calls | 754,800,478 | 714,524,212 |
| Reverse evaluator calls | 179,229,864 | 163,929,935 |

These runs used eight workers on CPUs 25–31. Sharing and delaying
compilation raised the average from 5.58 to 105.42 executions per
successful compilation. The shared version issued 54.58% of the
file's application interning requests from these programs. On average
each execution made only 1.76 such requests. Both builds matched the
published verdict and counts.

I removed the instrumentation and counted guest instructions under
Cachegrind with one worker, tiering off, second invocation including
the reader. The control came from `7b8fb94`, with identical checker
and test sources.

| Version | 10k declarations | 25k declarations |
| --- | ---: | ---: |
| Original | 3,884,527,744 | 14,807,382,270 |
| Per checker | 4,010,183,162 (+3.23%) | Unmeasured |
| Shared | 3,951,493,331 (+1.72%) | 15,300,175,961 (+3.33%) |

Fuel was unchanged on each prefix. I ran the control, the shared
version twice and the control again on all of Mathlib with eight
workers on CPUs 24–31, 16 GiB per process and no swap. In run order
CPU time including system time was 444.48, 473.04, 462.23 and
450.16 seconds. Elapsed time was 99.51, 105.38, 102.58 and 106.80
seconds. All four matched the published verdict and counts. The shared
version used 4.54% more CPU on average. The elapsed differences changed
sign. Hardware instruction counters were unavailable.

The first version passed 1,905 tests on Lean 4.36.0. The shared
version passed those and a new scratch test. The test repeatedly
applied a term of type `∀ x y : Prop, R (T x) y`, alternating the
two arguments and using a fresh checker each time. It then required
rejection of three wrong conclusions. A fault that read the last
argument for every variable in the reverse program failed this test
on a valid application. I dropped both versions. Fewer calls into
the recursive evaluators still left the variable reads, memo lookups
and interning work inside an extra interpreter.

### Repeated failures inside early argument comparisons

I matched Leck `0912109` and Diesis `e0dc70d` by export name id and
name on full Mathlib, using eight workers each. The 714,690 matched
declarations accounted for 411,065,885 of Diesis's 412,649,636 steps.
The comparison omits inductive groups, quotient declarations and 22
definitions outside the value checker. The two kernels count steps
differently, so I compared calls to corresponding operations.

Leck entered comparison 32,926,075 times and Diesis entered
`IsDefEqBody` 47,434,385 times. For each declaration I counted only
the excess calls where Diesis made more. Just 1,000 declarations
accounted for 9,530,207 of 17,320,867 excess calls (55%). In contrast,
the top 1,000 by excess checked application inferences accounted for
only 9.5% of that gap. The comparison ratio was 1.09 in the first
25,000 export groups and 1.45 thereafter.

The checker was retrying the same failed comparison under many
different parents. For example, let `K x y := x`. Comparing
`K x (Uⁿ P)` with `K x (Uⁿ Q)` first tries the unequal second
arguments. Unfolding then proves the two applications equal. With
`n` distinct first arguments and the same shared second arguments,
we could walk two chains of length `n` for each application.

I tried reducing the allowance to 3,072 steps per early attempt
within the usual declaration allowance. Matched steps fell to
391,455,839 but abandoned attempts rose from 118 to 3,649 across
the file. I dropped that trial. Instead, a completed failure under
the early deadline can now answer another early comparison of the
same two value ids in this declaration. Ordinary conversion ignores
the new entries. Interruptions never record the interrupted pair.
The explicit flag costs 32 KiB per main store.

An instrumented trial encoded the flag by pair order. Of the
33,522,186 matched steps saved, 29,339,973 came from the 1,000
declarations with the largest original comparison excess.

| Calls on matched declarations | Original | Reuse |
| --- | ---: | ---: |
| Comparison body | 47,434,385 | 37,869,564 |
| Weak head core | 171,734,736 | 114,755,868 |
| Try to unfold a head | 64,415,971 | 42,326,966 |
| Intern an application | 256,822,458 | 256,185,328 |

With the explicit flag I also ran Mathlib ignoring the new cache
answers and recomputing them. Of 8,145,909 predictions, 8,144,573
again failed to establish equality and none established equality.
The early comparison interrupted the remaining 1,336, including
nested comparisons, so those predictions remain unverified.

For the following runs I removed the instrumentation. The control
was built at `7b8fb94`, with the same checker sources as `e0dc70d`.
On a generated export with two declarations using the example above,
at sizes 8, 16, 32, 64 and 128, fuel went from 329, 913, 2,849,
9,793 and 35,969 to 203, 403, 803, 1,603 and 3,203. Changing one
retained argument caused both versions to reject at every size.
Cachegrind counted the second invocation with one worker, tiering
off and the reader included.

| Guest instructions | Original | Reuse |
| --- | ---: | ---: |
| Generated export, size 128 | 34,180,981 | 6,701,047 |
| First 10k declarations | 3,884,527,744 | 3,883,922,482 |
| First 25k declarations | 14,807,382,270 | 14,797,705,379 |

I ran the full file on CPUs 56–63 with eight workers, 16 GiB per
process and no swap. All four runs checked 714,712 declarations,
assumed four and had no failures or declines.

| Run order | Fuel | CPU seconds including system | Elapsed seconds |
| --- | ---: | ---: | ---: |
| Original | 412,663,804 | 392.50 | 81.34 |
| Reuse | 379,148,708 | 377.84 | 76.44 |
| Reuse | 378,997,778 | 373.47 | 82.80 |
| Original | 412,730,356 | 351.20 | 73.03 |

Average fuel fell 8.15%. Average CPU time rose 1.02% and both
timing differences changed sign between pairs on this busy host.
The early samples saved less than 0.1% of guest instructions.
Hardware instruction counters were unavailable. I kept the change
for the repeatable reduction in work on shared arguments. The
5.10-fold instruction ratio applies only to the generated example.

All 278 archived inputs matched the expected exit codes and counts,
including the 98 required rejections. All 1,909 tests passed on each
of Lean 4.36.0, 4.37.0 and 4.37.1. A fault build that allowed ordinary
use of speculative failures and disabled recording them in the
checker failed all three isolation cases and the shared proof test.

### What survives the changes to open prefixes and constant matching?

I checked the recorded builds at `c8a9757`, `cbcf0c7` and `beafb86`
against the source hashes in their debug symbols. On the first
100,000 declarations a one-worker Cachegrind run including startup,
with tiering off, went from 112,474,043,813 to 108,932,761,979 to
108,032,123,057 guest instructions. The first change removed open
prefix lookups and read cached constant values in the argument
matcher. The second wrote back successful constant matches. The
first change also saved 2.97% on a modified export retaining every
sixteenth theorem proof. That sample assumed the other theorems.
Only the separate native runs checked all of Mathlib.

By `88d59c3` the checker already filtered open prefix lookups and
read cached values of constants with universe arguments. I rebuilt
the control and isolated the remaining choices. Here and below the
meter counts the second invocation under Cachegrind with one worker,
tiering off, the reader included and optimized JIT code.

| Version | First 10k | First 25k |
| --- | ---: | ---: |
| Control | 3,884,102,980 | 14,798,074,737 |
| Skip the remaining open prefix probes | 3,875,106,558 | Unmeasured |
| Read and write matched constants as at `beafb86` | 3,869,147,535 | 14,759,174,387 |
| Both | 3,860,202,065 | Unmeasured |
| Use `EvalConst` for a matching name with universe arguments | 3,870,743,230 | 14,761,911,866 |

I kept the prefix filter. An axiom type can use a function on
`n` arguments as a partial application, then apply that same prefix
to `n` different final arguments. I used a bound function, repeated
one bound proposition as its argument, and made the final arguments
successive applications of a unary function. Replacing one of them
with a sort made both versions reject at sizes 8 through 256.

| Size | Fuel in either version | Control | Skip open prefix lookups |
| ---: | ---: | ---: | ---: |
| 64 | 261 | 3,109,702 | 4,388,393 |
| 128 | 517 | 3,624,557 | 8,640,633 |
| 256 | 1,029 | 4,640,862 | 24,483,442 |

The 0.23% saving on the short prefix hid a 5.28-fold cost at size
256. Rechecking shared prefixes cost instructions even though it
hardly needed reduction.

### Preserving shared types during argument matching

Let `B : Prop → Prop → Prop`, `T₀ x := x`, and `Tₙ₊₁ x := B (Tₙ x) (Tₙ x)`.
Here each repeated child is the same expression id. I generated an
export with five axioms including `take : (x : Prop) → Tₙ x → Q`
and `h : Tₙ P`, and checked the theorem `take P h : Q`. Changing
the type of `h` to `Tₙ Q` must fail. Both builds gave the expected
verdicts at depths 8, 12, 16, 18, 20 and 22.

The original structural matcher visited both children recursively
without sharing their work or charging traversal steps. The new
matcher checks leaves and follows at most one compound child in a
loop. A branch that would require a second descent goes back to
ordinary evaluation and conversion. The evaluator remembers results
and charges for node visits. Constants with universe arguments go
through `EvalConst` after the name check, avoiding a second
implementation of level-list substitution.

| Depth | Fuel in either version | Original guest instructions | One path |
| ---: | ---: | ---: | ---: |
| 12 | 58 | 4,131,708 | 2,811,331 |
| 16 | 74 | 24,267,120 | 2,874,591 |
| 20 | 90 | 345,769,278 | 2,882,427 |

I instrumented the original matcher separately on full Mathlib with
eight workers. Of 157,046,167 top-level attempts, 610,645 revisited
at least one application, projection or function type by expression
id within the same attempt. Those attempts accounted for 28,465,570
of 278,646,610 matcher calls. A repeated syntax id need not have
the same value, and these totals include work the evaluator now
performs instead. They measure exposure, not savings.

The new matcher used 3,880,464,251 guest instructions on the first
10k declarations and 14,794,331,413 on the first 25k, reductions of
0.094% and 0.025%. The roughly 120-fold ratio at depth 20 is specific
to the generated example. Hardware counts for full Mathlib remain
unavailable. I kept the change because the matcher can no longer
expand both branches recursively outside traversal accounting.

The uninstrumented build matched all 278 archived verdicts and
counts, including 98 required rejections. Mathlib checked 714,712
declarations, assumed four and had zero failures or declines. All
1,911 tests passed on each of Lean 4.36.0, 4.37.0 and 4.37.1.
The previous implementation and a fault that reported a match upon
seeing a second compound child both failed the two new traversal
budget cases. With enough budget the tests also require rejection
of an incorrect left or right branch.

### How much can one change to conversion save?

I compared two local Callgrind 3.26.0 profiles on the first 25,000
declarations of Mathlib. Each used one worker. Leck at `0912109`
used 6,340,391,884 guest instructions including startup. Diesis at
`7b8fb94` used 14,753,628,517 on the second invocation with tiering
off, including the reader. I checked the four assembly hashes against
the baseline and summed the costs at the instruction addresses,
excluding the inclusive lines after `calls=`. The sum matched the
profile total. I used the JIT address map for the calls below.

| Call in Diesis | Calls | Guest instructions including callees |
| --- | ---: | ---: |
| `CheckExport.RunCore` to `ExportReader.ReadFile` | 1 | 1,750,735,522 |
| `TypeChecker.AddChecked` to `ValueChecker.CheckDeclaration` | 24,026 | 11,362,281,624 |
| `ValueChecker.InferApp` to `IsDefEq` | 273,335 | 5,609,054,530 |

The third row is nested inside checking. Holding the rest of the
trace fixed and subtracting the entire third row still leaves
9,144,573,987 instructions, 1.44 times Leck's total. If the same call
appears recursively, this subtraction can count its savings twice.
The calculation covers direct calls from `InferApp` to `IsDefEq`.
It leaves the structural matcher, preparation of expected types and
other conversion sites in place. Matching Leck by changing only
the second row would require cutting that row by 74%. A different
representation could also change the work outside these calls.
These figures apply to the prefix, with the different startup
conditions above.

### Dependency walks and the choice of sample theorem

One trial at `7b8fb94` reused a stack and an open-addressed visited
set across walks for constant references and inductive occurrence
checks. A new walk advanced a stamp. It saved 1.56% on the 10k
prefix and 1.39% on the 25k prefix under warm Cachegrind. Fuel was
unchanged. The Lean 4.36.0 suite passed 1,909 tests. On full Mathlib
the baseline, trial, trial and baseline used 338.37, 346.96, 332.27
and 323.89 CPU seconds including system time, respectively. All
four accepted with the expected counts. The baseline timings alone
differed by more than either paired difference on the shared host.

At `3dfcc08` I counted first visits per walk across those paths.
The CLI also asks for the dependencies of one sample theorem after
checking. The last column counts each distinct expression id just
once across all the declarations reached by that query.

| Input | Walks | First visits | Of which in the axiom query | Distinct in the query |
| --- | ---: | ---: | ---: | ---: |
| 10k | 10,227 | 153,033 | 4,813 | 2,940 |
| 25k | 26,875 | 507,815 | 206,633 | 99,540 |
| Full | 324,614 | 5,640,035 | 1,257,471 | 562,591 |

I tried sharing a standard visited set and stack within the axiom
query alone. The 10k run fell from 3,880,464,251 to 3,879,992,288
guest instructions (0.012%). The 25k run fell from 14,794,331,413
to 14,676,628,523 (0.80%). Both matched the original fuel and
verdicts. The theorem sampled on the 25k prefix has a much larger
dependency graph than the one at 10k. On the full file there were
only 11 times as many first visits as at 25k, while checker fuel
grew by a factor of 57. I left both trials out. The custom set needs
careful collision and stamp handling to avoid missing a dependency. The
query-wide set retains every reachable expression id until the end
of the query. Neither trial established a full-file instruction gain.

### Indexing evaluations by the bindings an expression uses

I tried indexing open evaluations by the expression, universe
substitution and a hash of just the values bound to the expression's
loose variables. Two environments can then find an older result even
if the latest evaluation of the same expression used different
bindings. A hit still required the same expression and substitution
and either the same environment or exact agreement on all the used
variables. No hash established equality. The hash occupied one extra
word per slot so a resize could reuse it.

The first trial used this index for expressions with one variable
in the narrow support mask. The second used it for every narrow
mask. Both kept the original pair of tables for other expressions.
I used the same one-worker warm Cachegrind setup with tiering off.

| Build | 10k guest instructions | 25k guest instructions | 25k fuel | Full Mathlib fuel |
| --- | ---: | ---: | ---: | ---: |
| Control at `3dfcc08` | 3,880,464,251 | 14,794,331,413 | 6,657,065 | 378,989,984 |
| One variable | 3,947,917,200 | 15,088,004,850 | 6,661,659 | 378,652,497 |
| All narrow masks | 4,045,170,661 | 15,397,941,180 | 6,456,029 | 377,601,207 |

The full-file control included the dependency walk counters above.
Those counters did not charge fuel. Each full run used eight workers,
checked 714,712 declarations, assumed four and reported zero failures
or declines. Scheduling affects fuel. On the 25k prefix the broader
index saved 3.02% of fuel but cost 4.08% more instructions. Even the
one-variable version cost 1.99% more. I dropped both. Hardware
instruction counters were unavailable for the full file.

### Separating repeated work from the cost of evaluation

I grouped the **exclusive** instructions from the same two 25k
Callgrind profiles used above. I counted each instruction once.
The placement of inlined code differs between kernels. These groups
locate work in the compiled programs and only approximately match
operations between them.

| Group | Diesis at `7b8fb94` | Leck at `0912109` |
| --- | ---: | ---: |
| Evaluation and value storage | 6,397,582,844 | 3,318,317,638 |
| Inference and argument matching | 1,878,460,763 | 609,199,033 |
| All other work | 6,477,584,910 | 2,412,875,213 |
| Total | 14,753,628,517 | 6,340,391,884 |

The first row includes `ValueStore`, evaluation, application, environment
trimming, support and instantiation in the value checker. For Leck I
included evaluation, capture, instantiation, the index, environment
and value construction. The second includes the inference and checking
methods, direct matching in Diesis, and known type and sort lookups
in Leck. In both programs a caller's group excludes the cost of any
out-of-line callee. The first two rows account for 52% of the gap.
Eliminating that entire difference would still leave Diesis at 10.41
billion guest instructions. Both runs included the reader. Only the
Diesis run used a warm second invocation with tiering off.

For comparison, I matched eight-worker full Mathlib event logs from
Diesis at `329ee7f` and Leck by declaration order and name. The 714,690
common ordinary declarations exclude inductive groups, four quotient
operations and 22 other entries. Diesis requested 268,451,171 application
internings against 211,804,048 in Leck, yet created only 119,558,080
applications against 113,419,832. The ratio of checked application
inferences was larger at 52,173,683 against 28,644,427. The counters
have different boundaries. They do not measure instruction shares.

### Keeping results longer

I verified a trial on the older `7b8fb94` baseline. It raised the CLI
run size from 2²⁰ to 2²³ terms and made the direct-mapped tables in
each main store 16 times larger. The scratch stores kept their sizes.
Warm one-worker Cachegrind counts with tiering off were as follows.

| Prefix | Control | Longer runs and larger tables | Change |
| ---: | ---: | ---: | ---: |
| 10k | 3,884,527,744 | 3,874,743,378 | −0.25% |
| 25k | 14,807,382,270 | 13,558,179,103 | −8.44% |
| 100k | 94,500,789,392 | 88,821,665,400 | −6.01% |

Separate 25k Callgrind runs isolate the two effects. From 14,753,628,517
instructions, larger tables alone reached 14,646,906,418, longer runs
alone 13,765,402,878 and both together 13,504,748,796. Of the 988,225,639
saved by longer runs alone, 572,269,382 were in evaluation and storage.
I also tried longer runs alone on the experimental matcher below.
At 10k the count rose 0.69% and at 25k it fell 6.70%.

The older combined trial passed 1,905 tests on Lean 4.36.0 and matched
the control on 228 small exports. Both rejected three mutations of
the 25k input with the same failure counts on one and eight workers.
Full Mathlib ran in control, trial, trial, control order on eight
workers. CPU seconds including system time were 384.36, 402.75, 388.95
and 358.16. Mean peak RSS rose from 6.36 to 7.11 million KiB. Mean
fuel fell 5.46%. All four runs accepted with the expected counts.
I left the defaults unchanged. The extra memory is substantial, and
full-file hardware instruction counts remain unavailable.

### Widening the memo tables on demand

A second trial at `7b8fb94` doubled the previous trial's session
budget to 2,097,152 values per worker for up to eight workers. It
widened the main store's direct-mapped tables 16-fold between
declarations once the store held 16,384 values. Each old slot was
copied to all 16 possible positions under the wider mask. Lookups
still checked the key and stamp.

| Prefix | Repeated control | Widen on demand | Change |
| ---: | ---: | ---: | ---: |
| 10k | 3,884,625,358 | 3,920,681,655 | +0.93% |
| 25k | 14,807,251,467 | 13,596,655,235 | −8.18% |
| 100k | 94,499,642,882 | 88,791,867,203 | −6.04% |

These warm one-worker Cachegrind counts include copying and clearing
the tables. At 25k, longer sessions alone saved 6.68%. Starting with
wide tables alone saved 0.71%. The 100k saving differs by only 0.03
percentage points from the simpler trial above. Both use the same
reuse mechanism, so their savings overlap.

On full Mathlib the eight-worker sequence was control, trial, trial,
control. Mean fuel fell 7.27% from 412.92 to 382.90 million. Mean CPU
time rose from 450.38 to 496.91 seconds (+10.33%), elapsed time from
92.79 to 99.28 seconds and peak RSS from 6.12 to 8.31 GiB. The host
was busy. Across all five controls and four trials mean CPU time rose
8.41%. One pair with one worker used 6.16% more CPU time. All these
runs accepted with the expected counts. Full-file instructions were
unavailable.

The trial passed 1,940 tests on Lean 4.36.0. Five deliberately faulty
variants failed 19, 1, 1, 2 and 2 of the 35 new cases. I dropped
the trial before the other profiles and the 278-input replay. The
extra memory bought little on the measured prefixes. An explicit
memory limit also restored only the original session budget. The
tables could still widen under that limit.

### Preserving sharing when reverse evaluation slots collide

Use the same `take P h` test as above with a different family of types.
Set `T₀ x := x` and `Tₙ₊₁ x := B (B P (Tₙ x)) (Tₙ x)`. Insert unused
expressions so each layer and its inner application have the same
low eight expression id bits. In one argument slice they all address
the same entry in the 256-slot reverse evaluation memo. Evaluating the
inner application used to evict its shared child just before the
other argument needed it.

On a conflict in the current slice the new code sends the competing
expression to ordinary evaluation with its used bindings and the same
universe substitution. Only an exact key match can return a cached
value. I ran the good and wrong-leaf versions at depths 6, 10, 14,
18 and 20. Both builds accepted the good proofs and rejected the bad
ones. Warm one-worker Cachegrind counts include the padding and reader.

| Depth | Original traversals in the theorem | With fallback | Original guest instructions | With fallback |
| ---: | ---: | ---: | ---: | ---: |
| 14 | 147,542 | 312 | 33,806,502 | 11,715,470 |
| 18 | 2,359,406 | 400 | 368,764,909 | 14,384,937 |
| 20 | 9,437,306 | 444 | 1,433,350,051 | 15,719,822 |

The 91-fold reduction at depth 20 is specific to this generated input.
On the 714,690 matched Mathlib declarations the instrumented fallback
ran 648,820 times across 94,578 declarations. Traversals fell from
2,133,565,383 to 2,130,303,177, about 0.15%. Worker scheduling also
affects these counts.

The fallback alone used 3,880,965,745 and 14,794,885,415 guest
instructions on the 10k and 25k prefixes, up 0.013% and 0.004% from
`329ee7f`. Both new regression cases exceeded their traversal budget
on the original code. With the fallback, each checks a valid proof
within budget and rejects a wrong leaf on the chosen side.

I also tried matching each additional compound argument along a single
path. This avoided 35,759,794 of 441,836,026 calls to `EvalRev` on the
matched declarations, but saved only 0.040% on the 25k meter. With
the collision fallback included it saved 0.042%. A separate worklist
trial cost 0.073% more than the control.

The single-path extension still allows quadratic work. Define a long
side branch by applying `B P` to `x` repeatedly, then apply `B` with
that same side branch as its first argument at each layer of a second
chain starting at `x`. Give both chains length *n*. The extended
matcher with collision fallback visited 33,290, 132,106 and 526,346
nodes at *n* equal to 128, 256 and 512. The fallback alone visited
1,931, 4,365 and 8,717. I kept only the collision fallback.

The retained build matched all 278 archived inputs by exit status and
counts, including 98 required rejections. Mathlib checked 714,712,
assumed four and had zero failures or declines. All 1,913 tests
passed on Lean 4.36.0 and 4.37.0. On 4.37.1 the two-argument
substitution allocation test first reported 7,704 bytes instead of
zero. This test has failed intermittently before. It passed alone
and all 1,913 passed in two further full runs of the same binaries.
The cause of the initial allocation remains unconfirmed.

### Counting calls earlier and compiling fewer methods on .NET 11

The CLI now asks the runtime to start counting calls immediately
(`System.Runtime.TieredCompilation.CallCountingDelayMs` set to 0)
and raises `System.Runtime.TieredCompilation.CallCountThreshold` to
4,096. This lets hot methods start collecting counts earlier while
reducing recompilation of less frequently called methods. These are
undocumented runtime tuning options. The tested .NET 11.0.0 runtime
honored them. A different runtime may ignore them or behave differently.
The project and runtime configuration use decimal values. The equivalent
threshold in `DOTNET_TC_CallCountThreshold` on this runtime is the
hexadecimal string `1000`.

#### Whole-process guest instructions

I checked the raw Cachegrind totals and JIT summaries for the earlier
trial. Its control assemblies matched the `7b8fb94` control. The
settings-only measurements used those same assemblies with the delay
in the runtime configuration and the threshold in the environment.
Each run included startup, the reader, eight workers, the JIT and other
runtime threads. Tiering stayed on throughout. This differs from the
warm second-pass meter, which disables the very feature under test.

| Delay and threshold | 100k, billions | 250k, billions |
| --- | ---: | ---: |
| Runtime defaults | 124.96 | 336.42 |
| Zero delay, default threshold | 119.86 | 331.88 |
| Zero delay, 768 | 110.48 | 321.58 |
| Zero delay, 4,096 | 108.60 | 320.98 |
| Zero delay, 12,288 | 110.21 | 322.83 |

The first, second and fourth 100k rows average two runs each. The
other cells are single runs. The savings for 4,096 were 16.36 billion
at 100k and 15.44 billion at 250k. The percentage therefore fell
from 13.09% to 4.59%. Cachegrind serializes the workers and slows
the program while runtime timers continue to use real time. These
are guest instruction counts. Full-file retired instructions remain
unavailable.

A separate build replaced stack allocations with inline arrays in
`InferApp`, `EvalNeutral`, `MkApp1` and `MkApp2` to enable profile-guided
optimization. With the same settings the 250k count reached 319.79
billion, another 0.37% below the settings alone. I kept only the
runtime settings given the small incremental gain and the variation
between runs.

#### Native checks on the current branch

I built the CLI at `0ae8e24` with the two settings. The control used
a copy of that build with only the original runtime configuration
restored. I verified identical executable and assembly bytes and
checked the two differences in the generated JSON. Each run used
eight workers.

On the first 100k declarations, the control, trial, trial and control
used 47.88, 42.30, 41.75 and 51.40 CPU seconds including system time.
Mean elapsed time fell from 13.38 to 10.88 seconds. For full Mathlib
the two arms ran together and exchanged CPU groups for the second
pair. Other jobs shared the host.

| CPU group | Control CPU s | Trial CPU s | Control elapsed s | Trial elapsed s |
| --- | ---: | ---: | ---: | ---: |
| 0–7 | 311.63 | 311.93 | 65.95 | 64.41 |
| 8–15 | 315.75 | 307.24 | 101.06 | 98.33 |

Mean CPU time fell 1.31%. The change had opposite signs on the two
groups. In a separate diagnostic pair with four CPUs per process,
`DOTNET_JitDisasmSummary=1` recorded 7,638 compilation events for the
control and 6,140 for the trial. The mechanism persists on full Mathlib,
but the timings are too noisy to establish an exact speedup.

The CLI with the new configuration matched all 278 archived input
hashes, exit statuses and result counts, including the 98 required
rejections. Full Mathlib checked 714,712 declarations, assumed four
and reported zero failures or declines. All 1,913 tests passed on
each of Lean 4.36.0, 4.37.0 and 4.37.1.

### Local identity and a lazy closure graph, 19 December 2026

Leck's treatment of local variables suggested that a binder's absolute depth
can prevent useful sharing. Diesis now numbers shallow binders within each
exact domain, keeps the outer scope intact during nested closed checks and
uses depth for deeper binders. The evaluator also handles three arguments
directly, takes the short path for reverse variable and constant lookups,
and reuses a bound argument after checking its type.

The experimental build adds a shared node for evaluating and verifying an
open term. It also interns pushed bindings and carries the checked node
into argument evaluation. The type and the reduced value are independent.
See [the design](design.md#3-the-checker) for the invariants.
Build the two versions in separate output directories with the .NET 11 SDK.

```sh
dotnet build src/Diesis.Cli -c Release --artifacts-path artifacts/locals
dotnet build src/Diesis.Cli -c Release --artifacts-path artifacts/graph -p:DiesisGraph=true
```

#### Guest instructions

Control was the unmodified CLI at `db33bf6`. All three used SDK 11.0.100,
the 4.36.0 profile and the same one-worker warm second pass with tiering
off. Cachegrind 3.26 counted the entire second invocation of
`CheckExport.Run`, including reading the export. Each invocation checked
9,541 declarations on the short prefix and 24,049 on the longer one.

| Input | Control | Default | With graph |
| --- | ---: | ---: | ---: |
| 10k | 3,879,911,391 | 3,762,434,900 | 3,727,915,859 |
| 10k repeat | 3,880,955,763 | 3,762,496,683 | 3,727,814,104 |
| 25k | 14,794,980,128 | 14,459,575,474 | 14,383,922,910 |
| Four selected proofs and dependencies | 1,638,781,858 | 1,138,419,089 | 1,138,911,740 |
| Same export with their statements assumed | 1,001,922,179 | 996,815,341 | 998,521,703 |
| Difference between the two exports | 636,859,679 | 141,603,748 | 140,390,037 |

The default saved 3.03% and 2.27% on the prefixes. With the graph the
savings reached 3.92% and 2.78%. Adding the graph to the new default
saved a further 0.92% and 0.52%. The first graph prototype alone
increased both counts by 0.23% and 0.90%. Carrying a node between
checking and evaluation, specializing common paths and changing local
identity mattered more than combining two tables.

The last three rows concern four previously selected `lp` outliers
(declaration indices 444507, 444508, 444510 and 705487). The two small
exports assume other theorems. Subtraction estimates the incremental cost
of enabling those four proofs, including effects on the surrounding
caches. Its ratio was 4.50× for the default and 4.54× with the graph.
The entire proof export improved 1.44× in both cases. Selection makes
these poor predictors for Mathlib. They also cannot validate correctness.

#### Native Mathlib runs

Each comparison used two eight-worker processes at once, exchanging CPU
groups for the second run. Each process had a 16 GiB ceiling and no swap.
Rows pair observations from the same CPU group across the two runs.
CPU times include system time. Other jobs shared the host.

| Comparison | CPU group | First CPU s | Second CPU s | First elapsed s | Second elapsed s |
| --- | --- | ---: | ---: | ---: | ---: |
| Control to default | 24–31 | 483.13 | 455.50 | 105.50 | 97.91 |
| Control to default | 32–39 | 456.27 | 392.86 | 93.57 | 82.84 |
| Control to graph | 24–31 | 476.02 | 458.20 | 105.36 | 97.01 |
| Control to graph | 32–39 | 434.13 | 390.26 | 90.38 | 77.51 |
| Default to graph | 24–31 | 446.32 | 401.98 | 93.67 | 83.07 |
| Default to graph | 32–39 | 346.36 | 306.63 | 72.85 | 65.37 |

Mean elapsed time fell from 99.54 to 90.38 seconds for the default
and from 97.87 to 87.26 seconds for the graph against its own control.
In the separate direct comparison the means were 83.26 and 74.22 seconds.
The same build's time changed substantially between comparisons. Two runs
per arm on a busy host establish neither a stable timing ratio nor a
full-file instruction saving. Hardware counters were unavailable. The graph
remains opt-in because its incremental instruction saving on the measured
prefixes was below 1%, and its full-file instruction cost remains unknown.

All twelve runs checked 714,712 declarations with four assumed, zero
failures and zero declines. Both builds matched the exit statuses and
result counts for all 278 archived inputs after verifying input hashes,
including the 98 required rejections. The default passed 1,923 tests and
the graph passed 1,925 on each of 4.36.0, 4.37.0 and 4.37.1. A separate
fault build let a nested closed check overwrite the live domain stack.
Another dropped the enclosing visibility update on a verified node hit.
Each wrongly accepted the malformed term in its corresponding new test.
The binder test starts with the invalid term because a cached closed type
can otherwise hide the first fault.

### Second-generation kernel with compiled dependent calls, 19 December 2026

V2 builds on the closure graph. It links a checked constant to its
universe substitution, reads each dependent binder as an instruction,
and can use the same operand list for evaluation and matching. If a
parent needs an application that the checker has already materialized
argument by argument, it can reuse that work. The [design](design.md#3-the-checker)
gives the preconditions and fallback rules. Conversion, reduction and
the generic paths still use the existing kernel.

#### Reproducing the instruction comparison

The control and graph-only builds were at `4dc3aab`. V2 is opt-in.
Use the Lean 4.36.0 Arena Mathlib export, the .NET 11.0.100 SDK, Linux
x64, a C compiler and Valgrind 3.26 with its headers. The two files
below were compared byte for byte with the start of that export.

```sh
dotnet build src/Diesis.Cli -c Release --artifacts-path artifacts/control
dotnet build src/Diesis.Cli -c Release --artifacts-path artifacts/v2 -p:DiesisV2=true
control=artifacts/control/bin/Diesis.Cli/release
v2=artifacts/v2/bin/Diesis.Cli/release
head -n 855711 "$mathlib" > artifacts/10k.ndjson
head -n 2622453 "$mathlib" > artifacts/25k.ndjson
bash scripts/measure-kernels.sh artifacts/10k.ndjson "$control" "$v2"
bash scripts/measure-kernels.sh artifacts/25k.ndjson "$control" "$v2"
```

Each process checks the export twice with one worker and tiering off.
Cachegrind counts guest instructions during the second pass, including
reading the export. The script builds the probe outside the checker and
compares the two reports. The recorded runs also pinned each process to
one logical CPU and checked the JIT listing for full optimization.

| Checked | Run | Default | Graph only | V2 |
| ---: | ---: | ---: | ---: | ---: |
| 9,541 | 1 | 3,761,603,666 | 3,727,846,709 | 3,680,743,305 |
| 9,541 | 2 | 3,762,703,448 | 3,749,979,027 | 3,680,587,591 |
| 24,049 | 1 | 14,459,510,231 | 14,383,158,333 | 14,256,361,690 |
| 24,049 | 2 | 14,459,656,140 | 14,383,772,579 | 14,256,028,922 |

Comparing means, V2 saved 2.17% and 1.41% against the default, and
1.56% and 0.88% against the graph alone. Compiling application shapes
eagerly in the first prototype increased the two counts to 3,790,882,196
and 14,536,935,493. Fusing checking with construction and using only
existing instructions in ordinary evaluation brought them to 3,744,268,786
and 14,464,422,888. Linking checked heads accounted for most of the
remaining improvement. Trying the most recent closure before the exact
lookup and changing environment access together lost ground on both.

#### Full Mathlib with eight workers

Native runs used the CLI's normal tiering, eight workers, 16 GiB per
process and no swap. Each row in the first experiment ran both builds
at once. CPU time includes system time. The host was shared.

| Run | Default CPUs | V2 CPUs | Default CPU s | V2 CPU s | Default elapsed s | V2 elapsed s |
| ---: | --- | --- | ---: | ---: | ---: | ---: |
| 1 | 24–31 | 32–39 | 448.71 | 428.62 | 95.22 | 84.85 |
| 2 | 32–39 | 24–31 | 435.20 | 428.63 | 94.79 | 89.57 |
| 3 | 24–31 | 32–39 | 445.26 | 369.56 | 94.74 | 77.97 |
| 4 | 32–39 | 24–31 | 349.15 | 433.24 | 73.19 | 94.93 |

Mean elapsed time fell 2.97% from 89.49 to 86.83 seconds. CPU time fell
1.09% from 419.58 to 415.01 seconds. The fourth pair reversed direction.

The second experiment ran one process at a time on CPUs 32–39, using
`taskset -c 32-39 /usr/bin/time -f 'cpu %U sys %S wall %e KB %M status %x' "$v2/diesis" --check-export "$mathlib" --jobs 8`
and the equivalent command for the control. The rows are in execution order.

| Build | CPU s | Elapsed s | Peak RSS KiB |
| --- | ---: | ---: | ---: |
| Default | 344.48 | 72.50 | 6,307,456 |
| V2 | 321.30 | 66.59 | 6,271,860 |
| V2 | 302.18 | 64.27 | 6,284,408 |
| Default | 311.76 | 68.10 | 6,368,892 |

Mean elapsed time fell 6.93% from 70.30 to 65.43 seconds. Mean CPU
time fell 4.99% from 328.12 to 311.74 seconds. Both V2 runs finished
sooner than either control in this sequence. The two controls differed
by 4.40 seconds, close to the 4.87-second difference between means.
These observations support a small local speedup. The shared host and
small sample leave the magnitude uncertain. Hardware counters were
unavailable. Full-file retired instructions and the Arena score remain
unknown. The earlier 4.50× applied to the incremental cost of four
selected proofs and does not generalize to this experiment.

#### Verification

Every one of the twelve timed checks accepted Mathlib with 714,712
checked, four assumed and zero failures or declines. V2 matched all
278 archived input hashes, exit codes and result counts, including all
98 required rejections. V2 passed 1,937 tests on each of 4.36.0, 4.37.0
and 4.37.1. The default and graph builds passed 1,935 and 1,937 tests
respectively on 4.36.0. For each of the three builds the method bodies
in the four measured assemblies matched those used in the 4.36.0 tests.

A fault that ignored the link's universe context accepted a call with
an undeclared parameter. A second fault read the last register for every
operand. Distinct arguments alone missed that fault because a mismatch
could fall through to ordinary conversion. A new case supplying a proof
of `P y y` where `P x y` was required exposed the false match. Both tests
failed on the corresponding fault builds and passed on the final builds.

### Compact values and a single conversion table, 19 December 2026

V3 builds on V2. It stores a binder's domain in the memo word that
holds a delta result for constants and applications. The node shrinks
from 20 to 16 bytes and the memo stays at 16. This saves four bytes
per allocated slot in the value arrays. The reader, expression arena,
argument pool and closure graph have separate costs.

One lookup by the complete pair of value ids replaces separate positive
and negative probes. The result determines the required epoch and whether
a speculative caller can use it. Congruence can reuse previously proved
operand equalities. The checker compares applications of a visible
inductive family directly when the type rules establish that they are
already stuck and cannot be proofs. See [the design](design.md#3-the-checker)
for the guard conditions.

#### Instruction measurements

The control was V2 at `f4ea849`. To reproduce, use the same 4.36.0
prefixes, SDK 11.0.100 and Cachegrind 3.26 as in the preceding experiment.
Build the two versions separately. Set `mathlib` to the Arena export.

```sh
dotnet build src/Diesis.Cli -c Release --artifacts-path artifacts/v2 -p:DiesisV2=true
dotnet build src/Diesis.Cli -c Release --artifacts-path artifacts/v3 -p:DiesisV3=true
v2=artifacts/v2/bin/Diesis.Cli/release
v3=artifacts/v3/bin/Diesis.Cli/release
head -n 855711 "$mathlib" > artifacts/10k.ndjson
head -n 2622453 "$mathlib" > artifacts/25k.ndjson
bash scripts/measure-kernels.sh artifacts/10k.ndjson "$v2" "$v3"
bash scripts/measure-kernels.sh artifacts/25k.ndjson "$v2" "$v3"
```

These are guest instructions for the warm second check, including loading,
on one worker with tiering disabled. Each measurement used one pinned
logical CPU. The JIT listings confirmed full optimization.

| Build | 10k prefix | 25k prefix |
| --- | ---: | ---: |
| V2 | 3,680,673,323 | 14,256,448,469 |
| Compact values alone | 3,680,388,311 | 14,262,210,363 |
| Also combine conversion tables and dispatch inductive families directly | 3,654,294,471 | 14,132,777,746 |
| Also reuse operand comparisons and change value fingerprints | 3,641,724,206 | 14,075,994,144 |
| Extend multiply-high indexing to the remaining store hash helpers | 3,620,731,942 | 13,983,701,739 |
| Final V3 | 3,620,699,581 | 13,983,580,355 |
| V2 repeat | 3,680,565,962 | 14,256,530,854 |
| Final V3 repeat | 3,620,628,456 | 13,983,207,809 |

Comparing means, V3 saved 1.63% and 1.92%. The compact layout alone
had little effect on this metric. Both checks accepted 9,541 and 24,049
declarations respectively. On the longer prefix the step count fell
from 6,494,892 to 6,260,486. A step and a guest instruction measure
different things.

On the earlier four selected proofs and their dependencies, V2 used
1,138,179,658 instructions and V3 used 1,132,743,036. With those proofs
assumed they used 997,576,123 and 993,399,596. The incremental difference
fell from 140,603,535 to 139,343,440, a further 0.90%. These deliberately
selected cases are a regression check on the previous gain.

#### Full Mathlib

Each CLI ran with normal tiering, eight workers, 16 GiB per process
and no swap. CPU time includes system time. Other jobs shared the host,
including test builds, the replay and the instruction experiments.
Hardware counters were blocked. These timings cannot establish a
full-file retired instruction count or an Arena score.

In four simultaneous pairs, the builds exchanged even and odd CPUs
between 0 and 15 each round. V2 used the even group first.

| Round | V2 CPU s | V3 CPU s | V2 elapsed s | V3 elapsed s |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 450.59 | 437.79 | 119.04 | 124.62 |
| 2 | 402.77 | 401.34 | 102.62 | 96.06 |
| 3 | 449.96 | 436.19 | 96.74 | 88.16 |
| 4 | 339.24 | 332.49 | 72.00 | 70.76 |
| Mean | 410.64 | 401.95 | 97.60 | 94.90 |

V3 used less CPU time in all four pairs, averaging 2.12% less.
It finished sooner in three pairs, averaging 2.77% less elapsed time.

The other experiment used CPUs 24–31 with one timed process at a
time. The first sequence overlapped the other experiments. It went
the other way, with 4.82% more elapsed time for V3. The second sequence
reversed the order after all other jobs from this experiment finished.
The host was still shared. Each row lists the runs in execution order.

| Sequence | Build | CPU s | Elapsed s | Peak RSS KiB |
| ---: | --- | ---: | ---: | ---: |
| 1 | V2 | 447.60 | 89.37 | 6,226,776 |
| 1 | V3 | 449.97 | 97.08 | 6,275,428 |
| 1 | V3 | 435.74 | 87.68 | 6,298,680 |
| 1 | V2 | 419.47 | 86.89 | 6,280,396 |
| 2 | V3 | 316.85 | 66.98 | 6,221,136 |
| 2 | V2 | 321.60 | 66.79 | 6,284,696 |
| 2 | V2 | 380.08 | 77.98 | 6,272,944 |
| 2 | V3 | 370.98 | 75.08 | 6,248,576 |

In sequence 2 mean elapsed time fell 1.87%, from 72.385 to 71.03
seconds. Its two controls differed by 11.19 seconds. Across all eight
runs per build, mean elapsed time was 88.93 seconds for V2 and 88.30
for V3, a 0.70% reduction. Mean CPU time fell 0.93% from 401.41 to
397.67 seconds. Mean peak RSS fell 0.35%. Variation and the reversal
between sequences leave a full-file speedup unresolved.

The work counter changed more consistently. V2 used 368.16–368.69
million checker steps and V3 used 353.73–354.15 million. The means
differed by 3.94%. All sixteen timed runs checked 714,712 declarations,
assumed four and reported no failures or declines. V3 remains opt-in.

#### Correctness checks

V3 reproduced the reference exit codes and result counts for all 278
archived inputs after verifying the input hashes. These included 150
required accepts, 98 required rejections and 30 corner cases. The three
V3 builds passed 1,943 tests each on Lean 4.36.0, 4.37.0 and 4.37.1.
The default and V2 builds passed 1,939 and 1,941 tests on 4.36.0.
The method bodies in the four measured V3 assemblies matched those
used in the final 4.36.0 tests.

Removing the binder guard in a fault build made a definition unfold
back to itself. I stopped the looping fault run, bounded the test with
fuel and confirmed that only the fault exhausted it. Two other fault
builds accepted an unequal inductive argument or treated a conversion
table collision as evidence. The new tests caught both.

The original constant cache test used keys chosen for the old index.
They occupied separate buckets under V3, so the test's eviction check
failed. The V3 fixture now uses three keys in bucket 1486. It checks
the same failed lookups, evictions and resets. Separate builds ignoring
the expression id or the substitution id each failed the corrected test.

### Computing one field on demand in V3, 19 December 2026

The control is `0540400` with `-p:DiesisV3=true`. The candidate uses
the same build option. The default kernel is unchanged. Both builds
leave a definition folded until conversion or reduction requests it.
This preserves same-head comparisons, which mattered on con-leche
in the earlier experiment with eager projections.

I instrumented separate eight-worker builds to count events on the
complete Mathlib export. The middle build implements just the two
projection rules. The final build also searches the recent closure
before the exact index and uses ordinary reduction on a second demand
for a record. The runs all accepted with 714,712 checked, four assumed
and zero failed or declined. Worker scheduling can affect the counts.

| Event | Control | Projections | Final |
| --- | ---: | ---: | ---: |
| Unfoldings through the general body evaluator | 24,495,981 | 9,697,458 | 9,923,222 |
| Unfoldings projecting a supplied argument directly | 0 | 12,095,263 | 12,091,453 |
| Fields selected from a definition without building its record | 0 | 3,009,378 | 2,650,114 |
| Open application misses in ordinary evaluation | 146,865,951 | 137,946,988 | 138,797,076 |
| Closure requests answered by the recent entry | 76,451,480 | 75,834,683 | 192,408,710 |
| Closure requests answered by the exact index | 128,031,070 | 122,903,350 | 6,697,977 |
| Calls entering the body of definitional equality | 36,405,108 | 36,323,444 | 36,283,570 |

The open application counter covers ordinary evaluation requests that
look up a closure and find no forced value. It excludes closed terms
and calls that already have a closure from checking. The recent entry
can match the exact environment or different environments that agree
on all free variables. Changing the order moves many hits between
the two rows. A hit in the recent entry now avoids the full probe.

General unfolding fell 59.5%. Most of the difference comes from
executing selectors directly. Open application misses fell 5.5% and
calls into definitional equality fell 0.33%. These counts overlap.
A reduction in one of them cannot be applied to the instruction total.

#### Isolating the discarded field

I defined a two-field record of propositions and a checked function
`build x := mk x (opⁿ x)` for an uninterpreted `op : Prop → Prop`.
After warming up with a distinct argument, I measured 1,000 calls
to `Whnf` projecting field zero from `build Pᵢ` for different axioms
`Pᵢ : Prop`. Each answer had to be the original expression id.
Cachegrind measured just that loop with tiering disabled. Construction
and validation of the definition were outside the loop.

| Applications in the unused field | Control instructions | Final instructions | Control traversals | Final traversals |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 9,955,704 | 6,943,926 | 12,000 | 8,000 |
| 8 | 19,494,782 | 6,944,100 | 28,000 | 8,000 |
| 128 | 108,362,353 | 6,944,685 | 268,001 | 8,000 |

The 15.6× ratio at depth 128 is specific to selecting a cheap field
beside an expensive one. The regression test exercises both field
orders, then demands the other field and verifies its entire result.

#### Warm instruction counts

I used the same .NET 11, one-worker, tiering-off Cachegrind procedure
as above, including reading the export on the second pass. The 10k
and 25k inputs checked 9,541 and 24,049 declarations respectively.

| Build | 10k instructions | 25k instructions |
| --- | ---: | ---: |
| Control | 3,620,540,263 | 13,983,143,136 |
| Control bypassing the reverse memo for compiled variable operands | 3,619,594,477 | 13,978,942,041 |
| Projections | 3,584,769,260 | 13,894,070,645 |
| Projections and recent closure first | 3,571,932,265 | 13,853,033,361 |
| Final, with the second-demand guard | 3,574,416,611 | 13,863,965,997 |
| Control repeat | 3,620,542,059 | 13,983,218,825 |
| Final repeat | 3,574,328,275 | 13,863,568,588 |

Comparing means, the final build saved 1.28% at 10k and 0.85% at
25k. The guard costs less than 0.1% on each input and prevents
repeated scans when a caller needs many fields of one record.

The reverse evaluator handled 48,081,394 open constant applications
whose arguments were all variables in the full-file control. Of these,
7,184,120 were memo hits. Bypassing the memo for the subset that fits
the existing operand encoding saved just 0.03% on each prefix. I
dropped the bypass.

I also tested longer sessions separately. On the 25k input the
projection prototype used 13,364,456,680 guest instructions at
`DIESIS_RUN_TERMS=2097152` and 12,958,270,886 at twice that setting.
At `4194304`, the control used 13,031,310,928 and the final build
12,925,323,876. The combined change saved 7.56% relative to the
original control, with just 0.81% attributable to this patch at
equal retention. I kept the ordinary retention settings. Earlier
full-file experiments with longer sessions cost CPU time and memory.

#### Full Mathlib timings

Both builds used normal tiering, eight workers and separate 16 GiB
limits without swap. CPU includes system time. The host was shared,
including some overlap with test builds and the replay. Four pairs
ran simultaneously on even and odd CPUs 0–15, starting with the control
on the even group and swapping each round.

| Pair | Control CPU s | Final CPU s | Control elapsed s | Final elapsed s |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 425.11 | 420.44 | 98.83 | 99.01 |
| 2 | 457.87 | 436.03 | 105.60 | 101.73 |
| 3 | 408.22 | 389.01 | 90.54 | 88.58 |
| 4 | 354.16 | 348.40 | 73.66 | 72.97 |
| Mean | 411.34 | 398.47 | 92.16 | 90.57 |

The candidate used less CPU in four pairs and finished earlier in
three. Mean CPU fell 3.13% and mean elapsed time fell 1.72%. Mean
peak RSS changed by less than 0.02%. A second sequence used CPUs
16–23 with one timed process at a time.

| Run | Build | CPU s | Elapsed s | Peak RSS KiB |
| ---: | --- | ---: | ---: | ---: |
| 1 | Control | 391.00 | 85.25 | 6,230,888 |
| 2 | Final | 283.62 | 61.62 | 6,225,080 |
| 3 | Final | 273.54 | 59.29 | 6,218,044 |
| 4 | Control | 290.45 | 62.48 | 6,331,496 |

The host load average fell from 72.63 to 27.95 between the first and
last starts. The two control times differ by 22.77 seconds. Both
candidate runs beat the faster control, but that changing load makes
the size of the advantage uncertain. The simultaneous pairs give the
more useful comparison here.

All twelve full checks verified 714,712 declarations, assumed four
and reported no failures or declines. Mean checker steps fell from
353.95 million to 352.28 million. Hardware counters were inaccessible,
so these runs cannot establish a full-file retired instruction count
or a new Arena score. The evidence supports a small improvement and
falls far short of a 4.5× library-wide speedup.

#### Correctness checks

After SHA-256 verification the final build matched the published
exit codes and result counts for all 278 archived inputs, including
150 required accepts, 98 required rejections and 30 corner cases.
V3 passed 1,947 tests on each of Lean 4.36.0, 4.37.0 and 4.37.1.
The default build passed 1,939 and V2 passed 1,941 on 4.36.0.
All method bodies in the four measured assemblies matched those in
the V3 test run on 4.36.0.

Four separate fault builds exercised the tests. Disabling field
selection broke the traversal check in both field orders. Always
selecting field zero broke the result check for field one. Reading
the last argument instead of the source binder broke both selector
tests. Carrying the demand bit to a recycled id failed the tests
for both session reset and scratch compaction.

### Screening V3 kernel edits before counting instructions

See the [V3 experiment log](history/experiment-log.md) for individual trials and
[progress since submission](history/submission-progress.md) for cumulative effects.
Use `python3 -B scripts/submission-progress.py --historical` to compare each retained
build with the submitted checker on matched runs.

On Linux with Python 3.11+, taskset and the repository .NET SDK, freeze
a control **before editing**. Use a fresh private directory outside the
checkout. With a compact lean4export 3.1 file, `--prefix` copies through
the specified declaration. Omit it for an already prepared input.

```sh
lab=$(mktemp -d)
python3 scripts/screen-kernels.py "$lab/screen" --init "$export" --prefix 25000
# Edit src/Diesis.Core, then repeat this command for each experiment.
python3 scripts/screen-kernels.py "$lab/screen"
# For a promising trial, warm up once and report medians of three new checks.
python3 scripts/screen-kernels.py "$lab/screen" --repeats 3
# If the two CPUs see uneven contention, time-share one allowed logical CPU.
cpu=$(python3 -c 'import os; print(min(os.sched_getaffinity(0)))')
python3 scripts/screen-kernels.py "$lab/screen" --repeats 3 --cpu "$cpu"
```

Both builds use analyzers and warnings as errors. The screen
rebuilds only Core after setup, running the same benchmark driver against
each assembly. Use it for compatible internal changes. Initialize again
for changes to assembly interfaces, other projects or build settings.
Use a trusted local workspace, unset DIESIS_* overrides and keep inputs
and sources stable during a run. Each invocation saves build and checker
logs. The session can be discarded after the experiment.

Each arm checks the same SHA-256 verified file in a separate process,
with one worker and tiering off. The first allowed CPU and one of its
hardware siblings run the two arms simultaneously. If the latter is
unavailable both share the first CPU. With `--cpu`, both processes
share the requested logical CPU while the build retains its normal
affinity. This can reduce timing bias at the cost of longer checks.
The screen reports each arm's
ratio of process CPU time to elapsed time. A large imbalance can make
even identical binaries look different. Treat opposing CPU and elapsed
time changes as inconclusive. The default pass
includes JIT work. The warm option excludes the initial check from
timing. Both include reading and checking the export. Every pass must
accept and agree on checked, assumed, failed and declined counts. Fuel
must repeat within each arm. Run the parser tests with
`python3 -B scripts/test_screen_kernels.py`.

#### Time to get feedback on 19 December 2026

I replayed three edits against V3 at `124043d` on the same 25,000
declarations. The control and candidate Core DLLs were byte-identical
to their counterparts in the earlier Cachegrind runs. Every pass checked
24,049 declarations and assumed three. The previous time adds the CLI
build and the slower of two concurrent warm instruction runs (10k and
25k), with the control count already available. The native time includes
input verification, the Core build and a cold check of **both** builds
on 25k. Times are seconds on a shared Xeon Gold 6130.

| Experimental change | Build + Cachegrind | Native screen | Native CPU change | Fuel change | 25k guest instructions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Control | | | | | 13,863,737,530 |
| Bypass core reduction for ordinary constant applications | 260.68 | 17.25 | −0.02% | −4.4% | 13,794,612,001 |
| Apply remaining arguments to a previously reduced field | 255.83 | 17.47 | −0.53% | −1.6% | 13,816,077,254 |
| Follow nested projections and compare selected fields | 243.97 | 19.08 | +0.03% | +0.3% | 13,865,750,639 |

Total feedback time fell from 760.48 to 53.80 seconds, a factor of
14.1 per batch after initialization. Including 45.01 seconds of setup
once gives 7.7× for these three trials. These numbers measure the
experiment loop. None of these kernel changes shipped with the tool.

Calibration matters. Scheduling identical binaries freely gave a
spurious 61% CPU difference on 10k. On sibling CPUs 0 and 32 the same
warm comparison gave 1,960.7 and 1,960.9 ms. A cold same-build check on
25k differed by 0.06%. Forcing a new session for every declaration
raised CPU by 21% and fuel by 61%. This demonstrates sensitivity to a
large regression. A single pair cannot reliably rank small edits.
Sibling threads share resources, and the slower arm may speed up
when the faster one exits.

Use this screen to decide which hypotheses deserve longer experiments.
A large change in work with little CPU movement merits investigation,
especially if it targets later declarations missing from the prefix.
Confirm promising edits with [the instruction meter](../scripts/measure-kernels.sh),
representative later workloads, paired full Mathlib checks and the
correctness suite and replay. Neither fuel nor native time measures
retired instructions.
