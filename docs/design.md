# Diesis: design as built

This describes the code in this repository as it stands, for a reader who writes proof kernels. It
states what each part does and where it differs from Lean's own kernel as far as we know. Things
that were planned and not built are listed once, at the end. Measured results are in the README.

## 1. Projects and what each is trusted for

| Project | Lines | Role | Trust |
|---|---|---|---|
| `src/Diesis.Core` | 64,307 | Term and level storage, substitution, the type checker, inductive types, recursors, the environment | A bug here can accept a false theorem |
| `src/Diesis.Load` | 10,318 | Reader for `lean4export` NDJSON, and the reader of compiled modules that writes this text itself (section 16.3) | Builds the terms the kernel checks. A reader bug can change what is checked, and the kernel re-checks everything it is handed except what a manifest admits (section 9.5) or a record vouches for (section 14) |
| `src/Diesis.Cli` | 18,254 | The `diesis` executable: runs a file through the kernel, compares recursors, reports the verdict; the gate of section 9; the comparison of section 12; the check of a project folder (section 16) | Decides the exit code, so it is trusted for the verdict on a file; the gate's fingerprints and manifest admission are trusted as section 9.6 says, the comparison as section 12.3 says, `--changed` as section 14.4 says, and the check of a project as section 16.1 says |
| `src/Diesis.Second` | 5,570 | A second kernel, written from Lean's source without the first one's code ([the second kernel](second.md)) | A verdict on a small file counts only if both agree. It can turn an acceptance into a decline and never a rejection into an acceptance |
| `src/Diesis.Tool` | 163 | The tool for all Lean versions: finds out which kernel a command needs and starts it (section 17) | Not for a verdict: the kernel it starts declines what is not of its version. It answers for starting an unchanged one |
| `src/Diesis.Kernel` | 426 | The library package: one call that runs the driver of `src/Diesis.Cli` (section 5.1), and a session for many questions about one library (section 5.2) | Trusted for the result it hands to the caller. It decides nothing about a declaration |
| `src/Diesis.Ref` | 855 | A second, naive checker used to cross-check Core | Not trusted, and shares Core's inductive metadata |
| `tests/Diesis.Tests` | 114,570 | xUnit tests, 2,867 test methods | Not trusted |
| `bench/Diesis.Bench` | 431 | BenchmarkDotNet microbenchmarks of the arena | Not trusted |

Line counts are physical lines of every `.cs` file outside `bin` and `obj`, comments and blank lines
included (`cat | wc -l`), counted on 25 December 2026.

All projects target `net11.0`, with the SDK pinned in `global.json`. The packages for programs and test projects also have a build for `net10.0`, which `-p:NetVersion=10.0` makes. Core, Load, Ref, Cli and Kernel
have no package references. Tests reference xUnit and the .NET test SDK, and Bench references BenchmarkDotNet.
`AllowUnsafeBlocks` is false everywhere. Warnings are errors, with the `latest-recommended` analyzer
set. Core uses no LINQ, reflection or serialization, and nothing enforces that mechanically. The CLI
is marked AOT-compatible.

## 2. Terms and levels

**Names.** The kernel stores name ids in an open-addressed index. A hit requires
the same prefix and the same component, including its kind. String
comparison is ordinal and numeric comparison uses all 64 bits. Resizing
rebuilds the index from cached hashes while preserving the order of
entries. The anonymous root occupies entry zero and has no index slot.
This leaves room for an empty slot even at the maximum array length.

**Terms.** An `ExprId` is the 32-bit number of a term in an `ExprArena`. It counts the words of
eight bytes before the term, 0, 3, 6 and so on, because an address can scale an index by eight at
most and a term takes 24 bytes; `ExprArena.IndexOf` says how many terms come before one. A term that
begins in the last words of a block goes on into two words behind it. A node is a 24-byte struct with no
managed references: a kind tag, binder info, four trait flags (has free variable, has metavariable,
has level parameter, has level metavariable), the loose bound variable range (one past the largest
loose de Bruijn index, zero when closed), a 64-bit word that says which of them it reads, and three
32-bit operands. The arena appends nodes in fixed-size blocks,
so the store grows without copying and the garbage collector never traces into it.

A rollback takes out the blocks that lie wholly past its mark and keeps them in reserve for the
nodes made next, with the arrays of free-variable bounds that went with them. It keeps as many as
it took out, or three quarters of what it was allowed before if that is more: a run of
declarations (below) fills a few blocks and the next run fills about as many, so the reserve
settles at what the runs need and nothing is allocated after the first few; and after one
declaration that filled hundreds of blocks the allowance falls by a quarter with each later
rollback that takes blocks out, down to what those need. A block in reserve belongs to no term:
a node is written before it can be read, and an array of bounds is cleared below the first node
that needs it. Keeping one block, as was done until December 2026, had a Mathlib check allocate
535 blocks of 5 MB and drop them again, garbage that waited for a full collection.

Terms are hash-consed through open-addressed tables of node ids with linear probing and a 70% load
factor. A table that reaches it doubles. Just before that point, a reader that knows the length
of the input can reserve more space with `ExprArena.ExpectTerms`. Its first reservation uses the
geometric mean of the observed and projected term counts, halfway in doublings. At the next
growth point it projects again from the larger sample and uses the whole estimate. Ordinary
growth still handles underestimates and streams without a length.

These estimates are local to one read. Only the main table's capacity changes, before checking,
marks or forks. Every resize reinserts the same ids with the same keys. There is no estimate in
the returned file, no new cache to invalidate on rollback or withdrawal and no change to the
capacity limit, built-in validation, fingerprinting or admission order.

The key uses the tag, binder info and the operands that determine the term. An application stores
its non-application head in the third word, derived from its function child. A lambda or forall
stores its binder name in that word, and a let stores its name in a side table. Binder names and
derived application heads are excluded from the key. Binder info is part of identity, and
definitional equality does not look at it. Constant level lists and literals live in side tables
addressed by index. A parallel array, allocated where a node block needs it, holds one past each
node's largest free variable id.

A slot in a table of 2^k slots holds the offset of a term plus one in the low k bits and
the high 32 − k bits of its hash above them. The main table starts at zero and scratch starts
at its open mark (the fork's own block boundary on a fork). Each range is consecutive and
has at most 2^k − 1 entries because a probe must have an empty slot to stop at. Thus every
offset plus one fits and zero still means empty. Comparing the high bits rules out a
collision without fetching a node. Even a match of the entire hash requires comparing every
key field as before, so the set of hits and the sequence of ids are unchanged.

Rehashing decodes each offset with the old mask and packs it with the new one. Sealing
scratch and rebuilding the main table encode absolute ids. A deletion shifts whole slots
within one table without changing their origin or mask. A rollback removes all entries in
the discarded suffix before reusing its ids. Where the scratch origin moves, scratch has
been emptied. No reference or separate table of hashes can outlive the term it describes.

Flags, the loose range and the largest free variable are computed from the children when a node is
built, so none of them needs a traversal later.

**Levels.** `LevelArena` hash-conses `zero`, `succ`, `max`, `imax`, parameters and metavariables.
`Normalize` rewrites until the second argument of every remaining `imax` is a parameter. `Leq` then
decides `a ≤ b` by case-splitting each such parameter into zero and successor on both sides at once.
This is a complete decision procedure for level inequality. Lean's kernel uses an incomplete
normal-form comparison, so Diesis can accept a universe equation that Lean rejects. We have not
measured how often that happens in practice.

A level that a file writes is kept as it is written, `max u u` and `imax u 0` included
(`MaxAsWritten`, `IMaxAsWritten`), because Lean compares what a file states about an inductive type or a
quotient with `==`, and that tells `max u u` from `u`. Where parameters are filled in, `MaxInstantiated`
and `IMaxInstantiated` simplify exactly as `mk_max` and `mk_imax` of Lean's `level.cpp` do, since a
derived recursor of a nested type holds such levels. Levels that inference makes are simplified more
freely (`Max`, `IMax`). Whether a level is zero, or at most another, is always asked of its normal form.

Each immutable level node records the second argument of the first `imax` in preorder.
An `imax` supplies its own argument, a successor inherits its child's choice and a maximum
prefers its left child. Zero denotes absence: a normalized level has no `imax a 0`.
The recorded id is used only on normalized levels, where the checker verifies that the argument
is atomic before splitting. This saves a search of both subtrees at each comparison step.
The id refers to a descendant in the same arena. Frozen parent nodes refer only to parent
levels. A fork keeps its own nodes and their ids together, including across round reuse.
Two forks can assign the same number to different nodes without sharing a split decision.

**Locals.** The checker is locally nameless. Entering a binder opens its body with a free variable
whose type is stored in a per-declaration list. Free variable ids only grow within one declaration.

Inference of a function or a function type and the comparison of two binders leave a binder before
they return, and they give a binder the variable it had the last time it was entered *in the same
place with the same type*. The place is the variable of the binder entered just outside it (none,
for an outermost binder); the type is the binder's domain opened with the variables outside it, as
a term id. A table from that pair to a variable id is kept for the declaration, next to the list of
types. A proof term enters the same binders again and again: the two sides of an equation, the
arguments of two applications of one lemma, a `fun` whose type is being inferred and then compared.
With a new variable for every entry, each entry made the body a new term, and every memo of section
3 missed on it and on everything in it. Now the body is the same term and the memos answer.

This cannot make the checker accept more, for two reasons that are tested one fault each
(`ScopedLocalTests`).

- *Two binders that are open at once never have the same variable.* The open ones are nested, and a
  variable's key holds the variable of the binder outside it. A variable is created only after the
  one in its key exists, so its id is larger; along the chain of open binders the ids strictly
  increase, and no id occurs twice. This holds whatever is entered or left in between. The
  variables that the inductive checks and the built-in validations create are not in the table and
  are given to nothing else.
- *A memo's answer about a term with such a variable holds every time the variable is given out
  again.* Every answer (a type, a weak head normal form, an equality) is a statement about terms
  under the types of their free variables, of the variables in those types, and so on. A variable's
  id fixes all of these: its key holds its type, and the types of the variables in that type were
  fixed the same way when they were made. Nothing else about a binder reaches the checker: names
  and binder annotations are not read by any rule. So the statement found during one entry is
  exactly the statement the other entry would compute.

The table is emptied together with the list of types and the memos, before the arena is rolled
back, so no key outlives the term id it holds. Abstraction still skips a subterm whose largest
variable is below the ones it abstracts; a binder's variable is still larger than those of the
binders around it, which is why the key is the outer variable and not the depth.
`DIESIS_SCOPEDLOCALS=0` gives every entry a new variable, as before.

**Substitution.** Instantiation of one, two or many bound variables, lifting, and abstraction
of free variables share one iterative traversal in `Subst`. It keeps a stack of unfinished
parents. A frame holds the node id and depth at entry and the first two child results if
already computed. A result is stored as its id plus one (always representable because ids are
below an int-sized count). Zero is an empty slot. The last child needs no slot. It is in
hand when the parent is rebuilt.

The invariant on descent is that the frame has the results of exactly the preceding children
in source order. The first child is the function, domain, let type or projected term. The
second is the argument, binder body or let value. Only a let has a third child, its body.
Only a binder body or let body adds one to the saved depth. Thus at each return the same
map has been applied to each child at the same depth as in recursive substitution, and the
same constructor is called with those children and the original annotations. A traversal
starts with an empty stack. Each push overwrites the entire frame, including both empty
result slots. An inner traversal to lift an argument has its own stack and memo, so it
cannot disturb a suspended parent. This holds after an exception as well.

A node whose loose range or largest free variable excludes every target needs no memo
entry because the same test will always return that node. Other results, including lifted
arguments, are memoised only once complete, by node and depth for this traversal alone.
The memo starts empty by stamp. Instantiating several arguments uses it
immediately. Abstracting two or more free variables starts using
it after 32 visits. Other adaptive traversals wait for 4,096 visits.
No frame or memo entry can be read by a subsequent substitution, even
after rollback reuses a term id.

**Scratch.** `AddDeclaration` marks the arena before checking and rolls back to the mark when the
terms made above it are no longer wanted; the caches keyed by term id are emptied at the same
point. Inductive declarations are not rolled back, because their recursor types must persist.

**Runs of declarations.** The terms a declaration's check makes are wanted a little longer than
the declaration: the proofs that follow it in the file are about the same objects. A *run* is a
sequence of declarations admitted by `AddDeclaration` one after another, each accepted, with
nothing else done to the checker or the arena in between. The first opens the mark. The others are
checked above the same mark, so the terms made for the earlier ones are still in the arena, and
the types, weak head normal forms, equalities, unfolded values and binder variables found for
them are still in the memos. When the run ends the memos are emptied and the arena is rolled back
to the mark. The driver turns runs on (`TypeChecker.RunTerms`, `DIESIS_RUN_TERMS`); a `TypeChecker`
made without the setting rolls back after every declaration, as all of Diesis did before.

*Why an answer found in one declaration holds in a later one.* Between the two the environment
has only gained constants, and a constant's record never changes. An answer about terms depends
on the environment through the records of the constants looked up while it was found, and through
nothing else; if they were all present, it is the same answer in every larger environment. In an
accepted declaration they are all present: every term that is reduced or compared has been
inferred first, and inference fails on a constant that is not declared. What the checker knows
about a declared name besides its record (that it is a recursor, a constructor, a structure) is
fixed when the name is declared, and a name is declared once. Three things are added so that the
argument does not rest on that alone. A declaration during which any lookup found a constant
absent keeps nothing (every read of a constant by reduction, inference and comparison goes
through one function, which records it). A run starts with empty memos, so nothing found outside
its declarations is in them. And a "not equal" is not carried at all: it is stamped with the
declaration it was found in and answers only there, as before. (The value kernel does carry it, and
then lets no refusal rest on it: see "A failure of an earlier declaration" below.) Binder variables (see Locals)
carry over because their ids, and so their types, are kept with the terms.

*What ends a run*, in each case before anything else is done: a declaration that fails or is
declined, for any reason; a declaration whose name is reserved for a built-in, because admitting
it changes which rules the checker applies; the run holding more terms than `RunTerms` (section
8); and every other way into the checker: an inductive family, a quotient constant, an admission,
a registration or check for several threads, a fork, the reserving of the built-ins, and `Infer`,
`Whnf` and `IsDefEq` called from outside a declaration. So the memos of a run hold only what its
own accepted declarations found, under one set of rules.

*Terms made by someone else.* Between two declarations of a run the mark is open, and a term
the caller made then would be above it and would go with the run; a term of the run the caller
only looked up would be discarded under the caller's id. The checker continues a run only if the
arena is exactly as the run left it: the same number of terms, no call since that made or looked
up a term (the arena counts them), no rollback, the same open mark, not frozen. Otherwise the run
ends without the rollback: its memos are emptied, and its terms stay, as the caller's terms would
have stayed had there been no run.

*What it changes.* No rule and no order of rules. What changes is which answers are already in
the memos when a declaration starts, and through that the number of steps, and through the
steps which comparisons of arguments are made early (section 3). That is the qualification that
section 11 states for several threads, and it applies here in the same way: the rules are sound
whichever route is taken, and they are not complete, so nothing proves that a check with the
memos of its run finds exactly the equalities a check with empty memos finds. The eight libraries
and the Arena's tests give the same results with runs and without.

**Which variables a term reads, and bulk loading.** Every term node carries the set of its loose
variables in one word (`Node.Reads`). Bits 0 to 62 stand for `BVar(0)` to `BVar(62)`. The top bit
(`Node.Far`) is set for a term with a later one. Under a binder the word moves down by one place.
The top bit stays where it is, because nobody noted which later variables there were: with it set,
a low bit may be missing for a variable that has come near since. A closed term has an empty word.
A low bit that is set is always right. `ExprArena.SupportMask` gives the same answer in 32 bits,
with `SupportWideBit` for everything from `BVar(31)` on, and `UsesBVar0` answers yes when the top
bit is set, so it never drops an argument that is used.

The number of loose variables has 16 bits. From 65,535 on (`Node.Most`) the word holds the exact
number instead of the set, together with its top bit, and `Node.LooseBVars` reads it from there
(`LooseVariableTests`). An arena that has such a term no longer takes terms on the fastest road of
the reader. The flags hold the four traits (`HasFVar`, `HasMVar`, `HasLevelParam`,
`HasLevelMVar`) and nothing else.

During export loading, when `ExportReaderOptions.InternLoadedNodes` is `false` (the CLI default
when the value kernel is active, unless `DIESIS_INTERN_LOAD=1` or a test term-table cap is set),
the reader brackets loading with `BeginBulkLoad()` / `EndBulkLoad()`, appending expression nodes
directly into the current node block (`AppendAppBulk`, `AppendBinderBulk`, `AppendConstBulk`)
without probing or populating the main intern table (`_internOrigin` records the end of the
non-interned prefix). `AppendBinderBulk` writes the tag it is given with flags worked out as a
binder's, so it takes the tag of a function or a function type and no other: given a free
variable's it made one that did not carry a free variable's flag (found by review,
15 December 2026; `FastReaderTests`). Because `lean4export` already deduplicates expressions by
export id, skipping
load-time interning avoids millions of hash-table probes and resizes while keeping `SameLeaf` and
`StructurallyEqual` exact across any duplicate loaded nodes. Terms created during checking are
still interned as usual.

**Contiguous storage after a bulk read.** After a successful bulk
read the reader drops its index tables and calls
`ExprArena.CompactLoadedBlocks`. The arena copies whole blocks in id
order into one array and clears their node directory entries. Each id
still indexes the same 24 bytes. A partial last block stays writable.
The free-variable directory retains its original block
numbers. Retained storage counts the complete blocks once. The copy
temporarily costs another 24 bytes per node moved. Budgeted loads keep
the original layout. So do loads where the array would exceed the
runtime array length or reported heap headroom, or allocation fails.
Reported headroom is an estimate and cannot guarantee process memory.

The array length never exceeds the live node count. Checking an id
against that length suffices on the fast path. All other reads still
check the count before indexing a block. Compaction happens before
publication. A fork shares the frozen array and starts writing at or
past its end. Recycling a spent fork takes only private blocks.
Ordinary marks and fork rollbacks cannot cut the prefix. An explicit
earlier position in the parent first restores ordinary blocks for
the surviving nodes. Rollback detaches the array as it reduces the
count, drops discarded side tables and expands a packed support tail
as usual. Reusing a discarded id therefore reads the new node. No
checker verdict or environment entry is stored in the array.
`FastReaderTests` exercises these boundaries, including regrowth from
zero, cuts at and between block boundaries, and a budgeted load.

**Packed support on completed blocks.** Only overflow nodes read the
side array. During bulk loading the first append to a new block seals the
preceding block. If storing just its nonzero words and a directory takes
less space, the arena replaces the full array with that shorter array.
All block sizes are multiples of 32. Each directory entry holds a bitmap
for 32 consecutive nodes and the starting index of their data. Packing
emits complete masks in node order. The population count of the bits
strictly below a marked position is therefore the exact offset of its
mask within the group. This preserves bit 31 as well as every low bit.
The original inline flags and the checks for agreeing environments are
unchanged. A block with no side storage keeps its null array.

Only the loading thread packs blocks. The packed array is complete before
the directory reference changes, and only the old dense buffer returns
to the spare stack. A fast bulk append checks its block number before
writing through the cached pointers. A boundary always refreshes them.
Freezing is forbidden during loading. A fork reads the frozen parent
prefix and starts appending on a new block of its own. Neither fork
rollback nor spent-fork recycling can reach a shared block. Ordinary
marks cannot be taken during loading. An explicit earlier position in a
bulk block expands the surviving partial block back to dense form, drops
shorter arrays instead of recycling them and invalidates bulk pointers
if loading is still active.

`Packed_support_preserves_every_mask_across_groups_blocks_and_forks`
checks every bit position, sparse and dense blocks, the wide bit, terms
derived from earlier blocks and reads through a fork.
`Packed_support_expands_a_cut_block_and_never_recycles_short_arrays`
checks regrowth after an explicit cut both during and after loading.
`Bulk_rollback_invalidates_cached_append_pointers_before_reentering_a_block`
covers the fast append after an explicit cut has detached its target block.

*Classic kernel under non-interning bulk load.* The classic kernel reads terms that were loaded
without interning in two cases. One is the default: with the value kernel on, the file is loaded
without interning, and every inductive type, constructor, recursor, quotient constant and
built-in validation is still admitted by the classic kernel. The other is the classic kernel
(`DIESIS_VALUE_CHECKER=0`) run explicitly with `DIESIS_INTERN_LOAD=0`. In both, two
syntactically identical expressions — either two
duplicate loaded records or a loaded node and an identical node later constructed by `Subst` or
`Whnf` — can hold distinct `ExprId` values. No cache or fast path of the classic kernel becomes
unsound when distinct ids represent equal terms:
- **Equality checks (`a == b`) are sufficient, never necessary, for equality** across every
  semantic path: `IsDefEq` (`if (t == s) return true`), `SameDefinitionApplied` (uses
  `_a.SameLeaf`, which compares constant name and level-list contents when ids differ),
  `QuickIsDefEq` (compares literals by value via `LiteralsEqual`, never by id inequality),
  `MatchesUnderSubst` and `ClosuresEqual` (conservative fast paths that return `false` and fall
  back to full `IsDefEq` on mismatch), `TryFindAuxiliary` (falls back to `_a.StructurallyEqual` on non-matching ids), and
  built-in validation (compares freshly-interned scratch forms or calls `IsDefEq` / structural
  walks). No path treats `a != b` as proving semantic inequality.
- **Id-keyed caches (`_whnfCache`, `_whnfCoreCache`, `_inferCache`, `_inferOnlyCache`,
  `_defEqCache`, `_constLevelCache`, `_constTypeCache`, `_scratchConstTypes`)** map each id to a
  property of the term that id denotes. Duplicate ids merely store independent, equally valid
  entries; they can never return a result for a different term because distinct terms still never
  share an id.
- **Completeness / termination difference (why the CLI defaults `InternLoadedNodes = !useValueChecker`).**
  While sound, running the classic kernel with `DIESIS_INTERN_LOAD=0` loses `t == s` sharing
  between a loaded expression and an identical expression newly interned after unfolding. On
  Arena's `perf/loop-unfolded-once`, unfolding a self-referential definition once produces a term
  syntactically identical to the loaded term; with `InternLoadedNodes = true` (or in the value
  kernel, where `ValueStore` hash-conses values dynamically), `t == s` fires immediately and the
  file is accepted in ~2 s, whereas `DIESIS_VALUE_CHECKER=0 DIESIS_INTERN_LOAD=0` allocates a new
  `ExprId` and times out unfolding the loop. The CLI therefore defaults `InternLoadedNodes` to
  `true` when `DIESIS_VALUE_CHECKER=0` and to `false` when the value kernel is active, while
  honoring an explicit `DIESIS_INTERN_LOAD=0` or `1` override.

**Names of loaded terms.** Many terms of an export are copies of an
earlier one up to the numbering of their loose variables. Once a file of at
least 2^19 terms is read, every term has one 32-bit number: an earlier term in
the file it is a copy of. The place in a table only suggests the earlier term.
The name is given after comparing the kind, all fields, the names of the parts
and the order of their variables, so by induction the two terms are equal up to
an order-preserving renaming. For applications no hash is computed. The place to
look at follows from the names of the two parts, and a free place there says
that the term is new (`Round38Slot291Tests`). That is
the relation closures are already shared by. It is equality of syntax and
derives no conversion. Which variables a term reads stands in its node.

A term whose word has the top bit is far. It is named in the same turn as its
neighbours, by a longer way: its number points to an entry of `WideNames`, where its
name and its exact variables lie, one word for those before the 64th and as many
as it takes for a term that reads further. The rule is the same as for any other
term. It is looked for among the others first, in their places, so it gets the
name of its near copies, and then among the far ones, which have a smaller table
of places. The ranks of the variables have to fit one word together with the bound
variable, so a term with more than 63 variables has no name. Neither has one with
such a part, nor one for whose set there is no room, and they are described on
demand, as before. So are all terms of a file with more than 357,913,941 terms, and
the far ones after a block for whose names there was no memory
(`WideTermNamesTests`). No judgment is shared by a new rule: the names say only
that two terms are the same one, as above.

With more than one worker a second thread makes the numbers while the file is
read. It sees only blocks the reader has finished, in file order, and has ended before
the storage moves or a rollback takes a term back. The numbers do not depend on timing.
They take 6 bytes a loaded term and 16 more a far one, with at least 16 for a set
that goes past the 64th variable, and the table behind them is given back before
checking starts (`Round35Slot266NumberTests`).

**Fields that definitions read.** A definition of the form
`fun x1 .. xn => xi.f` is decoded once and the result kept with the definition's
`ConstantInfo`, where every worker finds it. It depends on the value of the
definition alone and goes with it when the definition is withdrawn. It is not
kept for a term made since the last mark (`Round38Slot293ProjectionTests`).

**Flat metadata arrays.** `Env`, `_ctorMeta`, `_recMeta` and `_structures` keep flat arrays
indexed by `NameId.Value` (`_dense`, `_ctorDense`, `_recDense`, `_structDense`) alongside their
backing dictionaries for names beyond the dense range. A lookup of a name below an array's
length reads the array alone, so the array must hold every such name that was entered. In the
three metadata tables a write enters the dictionary and, when the name is within reach, the
array as well; in `Env` a name within reach is in the array only and any other in the dictionary
only. A name out of reach when it is written is in the dictionary alone, and when the array
later grows past it the growth enters it (`Env` by moving it over; `SetCtorMeta`, `SetRecMeta`
and `RegisterStructure` by entering the dictionary's names in the range the array now reaches).
For the three metadata
tables, within reach is a name below 2^29 that is below 65,536 or below four times the array's
length (`DenseTableTakes`); four times the length is computed in 64 bits, since in 32 it wraps at
the longest length an array gets, 2^29, and a name the array covers would then have been entered
in the dictionary alone. `Env` keeps a name its array covers in the array only and tests the name
against the length first, so its own 32-bit product is never reached at that length. Until
15 December 2026 the three metadata tables did not enter such names on growth, and a family
admitted at a high name lost its constructor, recursor and projections once a later, lower name
had grown the array past it (`DenseMetadataTableTests`). `Withdraw`
clears every dense slot alongside its dictionary entry before releasing the admission. Worker
forks share the frozen dense arrays read-only.

## 3. The checker

**Admission.** `AddDeclaration` rejects a name that already exists, a repeated universe parameter,
and a universe parameter used in the type or value that the declaration does not list. It requires
the type to be a type and, for a theorem, a proposition. When there is a value, it infers the
value's type in full and requires it to be definitionally equal to the declared type. Definitions,
theorems and `opaque` constants must have a value. Axioms have none. An `opaque` constant has its
value checked and is never unfolded afterwards. Until 15 December 2026 neither kernel asked an
`opaque` constant for its value, and one without was admitted at any type as an assumption no
report of axioms names (found by review; the reader gives every one a value;
`OpaqueValueTests`). An axiom offered with a value is refused; until the same day only admission
from a manifest refused it, and the full check of either kernel checked the value and admitted
the axiom (`AxiomValueTests`).

`AddDeclaration` takes a definition, a theorem, an `opaque` constant or an axiom, and no other
kind. An inductive type, a constructor and a recursor enter the environment only as parts of a
family `AddInductiveFamily` has checked, and a quotient constant only through `AddQuot`. Until the
same day the public method took those kinds too and admitted a bare constant of any type under
them (found by the same review; `DeclarationKindTests`). `AddQuot` takes one of the four quotient
constants; a number that is none of them was read as `Quot.ind` for its name and type, and for
what it rests on was held to `Quot` being the quotient constant but not to `Quot.mk` being it.
It is now refused (`DeclarationKindTests`).

A declaration names no free variable. One whose type or value does is refused on every way into
the environment. `AddDeclaration`, `Register`, admission from a manifest and an inductive family,
for its type and every constructor, refuse it before any term of the declaration is typed
(`RefuseFreeVariables`, one read of the flag each term carries). `Register` refuses it and not
the later check, because a registered declaration can be read and unfolded by the check of
another, on any thread, before its own check has run. A
quotient constant is typed and compared with the type it must have first, and is refused when it
reaches `AddChecked`, the body of `AddDeclaration`, before it is admitted. A metavariable was
refused already, by the walk
for undeclared universe parameters and by inference. A free variable is a local of some check in
progress, and the
checker keeps its local context from one call to the next; until 15 December 2026 a declaration
naming one was typed from whatever the checks before had left there, and a theorem whose proof was
a leftover variable of the stated type was accepted in both kernels (found by review). The reader
cannot produce such a term, so no file was ever checked wrongly this way; a caller of the library
could. `ClosedDeclarationTests` offers one on each way in.

**Repeated declarations.** Libraries state many declarations twice under
different names, mostly auxiliary proofs. A declaration is answered by an
earlier check when that check finished and had the same type term, value
term, kind and list of universe parameters. With several workers the finished
checks of all of them are in one table (section 11). The judgment
does not depend on the name being declared. That the name is free, and that
the terms are closed, is still checked for every declaration. A withdrawal, a
failed check, or a rollback that could reuse a term id empties the table. A
fork accepts only an earlier place in the file, so the later declaration sees
everything the earlier one saw. With a ceiling, a budget or a requested stop
every declaration makes its own check. `TypeChecker.RepeatedDeclarations`
counts the answers.

**Inference.** Checking a declaration infers its type and value in full: every application checks
every argument against its binder domain. Inside definitional equality and reduction, where Lean
calls `infer_type`, types are inferred without those checks, as Lean does there: proof
irrelevance, eta for functions and structures, unit-like types, `IsProp`, the induction hypotheses
of iota and the K rule. A projection's type is inferred in the mode of the request it is part of.
Types found without checking are kept in a separate memo, so they never answer a request that
must check. Application spines and lambda and pi telescopes are processed with loops.
`let` is checked and then inferred by substituting the value (next paragraph). A numeral has type `Nat` and a string
literal type `String`, but only once the built-ins they stand for have been admitted (see
**Built-ins** below); until then a literal has no type, and a declaration that uses one is rejected.

**The type of a variable that stands for a value.** In `let x : A := v; b` the variable has the type `A` that is
written and unfolds to `v`, as in Lean. The value can have another type that is equal to `A`. Where equality of
types chains, either type will do. Where it does not (see the differences from Lean below), `v` in the place of `x` can make a term
pass that Lean refuses, and can make one fail that Lean accepts. With three types of which Lean finds
neighbours equal but not the two ends:

```text
def a : right := let x : left   := (m : middle); x     Lean refuses
def b : left  := let x : middle := (r : right);  x     Lean accepts
```

So if the two types differ, a call that evaluates to `v` and has the type `A` takes the place of `x`:
`(fun y : A => y) v` in the term checker, and a function kept in the environment in the value checker
(`WithWrittenType`). The value checker does the same for the parameter of a function when it finds the type of
a call, and for the local with which two function types are compared. This is asked where
`TypesNeedNotChain` holds: with the rules up to 4.37, and with those of 4.38 only once `Env.LooksIntoProofs`
is set. The answers agree with those of Lean 4.36.0 and 4.37.1 on 149 constructed
declarations; `WrittenTypeOfVariableTests` holds them. Versions 1.7.1 and before do not ask, and go wrong in both directions.
In 1.7.1 the builds for 4.36.0 and 4.37.1 do. The build for 4.38 gives the right answers for a file, as far as we
can tell, because such types cannot occur in one.

When an application is headed by a universe-polymorphic constant whose type starts with visible
`ForallE` binders and is not already cached in `_constTypeCache` or `_scratchConstTypes`,
`InferApp` (`TypeChecker.LazyInfer.cs`) walks those binders directly while carrying the constant's
universe substitution on the level-environment stack instead of instantiating the entire constant
type up front. In `InferOnly` mode, binder domains are skipped completely and only the residual
return type is materialised in one fused term-and-level pass (`MaterializeAppType`), without
substituting callee universes into caller arguments. In checking mode, each argument's type is
first compared against the unmaterialised domain closure via `MatchesUnderSubst` / `ClosuresEqual`,
an iterative comparison that activates a DAG memo after 256 visits and returns true only when both
sides would materialise to the exact same arena `ExprId` (requiring identical constructor, `BinderInfo`,
`ProjStruct`/`ProjIndex`, and evaluated `LevelId`s). Because `IsDefEq` accepts identical ids
immediately before inspecting eager mode or rules, this cannot accept anything `ArgumentTypeMatches`
would not accept.

For an uncached constant-headed application, `Lam` matched against a `ForallE`, or `LetE` telescope
(as a declaration value, `let` value, or application argument), bidirectional checking
(`TryCheckConstAppAgainstDomain`, `CheckLamAgainstClosure`, `CheckLetAgainstClosure`) checks its
subterms recursively and compares its unmaterialised return-type closure directly against the
expected type closure — avoiding binder re-abstraction (`Subst.Abstract`), `IsDefEqBinder`
re-opening, quadratic `LetE` body substitution, and return-type materialisation whenever shapes
align, and falling back to full materialisation and `IsDefEq`/`ArgumentTypeMatches` on any
mismatch. Once a term passes bidirectional checking, its id is recorded in `_verifiedTerms`
(cleared before every rollback and on `Withdraw`); a later check of the same term in the same
declaration or run computes its type via `InferOnly` (which builds the identical type id without
re-checking subterms) and caches it in `_inferCache`. For `CheckLamAgainstClosure`, when the
expected `ForallE` `rawForall` is already bare and inert (no loose bound variables from `prevArgs`
and no universe parameters from `lenv`), every binder domain matches syntactically under
`MatchesUnderSubst`, and `CheckBodyAgainstClosure` confirms the body's inferred type matches
`curForall` syntactically under the freshly opened locals (all at `id >= outerScope`, strictly
disjoint from any local in `rawForall`), `rawForall` is alpha-equivalent to `Infer(lam)` and is
stored directly in `_inferCache` (and in `_keptTypes` only when `!_a.HasFVar(rawForall)`), so
DAG-shared lambdas hit `_inferCache` on subsequent visits without re-traversing their body via
`InferOnly`. In the `Lam` telescope, when allocated free-variable ids strictly
increase and a raw binder domain has `LooseBVars <= i` and no free variable at or above `ids[0]`,
`Abstract(InstantiateRev(rawDom))` is identically `rawDom` and the domain is reused without
re-abstraction. In `IsProp`, when `UseInferOnly` is enabled and stripping visible `ForallE` binders
reaches a constant-headed term whose declared return type after those arguments is a `Sort` with
no universe parameter, the zero test is answered directly (since `imax(u, v) = 0` iff `v = 0`).

**Weak head normal form.** Head tests can read the head without walking the application spine.
`WhnfCore` applies every rule except delta and numeral arithmetic, as
Lean's `whnf_core` does: zeta; beta; projection
at the head of an application; iota; projection of a constructor application; the quotient rule.
With cheap projections, the term a projection projects is itself reduced only with `WhnfCore`.
`Whnf` repeats `WhnfCore`, then computes `Nat` arithmetic when the head is one of the operations
below and its operands reduce to numerals, which ends the reduction, and otherwise unfolds the
head constant if it is a definition or theorem, until none of these applies. This is the loop of
Lean's `whnf`. `Whnf` results are memoised for the current declaration, and so are full
`WhnfCore` results, as Lean's `m_whnf_core`: a cheap-projection call may read a full result but
never stores its own. A constant is unfolded, and a recursor reduced, only when it is given as
many universe levels as it declares, as in Lean's `unfold_definition_core` and
`inductive_reduce_rec`; otherwise the term stays as it is and inference rejects it. (Until
10 December 2026 `Whnf` and the reference checker unfolded such a constant anyway, dropping or
failing on the levels that did not fit, and iota did not look.)

Weak head reduction and `UnfoldAndReduce` run on a Krivine-style closure machine
(`TypeChecker.WhnfMachine.cs`) rather than rebuilding syntax trees at every beta, zeta,
projection, iota, quotient or delta step. A closure pairs a term id with an index into a
per-checker environment of delayed bound-variable bindings (`EnvFrame`/`EnvVal`) and an index
into a delayed universe-parameter substitution (`LevelEnvEntry`), while pending application
arguments sit on a flat closure stack (`_argStack`). Binder domains, discarded arguments,
non-projected structure fields and intermediate spines are never traversed or interned unless
demanded. When unfolding a universe-polymorphic constant to arguments, leading lambdas are
stripped against the argument stack; if the remaining body mentions no universe parameter, no
universe substitution is pushed at all; otherwise cold applied instances run lazily on the
closure stack until they reach `PolyCacheThreshold` uses (measured across 0, 1, 2, 3, 7 and 255),
at which point they populate `_constLevelCache` (and `_constTypeCache`/`_scratchConstTypes` in `LazyInfer`). Non-reducible application heads return without
unwinding so materialisation preserves intra-body DAG sharing in a single `Subst.TraverseMap`
traversal. First full projections of bare or `BVar`-bound structures reduce on the closure stack so
sibling structure fields are never materialised; repeated projections (including bare `BVar` slots
already present in `_whnfCache` or `_projSeenOnce`) route through `Whnf` / `WhnfEnvSlot` so shared
instances populate `_whnfCache`. Closed projected fields and closed iota results likewise route
through `Whnf` (for applied projected fields and applied `BVar` thunks, only `App`/`Proj`/`LetE`
and never `Const`, so accelerated `Nat` arithmetic still sees its arguments before any delta
unfold); when a projected field is already in `_whnfCache` and every pending argument on `_argStack`
unwraps through zero or more `BVar` bindings to a closed term, `TryBuildBareApp` routes the applied
term through `Whnf` so repeated `brecOn` calls share their results. When unwinding a recursor-headed
application, closed sub-applications consult `_whnfCache`/`_whnfCoreCache` and exact-arity closed
recursor sub-applications route through `Whnf`/`WhnfCore` (returning immediately if stuck or if no
trailing arguments remain, and continuing if a cached reduct made progress with trailing arguments).
In `TryIotaClos`, `MinorUsesAnyIh` scans the minor premise body (including nested binder domains and
let types, with a visited set of `(ExprId, depth)` pairs and no depth or node cap) after stripping
the `numFields + numRecs` lambdas that `ReduceClos` immediately consumes; when no induction
hypothesis binder is referenced, `recPrefix` materialisation and recursive call construction are
skipped while the `InferOnly(field)` inductive-head check remains unchanged. On `BVar` lookup,
`MaterializedPlus1` is used only when `ev.Value.Env < 0`, so materialising a closure into a
recursor prefix never replaces an outer-environment closure with a flattened copy that discards
call-by-need `WhnfPlus1` sharing. During lazy delta reduction, strictly
higher-priority single-side unfolds chain directly inside `WhnfCoreUnfoldedChain` without
materialising intermediate application spines whenever the other side cannot trigger a projection
or numeral rule, preserving Lean's exact unfolding order. `CheckLevelParamsDeclared` retains an
8-slot cache keyed by `(declared level parameter list, arena epoch)` so alternating parameter
lists reuse their visited sets without clearing, invalidating the active slot on any exception
and all slots on rollback.

*Why the closure machine is sound.* Every binding in `_envVals` records the `(Expr, Env, LEnv)`
closure captured at the site that produced it; materialising a bound variable evaluates it in its
own level environment rather than the callee's, preventing universe-parameter capture when caller
and callee share parameter names, and lifts open values by the binder depth entered. In full
(`delta = true`, `cheapProj = false`) reduction only, a binding reduced bare caches its WHNF
arena id on its `EnvVal` slot (call-by-need thunk update), which cannot be read by `WhnfCore` and
computes the same reduct as re-evaluating the binding. Bare arena subterms in projections, iota
and quotients route through `Whnf`/`WhnfCore` so `_whnfCache` stays populated. Every machine
stack is restored to its entry watermark in `finally` (including on budget exhaustion or early
comparison abandonment), and `_unfoldHits`/`_constTypeHits` are cleared alongside `_constLevelCache` before any
arena rollback, so no closure or id can outlive the call or survive a rollback. No reduction rule
or rule order changes; `WhnfMachineTests` covers each failure mode (universe capture, binding
order, lifting under binders, cached constructor/major unwinding, cheap projections, extra iota
arguments and exception stack restoration).

*State lifetime across `Withdraw`, rollback and fork transfer.* An inductive admission that fails
calls `Withdraw` to remove provisionally admitted constants from `_env` without rolling back the
arena, so arena `ExprId`s stay live while constant definitions may change on a later admission:
- `_verifiedTerms` holds `ExprId`s proven well-typed in the current environment; `Withdraw`,
  `DiscardAllTermCaches` (before rollback) and `TakeStorageOf` (before fork transfer) all empty
  it, so a term verified against a withdrawn constant can never take the `InferOnly` shortcut
  after re-admission (`InductiveConformanceTests.A_withdrawn_declaration_clears_verified_terms`).
- `_constTypeHits`, `_unfoldHits` and `_projSeenOnce` store only heuristic counters/flags
  choosing between lazy closure evaluation and eager caching (both paths always read the current
  `ConstantInfo` from `_env` and never return a cached type or reduct from the counter itself);
  they are emptied in `Withdraw`, `DiscardAllTermCaches` and `TakeStorageOf`.
- `_levelCheckCache` (8 slots keyed by `(declared level parameter list, arena epoch)`) records
  purely syntactic arena-node checks (no `LevelMVar`, no `MVar`, every `LevelParam` in
  `declared`) and never reads `_env` or any constant declaration. Because `Withdraw` neither
  mutates nor reuses arena ids, entries remain valid across `Withdraw`; any exception invalidates
  the active slot, any arena rollback advances `_a.Epoch` (invalidating all slots), and
  `TakeStorageOf` clears every slot and resets `Params = null, Epoch = -1`. The subterms visited
  are in one table for all eight slots (`_levelCheckSeen`), each under the number its slot was
  given when the list took it. A number is given out once: a slot that is taken by another list
  gets a new one, and a slot made invalid is never looked up, so what was recorded under a
  number can be found only while the slot that holds the number is valid for the same list and
  the same epoch. `DiscardAllTermCaches` empties the table and starts the numbers again, after
  making every slot invalid; so does running out of numbers. (Each slot had a table of its own
  until December 2026. A slot's use varies from a handful of subterms to most of a run's, and a
  table sized by one use was wrong for the next; the sum over the slots is steady.)
- All call-scoped stacks and scratch buffers (`_matchStack`, `_matchSeen`, `_bidirArgBuf`,
  `_argStack`, `_envFrames`, `_envVals`, `_lEnvs`, `_lArgs`, `_iotaScratch`, `_fvarTypes`,
  `_revArgs`, `_levelCheckLevelStack`) are restored/cleared in `finally` before returning to the
  caller, so they are empty at every admission, rollback and fork-transfer boundary. The non-reentrant
  scan scratch (`_bvarScanStack`, `_bvarScanVisited`) is cleared at the start of every
  `MentionsBVarRange` call and trimmed/cleared in `TrimMachineStacks` (and never transferred across
  forks).
- Parallel fork transfer (`ExprArena.TakeBlockOf` and `TypeChecker.TakeStorageOf`) runs only on a
  spent fork (`_spent = true`, `_forkedInFreeze = -1`, `_scratchSlots = []`) after calling
  `DiscardAllTermCaches`, `DropKeptCaches`, and clearing `_levelCheckCache` and `_scratchUsed`,
  and resets `_lastForkOrder = -1`, `_lastForkBuiltinsMask = 0`, `_keptEpoch = _a.Epoch` and
  `_keptTop = 0`; `Withdraw` never runs on a frozen fork.

Iota differs from Lean 4.36's `inductive_reduce_rec` in one evaluation-order choice.
For a single nonrecursive, unindexed structure with at least one field, the kernel can
reduce a constant branch before reducing the major premise. Admission records the field count
in `ConstantMinorArity` only when the recursor eliminates into every sort. If the structure can
live in `Prop`, the absence of indices then means all its fields are proofs. This excludes
an existential hiding a data witness. Lean 4.36 leaves a proof of a structure whole, so the 4.36
build records the count only for a type whose universe is never zero. Before 1.7.0 it recorded it
for propositions too, and so accepted a constant branch over a proof that Lean 4.36 refuses. Mutual, nested, recursive and indexed families and
fieldless constructors keep their ordinary rules.

The branch must start with a lambda for each field. Its remaining body must have no loose
bound variables, so substituting the projections of the major premise would leave that body
unchanged. This gives what structure eta followed by iota and beta gives, without computing
projections or inspecting a potentially nonterminating proof. The body retains the branch's
universe substitution and receives any arguments after the major premise. Typing still checks
every argument, including the major. The field count belongs to the derived recursor and is
withdrawn with it. No new memo table or mutable worker state is involved.

For a recursor with the K property, the major premise
as written is first replaced by the constructor applied to the parameters taken from its type,
after checking that the types agree, so a proof is never reduced to find this out. The major
premise is then reduced with `Whnf`, unless it is a proof and the rules are those of Lean 4.37 or
later (see below). A `Nat` literal is rewritten one constructor deep and used as
it is, and a string literal is expanded and reduced. For a structure that supports eta, a major
premise that is not a constructor application is replaced by the constructor applied to its
projections. The reduct is built from the minor premise and the
constructor's fields. The induction hypotheses are built at reduction time by inferring the type
of each recursive field. Lean instead instantiates a rule right-hand side stored with the
recursor.

**A recursor that leads to a recursor.** What a step leads to is often the call of another
recursor, such as an if-then-else in the body of a loop. The kernel then reduces the major premise before
it builds that call, and builds only the branch that the constructor selects (`EvalChosen`), in a
loop as long as branches lead to further calls. It does so under the conditions of the step above:
the same reduction of the major premise, the constructor, its numbers of parameters and fields,
and the number of universe levels. Whatever does not meet them is built as a whole and goes the
ordinary way: a stuck major premise, a recursor with the K property, one whose major premise can be
a proof, constant minor premises, recursive fields, and more than 32 values. The positions and
branch bodies of a call are kept by the id of its term until the session is reset. They are syntax
alone, and an entry is used only for the same term and the same recursor.

**Proofs as major premises.** Lean 4.36 reduces a proof to find its constructor and never takes
one apart. From Lean 4.37 on both are the other way round (`LeanProfile.ProofMajorsAsWritten`).
A proof stays as it is written, so a recursor over a theorem of `Acc` or of another recursive or
indexed proposition is stuck unless the constructor stands there. If the type is a structure and
the recursor eliminates into every sort, the proof is taken apart into its projections
(`RecursorMeta.TakesProofsApart`). All its fields are then proofs, so no witness comes out of an
existential. Admission records whether the values of a type are always proofs, never, or only at
some universes (`RecursorMeta.WrittenProof`). In the last case the type of the major premise
decides. The value checker contracts beta redexes and lets when it evaluates the arguments, and
the other two checkers contract them at the head of such a proof to agree with it. Lean compares
the proof without that step, and does not look through the variable of a `let` either, so a
constructor behind one of these is found here and not there. That is sound. It is the one place
where these builds are known to reduce a proof that Lean leaves alone.
Definitions that match on a proof this way are not compiled to a decision tree
(`StructureMajorTests`, with the answers of Lean 4.36.0, 4.37.0 and 4.37.1).

**Definitional equality.** `IsDefEq` first compares ids, then consults a memo that holds positive
answers for the current run of declarations (section 2) and negative answers for the current
declaration, or for the current session. A failure found during early argument comparison can
only answer another early comparison.

*A failure of an earlier declaration.* The comparison is not complete, so what fails after one
history can succeed after another. A failure is therefore never a reason to accept anything: every
use of it refuses or tries another way. It is also no reason to refuse. What follows from a failure
can be stored without it: a recursor whose major premise does not get the type of the constructor
stays stuck, and its normal form is kept. So the session itself is marked by its first failure, and
the mark stays until the session ends. When a declaration is refused in a session that was marked
before it began, it is checked once more from an empty session, and only that refusal stands. A
question from outside a declaration (`Whnf`, `Infer`, `IsDefEq`) has no second check, so it starts
from an empty session after a failure. The types of an inductive family are different: a refusal there only sends the caller
to its own checks. A failure that read an absent constant or was found in eager mode is not kept.

After the memo it applies these rules in the order of
Lean 4.36's `is_def_eq_core` and `lazy_delta_reduction`, with one comparison made earlier than
Lean makes it, described after the list:

`IsDefEq` first compares the two terms as written, apart from the names and
annotations of their binders, which take no part in typing or reduction. The driver asks it about
recursor types that an export annotates differently. An equal pair needs no evaluation, so the
checker kept for outside questions is often never built. Any other pair, and any call with a
step limit, a resource budget or a cancellation, is evaluated as before.

1. Quick cases: two sorts by level equivalence; two pi types or two lambdas, domains then bodies
   under one shared fresh variable; two literals by value.
2. When the right side is `Bool.true` and the left side has no free variables, the left side is
   reduced with `Whnf`, and the two are equal if that gives `Bool.true`. This is how proofs by
   `decide` are checked.
3. `WhnfCore` with cheap projections on both sides, and the quick cases again if either changed.
4. Proof irrelevance: when the type of the left side is a proposition, the answer is whether the
   two types are definitionally equal, and that answer is final either way.
5. Lazy delta, repeated until it decides or neither head can be unfolded:
   1. Zero against zero is equal. Two successors, a nonzero literal counting as one, compare their
      predecessors, and that answer is final.
   2. On terms without free variables, numeral arithmetic on either side; the comparison goes on
      with the result, and its answer is final.
   3. One unfolding step. When only one head is a definition and the other side is an application
      of a projection that reduces, the projection is reduced instead. Otherwise the side whose
      reducibility hint comes first is unfolded: an abbreviation before a regular definition, a
      regular one before an opaque one (a theorem counts as opaque), and of two regular
      definitions the greater height. On a tie both sides are unfolded, and when the two heads are
      the same regular definition, levels and arguments are compared first: equality ends the
      comparison, and a failure is remembered for the declaration so the pair is not tried again.
      An unfolded side is reduced with `WhnfCore` and cheap projections, and the quick cases are
      tried.
6. Two constants of the same name with equivalent levels are equal.
7. Two projections of the same field of the same structure: lazy delta on the projected terms.
   When it stops, the two fields are compared if both terms are constructor applications, and
   otherwise the two terms.
8. `WhnfCore` with full projections on both sides. If either changed, the comparison starts again.
9. Two applications with equal heads and equal argument lists.
10. Eta: a lambda against a term whose type reduces to a pi type.
11. Structure eta: a constructor application of a structure without recursive fields against
    another term of that type, compared field by field through projections. Proofs never get
    here, because rule 4 has answered for them.
12. A string literal against `String.ofList` applied to a list: the literal is expanded.
13. Two terms of a structure type whose constructor has no fields are equal.

**Chains of projections.** Two instance paths often read one value through different structures.
Before rule 3, the kernel follows both sides through leading projections, and through calls of definitions
that only project one argument, to the first value that is neither. If the two ends are one value,
or a full comparison finds them equal, the sides are equal. Otherwise nothing is concluded and the
rules run as listed, because a step between the ends can show an equality that the ends do not. An
attempt spends the step allowance of early argument comparison (131,072 steps for a declaration)
and stops when that is gone. At most 32 attempts nest, so the extra stack is bounded. The end of a
chain is kept in the unfolding memo of the value. Lazy delta needs the single step, so for these
definitions it takes that step again.

The [4.37 builds](lean-versions.md) move rule 4 before rule 3. In rule 11 they also
allow a partial constructor. After comparing the two function types, the checker opens
each remaining binder of the constructor type and applies both sides to the same fresh
local. It compares all fields of the resulting structure, including the newly supplied
ones. Looking for binders on the other side could miss a field behind a type alias.
Both kernels also reject loose bound variables in inductive and constructor types
before processing nested inductives, on every build.

An application argument written `eagerReduce _ _` has its type compared in eager mode, as in Lean:
rules 2 and 5.2 then apply to terms with free variables too. A negative answer found in eager mode
is not memoised.

One comparison is made earlier than Lean's kernel makes it. Straight after rule 1, two
applications of the very same definition or theorem (the same name and the same list of levels) to
the same number of arguments have their arguments compared, last to first. If every pair is equal
the terms are equal. Otherwise nothing is concluded and the comparison goes on with rule 2. The
conclusion is the congruence of rule 9, which asks nothing of the two terms beyond what it
compares, so it adds no equality that does not hold; it only finds some much sooner. Lean
compares the arguments of two such applications only in rule 5.3, for a regular definition it is
about to unfold, after it has reduced both sides and tried proof irrelevance. On a library of
mathematics that order sends every pair of proofs `thm a b` and `thm a' b'` to rule 4, which
instantiates the theorem's statement twice and compares the two statements, and unfolds both of
two applications of a reducible definition before it looks at an argument. Other equal heads (a
local variable, a constructor, an axiom, a recursor) are left to the usual order: comparing their
arguments first was measured to cost more than it saved.

The early comparison can also be far the longer route: a reducible definition may throw most of
an argument away, and comparing two large arguments that differ means unfolding everything in
them, which Lean's order, unfolding the definition first, never starts. So each declaration has
an allowance of steps, `TypeChecker.EarlyArgumentSteps` (131,072), for early comparisons that do
not end in "equal". A comparison that would take the declaration past it is given up where it
stands, and from then on that declaration is checked with the rules in Lean's order alone. One
that runs out of stack is given up in the same way. Giving up concludes nothing: the pair goes on
to rule 2 as if it had not been tried, and it is not entered among the argument failures of rule
5.3, where a pair compared to the end and not found equal is. A comparison is given up by an
exception raised where steps are counted and caught where the comparison began; every memo is
written only when the comparison, reduction or inference it records has returned. A completed
subcomparison can therefore be reused even if its caller later gives up. If it failed, it
can only make another early attempt fall back to the usual rules. The allowance is not a limit on
what can be checked. It chooses between two routes to an answer, both of which only ever apply
the rules above, and it bounds what the earlier route can add to a declaration's time. Its value
was measured, and so were the alternatives (none, one for each comparison, and one in proportion
to the declaration's other work): see [performance.md](performance.md). Several checkers of the
Lean Kernel Arena make the same comparison before reducing (nano-lean, sokonanoda and alien among
them), each under a budget of steps of its own design.

**Two routes, neither followed for ever.** Several comparisons can be decided in two ways, and
either way can be endlessly longer than the other. The kernel gives the way that comes first in Lean's
order 1,024 steps, then the other one 32,768, and then lets the first run to its end. It does so in
three places of rule 5:

- Two applications of the same regular definition: the arguments are compared first, and the
  unfoldings of both sides are the other route. The definition may throw away the argument that
  makes the comparison long.
- An operation on numerals with an operand that is still to be reduced: it is computed first. The
  other route leaves the operation as it stands and unfolds the other side, which may contain it.
- Two definitions of different height, where the side to be unfolded first stands as it is among
  the arguments of the other. That other side may return it, as an if-then-else returns a branch,
  so it is unfolded for up to 1,024 steps to see whether it does.

Only "equal" counts from a route that is not run to its end in Lean's order, and each such answer
follows from one rule: congruence, a full comparison after unfolding, the computed numeral, or a
reduct that is the very same value. A route that is given up concludes nothing, and since the first
one then runs in full, every answer it would have found is still found. A pair is entered among the
argument failures of rule 5.3 only after such a full run. Steps spent in vain, and 4,096 more for
leaving a route, are charged to the declaration's allowance for early comparisons. When that is
used up, only Lean's order is left, as it is throughout with an allowance of 0. A route inside
another one is bounded by the outer limit, and its own first way gets 64 steps there. A single early
comparison of arguments, or of the ends of two chains, now stops after 4,096 steps.

A comparison that ends within a limit has to answer as one without a limit would, because its
answer is remembered, and so is the value of every term reduced on the way. A recursor that
compares two types to see whether it can take a step stays as it is when they differ. So the
rules behind an answer are the same in both cases. Under a limit a closed Boolean is first
given to the kernel on terms, whose "yes" is a reduction and settles the question. After its
"no" the values decide.

**Arguments that are proofs.** Wherever the arguments of two applications of one constant are
compared (the early comparison, rule 5.3 and rule 9), a pair of differing arguments is not compared
at all when the constant's own type says the argument is a proof. `TypeChecker.ProofArgumentMask`
reads that from the type as it is written: position *k*, among the first 64, is marked when the
domain of the *k*-th binder is `∀ xs, h ys` and `h ys` is a proposition by the type of `h` alone.
`h` is a constant, or a variable bound by an earlier binder of the type or among the `xs`, and its
type as written is exactly as many binders as there are `ys` followed by `Prop`. A function into
a proposition is a proposition, so the `xs` do not matter. Nothing is unfolded or reduced to find
a mark, and anything the test does not recognise is not marked: a domain that is a proposition
only after unfolding, an argument past the binders that are written, an argument past the 64th.
Those are compared as before, which for two proofs is rule 4.

Why the unmarked arguments decide: take `c a₁ … aₙ` and `c b₁ … bₙ`, both well typed, the levels
of the two heads equivalent, and every unmarked pair equal. Going from the left, when the
arguments before position *k* are equal, the two instances of the *k*-th domain are equal; if
*k* is marked they are one proposition, `aₖ` and `bₖ` are two proofs of it, and proof
irrelevance makes them equal, so the induction goes on. This is the conclusion rule 4 would
reach for the pair by inferring both types and comparing them, without the inference and the
comparison. On Mathlib's first 100,000 declarations 134,673 pairs were left uncompared, and the
steps of the check fell by 13.5% ([performance.md](performance.md)).

**Parameters a projection function does not read.** For a definition whose body is `fun … x … => x.i`, such as
`LE.le`, the first comparison of arguments passes over every parameter but the structure `x`. Unfolding both
calls leaves `x.i` and the arguments behind the parameters, so the others have no part in the answer. Lean
unfolds the two at once, as such functions are abbreviations, and does not compare them either. This holds only
for a call with at least as many arguments as the body has binders: `LE.le Nat` does not unfold, and there the
parameter is all there is to compare. And it holds only for a call that is no proof, by the next paragraph. If
a parameter was passed over, the proofs among the other arguments are compared, as their types can name it too.

**Two proofs that come to one value.** Lean compares the types of two proofs before it unfolds anything, and that
answer is final. Several short ways look further first: two terms with one kept normal form or one kept
unfolding, two chains of projections with one end, a definition that unfolds to the recursor call on the other
side, and two calls that differ in an unread parameter. When one of them says "equal" for terms that may be proofs, their types
are compared, and the answer for the types counts (`EqualBelow`). The two can differ only where equality does
not chain (below), so this is asked with the rules up to 4.37, and with those of 4.38 only once
`Env.LooksIntoProofs` is set. Versions 1.7.1 and before do not ask, and accept two such proofs.

**An equality that rests on two proofs is kept apart, with the rules up to 4.36.** Two proofs are equal by their types, whatever they reduce to. A
recursor from a proof into data can compute with one of them and be stuck with the other. If a definition `f` computes
data in this way, `f p` and `f q` are still equal, for Lean compares the arguments of one definition before it unfolds
it. But of a recursor it lets both calls compute before it looks at their arguments. So it refuses to equate what a
recursor makes of `f p` and of `f q`, and also a quotient's `lift` or a function in a record. `_restsOnProofs` is set
when two proofs are equal by their types or a proof argument is skipped, and each comparison hands it to the one around
it. Calls of a recursor whose arguments are equal only in this way go on to compute. The pair is remembered as
`Conversion.EqualByProofs`, which answers the same question again and is not used for terms that contain the
two. The rules of 4.38 have no such recursor. Those of 4.37 leave a proof below a recursor as it is written. If it is written as a call
that could be reduced, Lean finds some equations by the arguments that this kernel, which reduces the call, finds in no other way than by comparing
them early. So the mark is not set there, and the difference described above stays: the first kernel accepts some equations that Lean 4.37 refuses,
and the second kernel then declines the file. On 4,086 random equations that Lean 4.36.0 refuses, version 1.7.3 accepts 220 and this kernel
none, and it accepts all that Lean accepts. `ArgumentTypeAgreementTests` holds such equations with Lean's answers.

The argument for proofs needs both applications to be well typed, so the marks are read only while a
declaration's own type and value are checked (`CheckTypeAndValue`, on one thread and in a fork
alike), where a term is compared only after it was inferred with every check, or is the type or
the reduct of one that was. `IsDefEq`, the admission of an inductive type and the
driver's comparison of recursors compare every argument. The marks of a constant are a function
of its record and of the records of the constants its type names, and a record never changes
while the constant is in the environment, so they are kept by constant for the life of the
checker; when a constant is withdrawn (an admission that failed) all of them are dropped. Each
checker and each fork has its own table, so nothing here is shared between threads; a fork takes
the switch from its parent. `DIESIS_PROOF_ARGUMENTS=0` compares every argument, as before.
rpylean keeps such marks (its author measured them at 24.4% of its instructions), and other
checkers of the Lean Kernel Arena leave proof arguments out in the same place; nothing was copied
from them. A mark for an argument
the constant's value does not use is a different thing, is not sound without more care than a
type gives, and is not made.

The height that orders unfolding is the one the export states for a regular definition. A caller
that states none, such as a unit test, gets one more than the greatest height among the constants
the declaration's type and value mention. The differences from Lean's kernel that we know of are
five. The memo also keeps negative answers, where Lean caches only positive ones and the argument
failures of rule 5.3. Arguments that are proofs by the constant's type are found equal without
rule 4: Lean compares the two inferred types, and since its comparison is not complete it could
fail to find two such types equal that are both equal to the one domain; the proofs are equal
all the same, and a file can then be accepted here that Lean's kernel, for want of finding
that, rejects. One such case is known, given below. And the early comparison of arguments described above: an answer can differ
from Lean's only where Lean's order would not have found an equality that holds, and the time a
comparison takes can differ either way. Because the allowance is counted in steps, and the steps
a comparison takes depend on the types and equalities a checker has kept from earlier
declarations, whether a given pair is compared early can differ between two checkers that have
checked different declarations before, as two threads of a run on several threads have
([section 11](#11-checking-on-several-threads)). The answer could differ with it only in that
same case, an equality that holds and that Lean's order does not find. None was met in the eight
libraries or the Arena's tests. Random equations made for the purpose, with the rules of Lean 4.37.1
and constants that take data out of a proof (such as `Acc.rec`), do show some: of 2,400 this kernel
finds 145 equal that Lean refuses, nearly all by the early comparison, and all 145 hold in the type
theory. Without such constants 41,640 equations gave no difference of this kind.

The fourth concerns universe levels. Up to 4.37 Lean's comparison of levels is incomplete, so that
it refuses equations such as `imax v 3 = max v 3`, which are accepted here. Lean 4.38 has a new
comparison, whose code gave the right answer on 20,000 random pairs.

The fifth concerns proofs that are written as a call of a function or as a `let`, with the rules of 4.37 only.
Lean 4.37.1 compares the types of two proofs as they are written. Here the call or the `let` is
contracted first, and the type written for its variable is lost. With the three types of the next paragraph,
`K : Type → Prop`, `k : K middle` and `r : K right`,

```text
theorem c : (fun x : K left => x) k = r := Eq.refl ((fun x : K left => x) k)
```

is accepted here and refused by Lean 4.37.1, which finds `K left` and `K right` different. It goes the other way
too: with `K middle` as the written type, `r` as the argument and a proof of `K left` on the other side, Lean 4.37.1
accepts and this kernel refuses. A `let` in the place of the call behaves alike. Lean 4.36.0 contracts first as well,
and the build for 4.36.0 gives its answers. A proof behind the name of a theorem or a definition is not
affected. Both equations hold in the type theory. No example is known outside constructed tests.

The known case for proofs needs three types in a row, `left`, `middle` and `right`, of which Lean
finds neighbours equal but not the two ends, as its comparison is not transitive. With

```text
Good : Type → Prop        p1 : Good left        p2 : Good right
g : (t : Type) → Good t → E
```

both `g middle p1` and `g middle p2` are well typed, and this kernel accepts that they are equal.
Lean 4.32 to 4.37.1 compare `Good left` with `Good right` and refuse it. The equation holds in the
type theory, since both proofs are proofs of `Good middle`. We know of no false statement that can be
derived from it, and have no proof that there is none. A constructed test showed it in 1.7.0; the
rule dates from 13 December 2026, so versions since then should answer alike. Mathlib does not
depend on it: it is accepted in full with `DIESIS_PROOF_ARGUMENTS=0`, which compares these
arguments as Lean does and refuses the equation.

The case needs a constant that gives different data for equal proofs: a recursor that finds the
constructor of a proof that is written out, and finds none in a variable. No file under the rules of
Lean 4.38 can have one, as far as we can tell: a proposition with constructors has a recursor into
data only if it is K-like or has eta, and a quotient is not a proposition. A declaration given in
code without the flags of 4.38 still gets the recursor of earlier versions. When one is admitted,
`Env.LooksIntoProofs` is set, and from the next declaration on every argument is compared. Builds for
earlier versions keep the difference for arguments, because `Acc` would set the flag at the start of every library;
comparing every argument costs 12.3% more instructions on 97,880 declarations of the 4.36 export.

That leaving the proofs out accepts only equations of the type theory is proved in Lean for a model of
the calculus ([`Skipped.lean`](../proofs/reuse/Skipped.lean)). That Lean's comparison finds the same
equations under the rules of 4.38 is proved for one fragment of the written types
([`Places.lean`](../proofs/reuse/Places.lean)). For the rest it is believed and not proved.

**Projections.** `InferProj` requires the value's type to reduce to the named structure applied to
its parameters. It checks the sort of that type at the actual universe arguments. For a
proposition it opens the instantiated constructor type one binder at a time. The projected
field must be a proof, and so must any earlier field that a later field's type depends on.

Otherwise it takes the selected field's domain directly from the constructor type. Admission
requires a forall node for each parameter and field as written (section 4). Level and term
substitution preserve those nodes, and weak head reduction leaves a forall alone. Walking
past them therefore selects the same domain, and a missing binder still fails the check.
Only that domain needs the constructor's universe substitution. It is done before inserting
any terms from the caller, whose universe names may coincide with the constructor's.
One simultaneous substitution then supplies the parameters in order followed
by the earlier projections of this same value. In de Bruijn order the last of those arguments
replaces index zero. Under a further binder the substitution lifts the arguments as usual.
This gives exactly the type obtained by opening each binder in turn. No result is shared
between projections beyond the existing inference caches. The argument list belongs to this
call and the substituted type has the same lifetime as any other inferred type. The equality
rules are unchanged. Doing less work can change when the existing allowance for comparing
arguments early runs out, with the qualification about completeness above.

**Numerals.** Natural number literals are `BigInteger` values from the .NET base library; no GMP or
other native library is involved. `Nat.add`, `sub`, `mul`, `div`, `mod`, `pow`, `gcd`, `beq`,
`ble`, `land`, `lor`, `xor`, `shiftLeft` and `shiftRight` are computed directly when applied to two
arguments that both reduce with `Whnf` to a literal or `Nat.zero`. This is the list in Lean 4.36's
kernel. `Whnf` also turns `Nat.succ n` into a literal when `n` reduces to one, so a numeral written
with successors counts as well. As in Lean, the result of `add`, `mul`, `pow` and `shiftLeft` may
not exceed 128 MB, and the second argument of `pow` and of a `shiftLeft` of a nonzero number must
fit 32 bits. Lean reports a violation as an error. Diesis declines the declaration, because the
refusal says nothing about whether it is valid.

For numerals of 2,048 bits and more, `add`, `sub`, `mul`, `land`, `lor` and `xor` are computed by
`LargeNat`, a part of the trusted kernel. It works on four machine words at a time and multiplies
only by the words of a factor that are not zero, because a table of bits is a long number that is
nearly all zeros. A product of two dense factors and numerals above 8 million bits stay with
`BigInteger`. It keeps nothing from one call to the next, and its tests compare it with arithmetic
done digit by digit. The reference checker does not use it.

As in Lean, this arithmetic is part of `Whnf` and not of `WhnfCore`, and inside definitional
equality it is computed directly only on terms without free variables or in eager mode (rules 2
and 5.2). Until 10 December 2026 Diesis computed it inside `WhnfCore`, on open terms as well, and
needed the numeral limits that section 8 no longer lists.

**Offsets.** When both sides are sums of the admitted `Nat.add` with numerals
or successors, the successors they have in common are taken off at once. By
the zero and successor rules `x + k` is `k` successors on `x`, so the verdict
is the one single steps reach, both ways.
The same applies when one side is a call of a definition and the other the
recursor call it stands for. The call is unfolded once, and only the very same
value on the other side counts as equal.

**Built-ins.** The kernel computes with some constants it knows by name, and each of those rules
is sound only for the declaration Lean's core library gives the name. Nothing is trusted because of
its name. The driver reserves the names before the first declaration (`ReserveBuiltins`). A
declaration with a reserved name is admitted only if it passes the check below; otherwise it is
rejected, with the reason. The kernel computes with a built-in only after that. Until then it reads
in the place of the name one that no constant can have (`NameId.None`, `TypeChecker.Builtins.cs`).
Up to version 1.7.0 this was the anonymous name, which a file may give to a constant of its own, and
such a constant was then taken for the built-in. If an inductive admission is withdrawn, any
built-in in it is forgotten. The checks follow Lean4Lean's `checkPrimitiveInductive` and
`checkPrimitiveDef` (`Lean4Lean/Primitive.lean`, written against Lean 4.36), restated here; no code
is shared. This is the complete list of names the kernel trusts:

| Reserved name | What the kernel does with it | Admitted only as |
|---|---|---|
| `Nat`, `Nat.zero`, `Nat.succ` | types numerals; turns a numeral into `Nat.succ` of its predecessor and back; offset comparison | an inductive alone in its declaration, with no universe, parameters or indices, of type `Type`, with exactly `zero : Nat` and `succ : Nat → Nat` in that order |
| `Bool`, `Bool.false`, `Bool.true` | the result of `Nat.beq` and `Nat.ble` | the same, with `false` then `true` |
| `Nat.pred` | stating `Nat.sub` | a definition `Nat → Nat` with `pred 0 ≡ 0` and `pred (succ x) ≡ x` |
| `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.pow`, `Nat.shiftLeft`, `Nat.shiftRight` | computed on numerals | a definition `Nat → Nat → Nat` with its two equations by recursion on the second argument, `f x 0 ≡ …` and `f x (succ y) ≡ …`, with `x` and `y` free |
| `Nat.beq`, `Nat.ble` | computed on numerals | a definition `Nat → Nat → Bool` with its four equations on `0`/`succ` × `0`/`succ` |
| `Nat.div`, `Nat.mod` | computed on numerals | a definition that equals Lean's fuel recursion: the top equation into `Nat.div.go` or `Nat.modCore.go`, and the helper's equation at `succ fuel`, where `≤` is decided by `Nat.decLe`, which, unfolded once, is checked to make `ite` and `dite` choose by `Nat.ble`: with `Nat.ble x y` replaced by a free boolean, the first branch at `true` and the second at `false` |
| `Nat.gcd`, `Nat.bitwise` | `gcd` computed; `bitwise` stating the next row | a definition that unfolds to `WellFounded.Nat.fix` on the first argument, whose helper is checked to be one step of `Nat.rec` with eager fuel, and whose functional satisfies Lean's equations (`gcd 0 n ≡ n`, `gcd (succ m) n ≡ gcd (n % succ m) (succ m)`; `bitwise`'s three cases, with `Nat.decEq` and `decide` checked by `Nat.beq` as for `div`) |
| `Nat.land`, `Nat.lor`, `Nat.xor` | computed on numerals | `Nat.bitwise g`, with `g`'s truth table checked |
| `Char.ofNat`, `String.ofList` | type and expand string literals as `String.ofList [Char.ofNat c, …]` | definitions of types `Nat → Char` and `List Char → String`, with `List.nil` and `List.cons` at `Char` of the expected types |
| `optParam`, `autoParam`, `outParam`, `semiOutParam` | stripped from the binder types of derived recursors | a definition with one universe parameter `u`, a first argument of type `Sort u`, result `Sort u`, and `annotation α … ≡ α` |

Every equation is checked by definitional equality on free variables, so it holds for every numeral
by induction, and the arithmetic agrees with unfolding everywhere. Where Lean4Lean passes a proof
built from named lemmas (`Nat.lt_succ_self`, the private `_proof_1` of `gcd` and `bitwise`), Diesis
passes a hypothesis of the required type. Proofs are compared by proof irrelevance, so only the type
matters, and no lemma or private name has to be found in the file. An operation must come after the
built-ins its equations are stated with (`Nat.mul` after `Nat.add`, `Nat.div` after `Nat.sub`,
`Nat.ble` and `Bool`, and so on), which is the order Lean's core library declares them in.

Other names appear only in how the equations are stated: `Char`, `String`, `List`, `List.nil`,
`List.cons`, `Not`, `Eq`, `LE.le`, `instLENat`, `Nat.decLe`, `Nat.decEq`, `Bool.decEq`,
`ite`, `dite`, `Decidable.decide`, `Nat.div.go`, `Nat.modCore.go`,
`WellFounded.Nat.fix`. They are not reserved and not trusted. A file may declare them however it
likes, and the checks pin down only what they must reduce to for the equations to hold. A string
literal's type is the `String` that `String.ofList` returns, and a wrong `Char` or `String` only
changes what that type is. The kernel computes nothing else on strings.

Lean 4.38 no longer expands a string literal into its characters. The literal's first field is its
UTF-8 bytes, `ByteArray.mk (Array.mk [UInt8.ofNat b, …])`. This checker keeps the expansion, because
`String.ofList` applied to characters is a string whatever the file declares, while a string made of
bytes needs a proof that they are valid. In Lean's library both are the same string. So that a file with
another `Char.ofNat` or `String.ofList` gets Lean's answer, a build for 4.38 expands a literal only if
the first field of the expansion is definitionally equal to those bytes. The four constants the bytes are
written with have to be declared before `String.ofList`. If they are not, or the bytes differ, the
literal has a type but is equal only to itself. Where Lean would go on with the bytes, the file is
refused. A byte array literal is computed with as the bytes it stands for. Where terms are compared as
written, as in a recursor, it is another term than those bytes written out. A family is refused if a
byte array literal in one of its constructors stands for a term with a nested occurrence of the family.

The rest of the kernel's name-keyed behaviour needs no reservation. `Quot`, `Quot.mk`, `Quot.lift`
and `Quot.ind` are admitted only from a `quot` record, at their canonical types, and `Eq` is
checked when `Quot.lift` is (below). `eagerReduce` only allows arithmetic on open terms, which is
sound once the operations are the built-ins. Nested inductives' auxiliary types are never given
names (section 4), so the `_nested` namespace Lean derives them into is not reserved. The reference
checker (section 6) reads the same admitted names.

**Where this differs from Lean.** Lean 4.36's C++ kernel checks none of this.
`type_checker::infer_lit` returns `Nat` or `String` by name. `reduce_nat` matches `Nat.add` and the
others as constants and computes, `try_string_lit_expansion` matches `String.ofList` by name, and
`consume_type_annotations` strips the four gadgets by name. Only `Eq` is checked, for `Quot`
(`check_eq_type` in `quot.cpp`). Lean4Lean's `docs/divergences.md` records the same:
Lean relies on files importing its own prelude. A file that declares one of these names otherwise,
and therefore does not import Lean's `Init`, is accepted by Lean and rejected by Diesis. A file that
imports `Init` gets Lean's own declarations of the names, since a name is declared once. Those are
admitted, on Lean 4.36's `Init` and every library checked (see the README), two of which were
built with Lean 4.34. The structural equations have been the same since well before Lean 4.29. The
fuel and well-founded shapes of `div`, `mod`, `gcd` and `bitwise` are the same in Lean 4.34 and
4.36, but `Decidable` is not: Lean 4.36 builds a decision as `Decidable.intro b _`, Lean 4.34 as
`isTrue _` or `isFalse _` chosen by `b`, so `Nat.decLe`, `Nat.decEq` and `decide` are built
differently. The conditions are therefore checked by the branch each one takes once the boolean
is known, not by how the decision is built, and both versions' declarations pass (tests
`Lean_s_own_built_ins_are_admitted` and `Lean_4_34_s_own_built_ins_are_admitted`). Other
versions have not been tried.

**Quotients.** `AddQuot` admits `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind` only under those
names, with the expected number of universe parameters, at the four canonical types as Lean writes
them (binder names and annotations aside), and in an order where each constant it is stated in terms
of already exists. All of them require `Eq` to be an inductive type with one universe parameter, the
canonical type, and `Eq.refl` at its canonical type as its only constructor, and none of the four
names to belong to another declaration. `Quot.lift` needs `Eq` to be there. For the others the
question is asked again by `CheckQuotients` when the whole file has been read, as a file may declare
`Eq` later. Without quotients it asks one thing only: up to 4.37 nothing else may be called `Quot.mk`,
`Quot.lift` or `Quot.ind`, as Lean's program then refuses the file. The driver also requires the universe parameters to be called `u` and `v`, as Lean's are.
The reduction rule fires for
`Quot.lift` and `Quot.ind` applied to a `Quot.mk`.

**Caches.** The `Whnf`, `WhnfCore`, inference (checked and unchecked), definitional-equality and
unfolding memos are dictionaries keyed by term id. The unfolding memo, Lean's `m_unfold`, holds a
constant's value with its universe arguments substituted, keyed by the constant term. All are
emptied when the arena is rolled back: at the end of a run of declarations (section 2), which
without runs is the end of each declaration. When the environment grows outside a run the `Whnf`,
`WhnfCore` and definitional-equality memos are emptied; inside a run they are kept, for the reason
given in section 2, and only the "not equal" answers stop answering. Substituting universe levels memoises shared subterms within one
substitution, as Lean's `instantiate_lparams` does, in a table emptied in constant time. A memo that reaches `DefaultCacheEntryLimit` entries is emptied and refilled. This is
deterministic and does not change any answer.

**Interned value kernel (`ValueChecker` and `ValueStore`).** A checker is its own store, by inheritance, so that
no field of either is reached through a second object. Ordinary declarations (`Axiom`,
`Definition`, `Theorem`, `Opaque`) and direct term entry points (`Whnf`, `Infer`, `IsDefEq`, via
`ValueChecker.Direct.cs`) are checked by `ValueChecker` (enabled by default;
`DIESIS_VALUE_CHECKER=0` keeps the term-based `TypeChecker` runnable beside it for
declaration-by-declaration comparison). Inductive families, quotient constants, and built-in
validation continue to run on `TypeChecker` (entering a `_classicDepth` re-entry guard so internal
classic calls stay on the classic path), which shares the environment, arena, level arena, and
derived inductive/structure/recursor metadata with `ValueChecker`. On direct term calls,
`ValueChecker.Direct.cs` assigns separate keys to external free variables, loose bound
variables and entered binders. It disables proof-argument masking
outside declarations (`_proofArgumentsMasked = false`), rejects level metavariables while allowing
free level parameters, invalidates direct sessions on environment/local/epoch/built-in changes and when less is visible than before, and
reads values back into `ExprArena` using a scoped readback binder map. Every dual-kernel test class
is guarded by `ValueKernelClassGuard` (`DualKernelTestBase`), asserting that every value-kernel test
class variant records non-zero `ValueChecker` operations and every classic variant records zero.

**Application prefixes.** While walking from an application to its head,
`InferApp` collects the arguments from right to left in a 32-entry stack
buffer. A checked prefix supplies the function type for just the arguments
already collected. If more than 32 arguments remain, `InferAppLarge`
collects them from the original expression using the same stopping point.

An application that is checked as it is written, without a level
substitution, has a method of its own, `CheckApplication`; `InferAppFrom` has
the others. What the loop over the arguments does not need lies in one
structure on the stack (`KeptWords`), so the compiler leaves the registers to
the loop. The two follow the same rule, and a change to one belongs in the
other too (`Round37Slot281Tests`).

A worker records one bit for each expression id modulo the bit count
when inserting an open checked type. A clear bit rules out a checked
prefix in both the exact and support tables. A set bit only requests
the ordinary lookup, including the substitution, environment, visibility
and universe checks. Inference without checking can also use a separate
table, so it always probes. The walk still stops at a closed prefix
with empty substitution. A full-size store uses 64 KiB for the bits.
Session reset and scratch compaction clear them. Rebuilding a table
within a session preserves the bits for all its entries.

**Comparing argument types.** After checking an argument, the checker
compares its inferred type with the domain in the constant's telescope.
Domains that a plan or a pattern describes are compared with it, part by
part. Any other domain is written out by `EvalRev` over the arguments so
far. Equal values have equal numbers, so the usual comparison is one of
two numbers. If they differ, the ordinary conversion check decides.
Matching such a domain in place first would read the same syntax and
cost more than it saves.

**Reuse in reverse evaluation.** One epoch identifies a constant
application and its universe substitution. During inference its argument
slice grows by appending values, so the slice length identifies a fixed
prefix within that epoch. For an open application or projection,
`EvalRev` first checks epoch, length and expression id. When another
expression occupies the slot for the same slice,
the checker materializes the bindings used by the competing expression
and calls `Eval` with the same substitution. The ordinary open evaluation
table can then remember both sides of a shared graph. This avoids
repeatedly evicting the other child while walking a nested pair.

Outside scratch reduction, the kernel can also reuse an application across calls
when its exact inline support contains at most two registers. The expression,
every referenced value and effective universe substitution must match.
The 65,536 slots share an epoch floor. A store reset sets it to the
current epoch, invalidating older entries without clearing the table.
On wrap, clear the slots and suspend cross-call reuse until the next
store reset clears them again. This also discards entries published by
pre-wrap callers as they return. A hit supplies a value only. It cannot
certify a typing judgment.

**Levels across sessions.** Level lists, universe substitutions and what one
gives under the other have a stamp of their own and stay when a session ends,
since more than half of these substitutions repeat one of an earlier session
on Mathlib. An entry relates ids of levels, of level lists of the terms, of
names and of the store itself, and no value or judgment. It can go wrong only
when such an id is given out again, so the levels are dropped after a rollback
of the main arena, a withdrawal, a failed check or a direct query, and when a
checker is bound to the arenas of another round. A substitution that gives
every parameter itself is the empty one, so both share what was found. Whether
a level is declared is not kept (`Round37Slot286Tests`,
`Round37Slot284SubstitutionTests`).

**Constant evaluation.** A constant expression has no loose term variables.
Its value is its name paired with the result of applying its pending universe
substitution to the level list stored in that expression. The worker-local
`_evalConstSlots` table stores exactly that result, keyed by the full expression
id and substitution id in the current store epoch. When the constant has no
level parameters, substitution is the identity and the second key is zero.
A bucket match alone never suffices. The ordinary evaluator and the let-body
loop use the same lookup. Neither inference nor declaration visibility is
cached here. Checking still requires the constant, verifies the number of
universe arguments and checks declared parameters.

The expression id remains valid while the arena prefix is unchanged, and
the level lists and substitutions are immutable while their stamp stands.
Direct calls and main-arena rollbacks use the session guards below.
Worker forks cache only ids of the parent's syntax, which is in the frozen arena they were forked
from: what the reader loaded and the recursor types and rules the parent's admissions derived.
They retain
disjoint fork level ids; the terms a fork makes itself are the read-back
closed Booleans, which are rolled back at once and never cached. Whether a session may cross a
rollback of its arena is therefore asked of the checker (`TypeChecker.IsFork`) and not of the
check: the checker that admits also checks registered declarations as of their place, between
rounds, on the arena that rolls back, and starts a new session after any rollback but one, its own
of a closed Boolean handed to the old machine, which removes only the terms read back for that
call and moves the epoch the session remembers along with the arena's (`TryWhnfClosedIsConst`)
(`RegisteredCheckSessionTests`).
A scratch-space copy evaluates in its own store. Session reset and scratch
compaction both advance the epoch and clear all entries on wrap. The table
has the same number of buckets as the level-list substitution cache, using
64 KiB in a normal worker instead of the former 96 KiB monomorphic table.
Collisions replace an entry and cost a new evaluation.
`Constant_evaluation_cache_checks_both_keys_and_session_on_a_collision`
checks selected colliding keys and both reset paths.
`Unfolding_a_constant_body_uses_the_current_universe_substitution` fails
if evaluation ignores the incoming substitution even when the keys match.

**Direct local identity.** The session-local table compares both the full unsigned index
and a type key. The index is the caller's free-variable id, a loose de Bruijn index or the
depth of an entered binder. Two bits in the type key distinguish the three namespaces. They
are the two low ones, which the number of a value never has, because the numbers count
in steps of four. So they are available even for a local with an unknown type (id zero). The stored local and its type
memo receive the untagged type. A resize hashes the same pair and keeps only entries in the
active session. Each worker owns its table and readback maps. Session reset invalidates the
table and clears the maps before a local id can be reused. The evaluator handles a free
variable reached through a let body by the same lookup as a free variable at the root.
`Local_keys_keep_the_full_index_type_and_namespace_across_growth` exercises table growth and
the namespace and type distinctions. `Whnf_keeps_free_variable_ids_distinct_across_the_high_bit`
and `Whnf_preserves_a_free_variable_after_zeta_reduction` cover both direct kernels.

Instead of rebuilding syntax terms during beta-reduction, level instantiation, inference, and
definitional equality, `ValueChecker` evaluates syntax in an environment and pending universe
substitution into a session-scoped `ValueStore` of unmanaged `ValNode` values,
support-trimmed `EnvFrame` closures, and canonical locals keyed by `(slot, typeValId)`.
A 32-byte node has the 16-byte key and the 16-byte `ValMemo` (`WhnfCore`, `Whnf`, `Type`,
`DeltaOrDomain`). An address on x86-64 can scale
an index by eight at most, so the number of a value counts the words of eight bytes before
it: 4 for the first, 8 for the second (`ValNodes.Step`). The numbers of the environments (16 bytes)
count in steps of two and those of the closures (32 bytes) in steps of four, for the same reason
(`EnvNodes.Step`, `Closures.Step`), and those of the terms (24 bytes) in steps of three
(`TermNodes.Step`). One number still names one of them, and
all numbers stay below 2^31. Replacing a node clears
the memo. Extending the newest spine in place only appends to the argument pool,
so older nodes keep the same length and contents.
The kernel also remembers intermediate values in weak head reduction. Each nested call
restores its own scratch position on exit, including exceptions. If the buffer
fills, reduction continues without collecting more entries.
Evaluation, weak-head reduction, type inference, and definitional equality all share these same
interned value identities without quoting values back to syntax terms.

**Naming bound locals.** During declaration checking, unrelated binders can
change a variable's depth without changing its type or the work done with it.
For example, in contexts `(x : A)` and `(y : B) (x : A)`, with different
domain ids for A and B, both occurrences of x can use slot zero for A.
`OpenLocal` counts earlier live binders with the exact same domain value id.
Two live locals with the same domain therefore have different slots. Different
domains are already distinguished by the key. The count examines at most 63
earlier binders. Starting at depth 64 the slot is the depth itself, beyond
every slot the count can produce. This bounds the scan for deep telescopes.

A closed check that restarts at depth zero saves its caller's live prefix
and uses the next segment of the domain array. It restores the caller's base
and depth together, including on exceptions. Direct readback relies on absolute
depth, and reductions in separate scratch stores use depth throughout. Those
stores never share live local identities with the declaration being checked.

**Closure graph.** Open evaluation and verification have a common node for the source expression,
captured environment and effective universe substitution. A pushed binding
is interned by its parent and value. A node with a different environment
can be used only after comparing all the free slots of the expression,
including those beyond the inline support mask. Children are implicit in
the source expression. Recursive calls carry node numbers across array growth.

The node's evaluated value and checked type have independent presence flags.
Reduction can discard a malformed argument. Only successful verification
without absent reads can record a checked type. Reuse still requires the
declaration order and universe parameter guards, and propagates the maximum
order to the caller. While a part is verified, the maximum order and the absent
reads of the judgment around it are set aside, and an exception out of the part
does not put them back. So every catch after which the declaration goes on does
it (`ResumeAfterException`). After a comparison that was given up, the maximum
is at least the one before it. After a failed inference it is the latest place
the declaration can see. An absent read anywhere in the declaration counts for
the judgment that goes on. An application that needs an argument's value after
checking it can force the same node directly. Session reset and scratch
compaction invalidate both the binding and closure indices before reusing ids.

**Compiled calls.** There is a second execution path for dependent applications. It
compiles small instructions from the declaration's type as each binder
is reached. Partial applications pay only for binders they consume.
It uses three direct-mapped tables: the links have 4,096 entries, the binders
and the applications 16,384 each. A collision can only cause recomputation.

* A link records the substitution for a checked constant whose type
  begins with a universal quantifier. It requires the same expression,
  session generation and declared parameter set when the head contains
  universe parameters. Only a declaration check in the main store with
  the empty input substitution can use a link. Every hit calls
  `RequireConstant` to check visibility, read state and maximum order.
  Resetting the store advances the generation. Generation wrap clears
  every link before reusing the number.
* A binder instruction holds the domain, the next expression, whether
  the tail needs the argument's value, and the register number for a
  variable domain. Register zero is the most recent argument. Every
  argument is checked, including proofs whose values can be discarded.
  When the parent needs the value of an open application with a constant
  head and every argument was materialized, the checker interns those
  arguments in source order and records the value on its closure. A
  discarded argument disables this shortcut for the entire application.
* A constant applied to bound variables can be represented by its head
  and a word of one-based byte offsets in source order. A zero byte ends
  the list. Longer lists, larger offsets and other argument forms go to
  the ordinary evaluator. The same instruction can build a neutral value
  or compare a domain with an inferred type. Comparison requires the same
  head, universe instance and arity, and each pair of operands must be
  identical or already known definitionally equal. Any missed comparison
  still goes through ordinary evaluation and conversion.

The two syntax tables contain no captured values. A link refers to the
main store's substitution table and cannot be used in a scratch store.
As with graph nodes, a main-arena rollback invalidates the session and
worker forks read the frozen parent syntax.

**Compact values and conversion.** Each value and its memo together occupy
32 bytes, excluding the separate argument and index tables. All ids retain their full width.
The value kind determines the interpretation of the fourth memo word.

| Kind | Meaning of `DeltaOrDomain` |
| --- | --- |
| `Forall`, `ForallLam` | Domain value id, part of the interning key |
| `Lam` | Zero until forced, then domain id plus one, outside the key |
| `NeuConst`, `NeuApp` | Zero for unknown, one for stuck, otherwise unfolded id plus two |
| Other | Unused |

When a checked open application extends a closed constant application,
the checker can resume the binder program for the entire spine. The ordinary
checker verifies the closed prefix first, including its visibility and
level parameters. The program reconstructs the prefix values required
by later binders and checks every suffix argument. This works only with
an empty universe substitution and a spine that fits the existing stack
buffer. A longer prefix leaves the original suffix and fallback intact.
Checking the prefix as a unit preserves sharing even when the result
type no longer mentions some arguments.

Unfolding checks the kind on every step. A definition can unfold to
a product, so checking only the initial kind could turn a domain id
into an unrelated reduct. Scratch compaction copies product domains
recursively, leaves lambda domains to be forced again, and transfers
the stuck marker only for constants and applications. Insertion
initializes the memo even when a reset has recycled the value id.

Conversion keeps both 32-bit value ids in one ordered 64-bit key.
A single table lookup can give a successful comparison, a failure,
a speculative failure or no answer. A positive answer requires the
session stamp. Both failures require the declaration stamp, and a
speculative failure can answer only a speculative check. Eager
reduction ignores failures. A comparison records its answer only
after returning without an absent read. Recursion can replace a
slot, so the caller retains just the key and looks up the slot again
to write the result. Stamp wrap clears the table. The bucket index
uses the high half of a 64-bit product. Only an exact key match can
return an answer, even when the hash is zero.

Applications with identical interned heads and equal arities can
finish by congruence if each pair of arguments is identical or has
a recorded successful comparison. Otherwise a visible inductive
family with the right universe arity and a result known to be a
non-proof can go directly to ordinary argument comparison. Such a
head has no computation rule and the comparison still includes the
fallbacks for stuck terms. Other pairs take the general reduction
path. These rules operate on values during conversion. They never
establish that a source expression has passed type checking.

**Open applications.** When the interned head and argument count
agree, conversion can read both slices of the spine pool directly.
It resolves the visible declaration once and reuses it for the proof
mask and the non-proof test. A rigid family compares from the first
argument. An unfoldable definition tries the last argument first under
the existing speculative deadline. A failed attempt still permits
unfolding, since a definition may discard the differing argument.
The slices are immutable throughout the call, including if nested
comparisons grow the pool. Neither the declaration nor a slice is
retained for the next comparison.

A constant application without a recursor or quotient rule cannot
take a core step. The checker charges the step and checks visibility
before recording that fact. Projections and possible eliminators go
through ordinary reduction. If lazy delta chooses an unfolding, it
passes the resolved declaration into the same unfolding code used by
weak head reduction. Only the single unfolding goes into the delta
memo. The following cheap projection step can leave a different value.

When the chosen definition starts with lambdas, the kernel can evaluate the
body directly on the arguments of the application. This also covers
unfolding during argument type comparison. A closed definition has no
enclosing locals, so bound variable zero denotes the last consumed
argument. The checker uses the current universe instance and starts
a fresh evaluation epoch. A partial call can return a closure. An
overapplied call passes the remaining arguments to the result. If the
lambda prefix exceeds the call decoder's read mask, the ordinary
evaluator handles the whole application. Projection and case reduction
retain their priority, and the complete application still owns its
unfolding memo.

**Open lambda arguments.** In the short constant telescope loop,
an open lambda is checked against the domain in the earlier register
or against the domain evaluated under the arguments supplied so far.
The lambda checker still checks the written domain and body. Its memo
includes the expected type and tracks visibility and universe parameters.
A closed lambda keeps its independently inferred type so callers under
different binders can share the judgment.

When a nondependent arrow ends in a direct reference to an earlier
argument, the matcher reads that register with the index shifted by
one for the arrow binder. A reference to the binder itself, a missing
register or a different value falls back to ordinary conversion.

**Lets.** A `let` in the place of an argument is checked against the
domain, so its body meets the expected type and no type has to be found for
the `let` first. A variable that the body does not use gets no value. A `let`
that is the value of another `let` is remembered like a function, under its
term, environment, substitution and expected type. Without that a chain in
which each `let` names the one before it twice would be checked once for every
path.

A `let` whose variable is a proof is first checked with a local in place of
that proof, as the body of a function is. The proof itself is always checked.
If `b : E` holds for every `h : P`, and `E` does not mention `h`, then `b`
with a proof of `P` for `h` has type `E` too. `E` is evaluated before the
local is opened. A body that has to compute with the proof can fail this way,
so `CheckDeclaration` then checks the whole declaration once more with every
value in place, and that check decides and words the error. Data always keeps
its value. With a fuel limit, a step ceiling or a resource budget the first
check is left out, so that a limit counts one check only
(`Round38Slot297Tests`).

**Comparing function types.** Each side of a comparison can be
a value, a type expression to evaluate, or a lambda whose type is needed.
When two binders are available, compare their domains and open one
local for the bodies that use it. An unused slot still gets the dummy
value. A shared suffix can finish the comparison only in the same mode
with the same expression, universe substitution and values for every
captured variable. If either side stops exposing binders, materialize
the remaining expressions and use ordinary conversion. The loop
charges traversal and restores the caller's depth on every exit.

**Comparing lambda bodies.** After checking the domains and
opening the binders, the checker can compare two application bodies
under the same universe substitution before evaluating them. Shared
syntax requires equal captures. Different variable indices must
resolve to the same actual value. At most one argument per spine
can require another application walk, which keeps the work linear
in the path visited. A failed comparison resumes ordinary evaluation.

When delta reduction selects the admitted `Nat.add` opposite a
successor or a positive literal, the checker can compare the left
operand directly to the predecessor if the right operand reduces to
the literal one. This follows from the checked successor and zero
equations for addition.

**Inductive scans.** Each checker reuses separate workspaces
for nested walks and their occurrence memo. Starting a walk empties
the pending stack and advances a generation, clearing the stamps
before reuse on wrap. Lookups compare the full key, including the
binder depth for uniformity checks.

**Recursor domains and rules.** Closing a recursor type and
its computation rules repeats the same abstraction for the parameters,
motives and minor premises. One family keeps the closed domains from
the first telescope. Reuse stops at the first different free variable
id or domain. Each binder keeps its own name and annotation.

After checking visibility, the major premise and its constructor,
the checker can read a simple rule directly from the derived right-hand
side. The rule must apply a minor premise to the fields in order,
then to recursive calls on fields with the same recursor, universes
and prefix. Every other shape uses ordinary rule evaluation. When
applying the minor premise, an unused binder can skip constructing
its recursive call. A neutral head still receives all remaining
arguments, including any after the major premise. The decoded positions
belong to one checker and are cleared at session reset and environment
invalidation.

**Demand for a single field.** Conversion leaves definitions folded
until the ordinary reduction rules request unfolding. Two shortcuts can
then avoid intermediate values.

* For a visible definition of the form `fun x₀ … xₙ => xᵢ.field`, a fully
  supplied call can build a projection of the argument directly. The
  decoder converts the de Bruijn index to a position in the supplied
  arguments. It retains the syntax id, arity, position, structure and
  field in a session-local table. The current declaration and universe
  arity must pass the usual checks before consulting this table. Any
  trailing arguments apply to the projection in their original order.
* When a full projection needs the value of its target, an applied
  definition may expose a constructor after exactly the supplied lambdas
  and zero or more lets. The visible constructor must belong to the
  requested inductive and have exactly its parameters and fields supplied.
  The checker instantiates the universe substitution, binds the arguments
  and lets in order, and evaluates only the selected field. A bit outside
  the interning key sends a second demand on that application through
  ordinary reduction, which can share the whole record. This bounds the
  extra scan of the constructor spine to one per application in a store.
  A fresh value clears the bit. Cheap projections never enter this path.
* The kernel follows this through every step of a full projection. It unfolds
  definitions and reads projections of projections as ordinary reduction
  would, but never builds a record on the way. A record written inside
  another one stays syntax if only a field of it is wanted. Each value passed
  gets the bit, so a second read reduces it in full and remembers the result.
  Nothing is remembered after a read that met an absent constant.

These rules only change reduction. Definition bodies and all application
arguments still require ordinary verification. The closure graph
tries the most recent entry before searching the full index. A differing
environment still requires exact agreement on all captured values. The
judgment and its visibility and universe checks remain separate from
the evaluated value.

**Compiled calls and cache lifetimes.** The JIT specializes
checking and type inference separately. As a call consumes its argument
expressions in order, it can replace each expression id with a value id in
the same stack slot. Both occupy one 32-bit word. A computed function type
can end the binder program early, so the unread suffix must stay intact.
Sort domains use the current universe substitution. Monomorphic constant
domains require the exact name and empty level list. An unsuccessful
comparison still goes to conversion.

The four tables of decoded binders, applications, calls and projections
hold only syntax. At store reset the checker keeps them if the arena
object and its rollback epoch are unchanged. Workers that continue a
session across forks read only frozen parent syntax. Links containing
substitutions still expire with the store generation.

Four more caches refer to live store ids and expire **on every store
reset**, even when decoded syntax survives.

* Evaluation of an open application in argument registers can reuse a
  result from another call for the same expression, effective universe
  substitution and all captured values. Only one or two exact inline
  support bits qualify. Scratch evaluation cannot supply a reusable key.
  This answers a value query only.
* A closure is keyed by the shape of its term and the values it captures.
  Two loaded terms have one shape if they are equal up to an
  order-preserving renaming of their loose variables, through binders too.
  A checked term under extra binders, whose variable indices differ, then
  finds the earlier closure and takes over its type, maximum declaration
  order and parameter set. The usual visibility and universe guards apply
  before reuse. Terms that depend on a universe substitution keep their
  exact key.
* The function a chain of projections ends at is remembered by the record,
  the field and the structure, without the arguments behind it.
  `hMul (instHMul inst) a b` then asks once for all `a` and `b`. The entry
  says how many arguments the end needs, and gives no answer to a shorter
  application. A wrapper `fun x y => op x y` on the way is dropped only when
  it hands its arguments on in order and the exact variable mask says that
  `op` reads none of them. A search that met an absent constant is not
  remembered, and a scratch store neither reads nor writes the table
  (`Round35ChainEndTests`).
* The head of a flat argument type is compared as one value. The id kept for
  the head term and the substitution was stored after name and levels had been
  compared in full, and one name with one list of levels has one id
  (`Round37Slot282Tests`).
* A function made under the registers of a running plan is remembered by the
  representative of its term, at most four captured values and the universe
  substitution. Scratch stores do not use this table either
  (`Round35Slot263Tests`).
* An application evaluated under registers is remembered by the representative
  of its term, up to twelve captured values and the universe substitution. The
  key is written before the evaluation, with a mark in place of the value. The
  value is entered only while the entry still holds the mark of that request, so
  a part that took the place keeps its own value, and after an exception only a
  mark is left (`Round38Slot294Tests`).

All of these compare the whole key. A hash or a place in a table only says
where to look.

**Shapes.** Each application, projection, function and function type gets the
id of a representative. Its description lists the parts as pairs: the
representative of the part, and the ranks of the variables it reads within
the variables of the whole term. A binder adds one bit for its own variable.
An application is described as one row for its whole spine. Kind, fields
and binder info belong to the description. The name written at a binder does not, as it is
no part of a term's identity either: no rule reads it. A hash gives the slot
where the search starts, and a match compares every word of the row. The
table never drops a description on its own. It is emptied together with the
memo of representatives when the pool starts over, so terms of one shape keep
one representative until then. The pool ends before the table can fill up.

This needs exact variable sets. A term with more than 31 captures represents
itself. So does a part past 96 levels or 1,024 visits. Such a term is shared
less, never wrongly. A term that reaches past index 63 is described from sets
of several words, and gets the names of its nearer copies. Its set does not fit
the memo, so each request takes it from the table of wide sets. Shapes speak only
of loaded terms, so they survive a store reset and end when the loaded array
is replaced or released. If the pool of descriptions starts over in the
middle of a description, the tables are marked as used again, because that
description goes on to fill them.

The reader names nearly all terms of a large file, see *Names of loaded terms*. Any other
term is described when it is asked for. Its parts are then all described in the
same way, also those that the reader has named, because a part and its copy
further out would otherwise get names from two sources. The first member of a
class enters under the name the reader gave it, if it has one.

A function value whose term is a copy of its representative is built from the
representative, over a frame that gives each of its variables the value the
copy reads in the same place. Equal functions written at different depths
then have one value id. The evaluator reads those values straight from the
environment or the registers, without building a frame for the copy first.
The representative may read up to the 64th variable, and then has a frame of the
wide layout. One that reads further is not used, and the copy stays itself.
Scratch stores do not share functions this way.

**Judgments under other variables.** An application that was checked under some variables is not
checked again when it returns with the variables renamed (`ValueChecker.Renamed.cs`). One entry for
each term remembers the last closure of it that passed. The captured values of both are compared pair
by pair: equal, or two variables of one type, one for one, and nothing that stays may name a renamed
variable. A search that takes too long refuses. The rule needs terms and constants without free
variables, which every way for a declaration into the kernel refuses. It is
[proved in Lean](../proofs/reuse/README.md), in a model that leaves out evaluation and the code itself.

**Judgments under another list of universe names.** A judgment records the
declaration's list of universe parameters. It depends on that list only
through the proof that every parameter written in the term is declared. Under
another list the checker repeats that proof alone: it visits each subterm
that mentions a parameter and looks for the name in the current list. The
answer is yes only if every name is found. A walk past 512 steps, 64 pending
terms or 16 nested levels answers no, and the term is checked in full. This
covers closures, staged and closed terms, and functions checked against a
type, always without a universe substitution.

The value interner uses CRC32C to choose buckets. For two-word
keys the store rotates the first word by 16 bits before combining it
with the second. Every hit still requires the complete key. The value,
canonical local, frame, level list, substitution and closed evaluation
tables grow at half occupancy while another doubling fits. Sessions
with the default cache size have four times as many slots for conversion,
constants and universe substitutions as before. Smaller scratch stores
keep their existing cache sizes.

An application that reads universe parameters is seldom asked for twice. The kernel
keeps its value in a table of 32,768 entries instead of making a closure. A hit
needs the same term, environment, substitution and generation of the store.
An entry made by the running declaration is never replaced. A term that finds
its place taken by one becomes a closure, so no declaration evaluates such a
term twice. Scratch stores do not use the table.

One bit per term says that the term may have been checked before, and spares
a lookup when it is clear. Terms share bits, so a set bit only asks for the
lookup with the full key. The filter grows with the loaded array and copies
its old bits into every part, so no mark is lost. Only a new session clears
it, so its largest size follows the session: 8 MB in a store with room for a
long session, 256 KB in any other. For the same reason a checker of a file
with more than 2^20 terms has larger tables for decoded matches, record
functions, field reads, projection chains and lambdas in tails. Their entries
carry the full key, so the size changes how often a result is found, never
which result.

The value of a loaded application under its captured values is kept by the name of its shape. The
table is asked first, and only a term it does not take is remembered for the call. Another term can
take a place in the table, and then a part that a term shares is evaluated once more. So a
declaration makes at most 2^24 entries. After that its terms are remembered for the call too, where
nothing is lost, and the work for shared parts can not multiply without end.

An open application evaluated often enough gets a compiled plan, held in a
table with one slot per low 16 bits of the expression id. The slot counts
misses up to zero and then holds the plan's number. Compilation can throw at
the stack limit, and a comparison tried early catches that and goes on. The
slot is therefore marked as refused before compilation starts, so that an
interrupted one never counts on into the number of an unrelated plan. A
compiled plan keeps its slot when another expression maps to it. The compiler
reserves room for its operations first and publishes them only when it is
done. A plan has at most 127 operations, because a slot is named by one byte:
128 to 255 are the registers and 127 stands for no slot. A term with a variable that has no register is never given to a plan. It
is read by its parts, which reports the missing variable. A plan also applies a
function that is itself one of the bindings, with the same steps as elsewhere.

Growing an append-only pool copies the live
prefix and leaves the tail uninitialized. Each insertion writes its
whole slot, including the memo for a newly allocated value. Tables that
read empty slots for lookup still require initialization.

For a closed Boolean application, the kernel uses ordinary value reduction, also
when it is headed by `Decidable.decide`. Until round 35 those calls kept the
older evaluator. A comparison under an early deadline still does. Either way the
result must reduce to the requested Boolean (`Round35DecisionTests`).

**Reducing at once.** When one side of a comparison has nothing to unfold,
the other is normally unfolded a step at a time and compared after each. The kernel
reduces it in one go if the finished side is a sort, a function type, a
function, an inductive type or a constructor, since such a side can only be
met at the end. Constructors of `Nat` are left out: full reduction looks for a
literal below every successor, so `x + 2^64` would take 2^64 steps
(`Round35FullReductionTests`, `Round33Slot253NatOffsetTests`).

**Lookups kept for a session.** A definition that chooses by cases is compiled
to a tree. A node of it remembers its recursor and each branch its constructor,
once they were found and compared with what the tree was made for. They hold only
under the current stamp. The stamp advances when a session starts and for every
direct question, when names are withdrawn, and when constants that nobody has
checked are no longer to be read. Within a session a constant that was visible
stays so. Only a success is kept. A later use counts the same steps.

**Counting steps.** A step that only walks syntax adds one to the traversal
count and does not compare it with `MaxTraverseStepsPerDeclaration`. The
comparison comes at every step that burns fuel, in everything that applies a
function, and once more before a check reports success. The count never falls
within a check, so no check over its ceiling is accepted. It can run a few
steps further before it stops (`Round35ArgumentStepTests`).

The kernel gives opaque inductives, constructors and recursors height zero.
This can lower the computed height of a definition referring to them
when the caller omits a height. Explicit export heights still apply.

**Applications of constants.** The expression arena derives each application's
head from its function when it builds the node. If that head is a constant,
evaluation produces a neutral constant even for a definition. Unfolding is a
separate operation. All arguments are therefore evaluated, from left to right,
and the result goes through the same application interner. For one to three
arguments the evaluator reads them directly. For longer spines it collects
expression ids backwards and overwrites them with values forwards. When the
stack buffer fills, the general evaluator takes over before any head or
argument traversal is charged. Other heads retain the general rules, including
discarding unused lambda arguments. Inference still checks those arguments.

An application is open if its head or any argument is open. The interner
computes that flag only on insertion, stopping at the first open value.
A hit requires the same head, length and ordered argument ids, even after
a hash collision. Each id's open flag is fixed for its lifetime, so the
stored flag applies to the new request too. Each worker owns its store.
Both session reset and scratch compaction clear the interning table before
reusing ids.

**Excluding proofs.** For a local with a nondependent function type, the
classifier follows successive codomains to the terminal type. Each codomain
was allocated before its function node, so the walk terminates. For a
constant it traverses the full telescope and caches the arity as an integer,
with −1 for an inconclusive result. The maximum arity is bounded by the
number of expression nodes. Neither walk requires an independent depth
limit. An inconclusive result leaves the ordinary proof check in place.

**Looking up bound variables.** The parent and value of a pushed binding
are immutable until the store resets. The kernel records the first child id on
each parent, including the empty environment and dense or sparse frames.
An equal value reuses this child. Other children use the binding index
keyed by parent and value. Allocating a child can resize the node array,
so the store writes through the current array after allocation.

The kernel caches reads from pushes for small de Bruijn indices. A given
environment maps each eligible index to a different slot. Comparing
the stored environment id therefore checks the full key. A failed
lookup cannot populate a slot. Session reset and scratch compaction
clear these reads before reusing ids, even when every parent has
only one child and the sibling index is empty. Each new node starts
with an empty child link.

Required reads from pushes at indices of 1,024 or more use the deep
lookup table. A hit
requires the same environment, index and store epoch. Session reset
and scratch compaction advance the epoch and clear the table on wrap.

**Interning and reset.** Environment nodes occupy 16 bytes. Values and environment nodes keep their
payloads. The hash lives in the probe table alone. Substitutions and level
lists also dispense with their redundant hash copies. A value slot contains
a 32-bit hash and a 32-bit id. Zero is the dummy value, reserved at
initialization and never interned. A matching hash still requires the same
complete key comparison, including every argument for an application.
Growth reinserts every occupied slot without changing ids. Within a store
only its owning worker writes or reads these arrays.

Both session reset and scratch compaction clear a nonempty value table
before any ids can be reused. Each insertion increments the table count,
and only a reset zeros it. Clearing now takes time proportional to the slot
array length. The remaining epoch-stamped tables retain their separate
invalidation on reset and wrap. In
`Value_slots_forget_all_ids_when_the_store_is_reused`, removing either
clear returns a stale id after growth and leaves the new store's count
short by one.

*Why no cached value or verdict can be stale, wrongly shared, or unsound:*

1. **Monotonic session continuation, rollback and withdrawal tracking.** A `ValueStore` session
   continues across consecutive declarations only when the place of the next one in the file is
   later than all before it in the session (or the last round may go back, next item), the validated built-in
   bitmask is identical (`BuiltinsMaskAsOf` checks `_validatedAt[b] != int.MaxValue && _validatedAt[b] <= order`),
   `_env.Withdrawals` is unchanged, the main arena's rollback epoch `_a.Epoch` is unchanged, the
   prior declaration succeeded with no absent-constant lookup (`!_absentMet`), and the values
   and the closures of the session are both fewer than `SessionValueBudget` (`IsFull`). Any
   failure, budget stop, withdrawal, inductive admission, built-in validation, arena rollback, or
   non-monotonic order resets the session via `ResetSession`,
   invalidating every interned value and memo table.

   So no kept answer says which constants it has read. The session itself notes the end of what it
   can have found, and goes on, for a declaration as for a direct question, only if the next one
   sees all of that (`SeesWhatWasSeen` in `Places.cs`). `Reuse.kept_in_order` and `Reuse.kept_any_place` in
   [`proofs/reuse`](../proofs/reuse) prove for a model that an answer then stands. That the conditions in the
   code are those of the model is read and tested, not proved. With `-p:DiesisPlaces=true` the
   kernel notes the latest constant with every answer, as up to version 1.7, and compares it at each
   reuse. The tests of a kernel built so fail when a check would have been given an answer it
   may not see. Where a session goes back (next item) the noted place is only a bound, as a list of arguments
   has one place for all of them; there the answer is found once more and compared. That build is for tests only: it is slower and gives the same verdicts.

   In the last round of a large file a session may also go on with a
   declaration from an earlier place (`AnyPlace`). Nothing kept says what it has read, so this
   needs a proof: before the round `TypeChecker.NamesOnlyEarlierConstants` goes over the terms and
   says yes only if every registered declaration comes after every constant that any term up to its
   own last one names. The parts of a term have lower ids, so this covers its type and its value,
   and by the same check, or by their full admission, all that those constants lead to. What a
   session knows about the terms of a declaration then rests only on constants which that
   declaration may see. A fork asks the checker it comes from whether that was found, and for as many
   declarations as are registered now; the caller's word is not enough. A literal names nothing, but its constants are trusted built-ins, and
   another set of those ends the session. If the answer is no, a session never goes back. Without
   the proof two theorems could each be used to check the other (`Round37Slot285Tests`).
2. **Declaration visibility, dense-table gating, and unbounded universe-parameter sets.** Every
   reference to a constant or projection structure goes through `FindConstant`/`RequireConstant`
   (raising the exact `"Unknown constant #..."` error before projection-target checking). Every
   dense `NameId`-indexed metadata table shared with `TypeChecker` (`_ctorDense`, `_recDense`,
   `_structDense`, quotient constants, and `ValueChecker`'s fixed direct-mapped `_notProofSlots` /
   `_proofArgMaskSlots`) is explicitly visibility-gated through `FindConstant` before returning an
   entry (`FindVisibleConstructor`, `FindVisibleRecursor`, `TryVisibleStructureConstructor`,
   `TryVisibleEtaStructureConstructor`, `VisibleQuotPositions`, `IsVisibleQuotMk`,
   `ProofArgumentMaskOf`, `ConstStaticallyNotProof`), so a declaration checked on a worker fork can
   never read metadata from a later constant. Every checked-mode expression memo (closed
   `_checkedExprSlots`, exact growable open `_inferCheckOpenExactSlots`, support-agreeing open
   `_inferCheckOpenSupSlots`, and `_lamCheckSlots`) records `UParamSetId`
   (interned in an unbounded `Dictionary<UParamSetKey, uint>` with no fixed set-count cap). A
   lookup hits only when `UParamSetIsSubset(cached, current)` holds. Unchecked-mode memos (`_inferOnlySlots`, `_inferOnlyOpenSlots`, `_inferOnlyOpenSupSlots`)
   are stored in separate tables and never answer checked-mode queries.
3. **Support-agreeing open-environment sharing, wide binders, and sparse frames.** Tier-2 open
   caches (`_evalOpenSlots`, `_inferCheckOpenSupSlots`, `_inferOnlyOpenSupSlots`) reuse a result
   computed under environment `envB` for `envA` only when `EnvsAgreeOnSupport(envA, envB, supportMask)`
   (or, for expressions with `LooseBVars > 31` where `SupportWideBit` is set, lazy
   `EnvsAgreeOnWideSupport(envA, envB, GetWideSupport(expr))` on a Tier-2 hit) proves that every
   loose de Bruijn variable used by the expression maps to the exact same `ValId` in both
   environments. Checking wide-support agreement lazily on hits avoids eager `TrimEnvWide`
   allocations on every open-expression memo probe, while `TrimEnvWide` is still used when building
   closure environments (`Lam`/`Forall`) and `ValueStore.EnvFrameSparse` (`EnvNode.SparseBit`)
   stores sorted `(index, valId)` pairs whenever fewer than half of a trimmed frame's slots are
   live. Growable exact open tables (`_evalOpenExactSlots`, `_inferCheckOpenExactSlots`) rehash at
   70% load factor. In `IsDefEqLam`, multi-binder lambda telescopes are peeled directly against their
   syntax and environments without allocating intermediate `Lam` closures per binder, checking
   binder domain agreement (`EnvsAgreeOnExprSupport` and universe-substitution equality) before
   skipping domain comparison.
4. **Negative equality and eager-reduce isolation.** Argument-comparison failures
   (`_argFailSlots`) are stamped with `_declEpoch` (bumped on every declaration and cleared on
   wrap) and answer in their declaration only. A failed comparison (`_defEqNegSlots`) answers to the end of its session, and
   no refusal rests on one of an earlier declaration, or on what was stored because of it (see
   "A failure of an earlier declaration"). A completed failure under an early-argument deadline carries `SpeculativeOnly`. Ordinary conversion
   ignores that entry even when both value ids match. An interrupted comparison writes no
   result for its own pair. Eager mode bypasses the negative equality table entirely.
   An absent-constant read or a `Lam` on either side prevents a negative equality write.
5. **Conservative static non-proof classification and Prop-major recursors.** `StaticallyNotProof`
   skips proof-irrelevance type checks only for `Sort` terms (of any universe including `Prop`,
   since a proposition has type `Sort 1` and is never a proof), fully applied
   `ConstantKind.Inductive` families whose declared type ends in `Sort (Succ _)` (excluding
   `Definition`s that could unfold to `Prop`), and `NeuLocal`s whose type value is statically
   not `Prop`. `SameDefinitionApplied` before `WhnfCore` skips proof arguments via
   `ProofArgumentMask` for definitions, projections, and recursors *except* recursors whose
   `MajorPosition` is marked as a proof argument (such as `And.rec`), preserving official Lean's
   rejection of Prop-major structure eta (`corner-cases/eta-struct-major-and`).
6. **Withdrawal and environment invalidation.** `TypeChecker.Withdraw` calls
   `_valueChecker?.InvalidateEnvironmentCaches()`, bumping `_envCacheEpoch` (invalidating
   `_notProofSlots` and `_proofArgMaskSlots` in O(1)) and marking the value session dirty so no
   withdrawn constant or inductive metadata survives; cross-round worker forks also observe
   `_env.Withdrawals != _lastWithdrawals` in `PrepareSession`.
7. **Closed ground reduction: syntactic Krivine dispatch for closed `Bool` comparisons and 2-space
   scratch compaction for general closed reductions.** Two mechanisms keep closed reductions bounded
   in memory without ever depending on session store fill, `SessionValueBudget`, thread count, or
   declaration order:
   - *Syntactic closed-`Bool` Krivine dispatch (`TryDefEqClosedBool` → `TypeChecker.TryWhnfClosedIsConst`).*
     When validated `Bool` built-ins are active (`_nat is not null`) and `IsDefEqBody` compares a
     closed term against `Bool.true` or `Bool.false` (either orientation), `TryDefEqClosedBool`
     first handles 0-step syntactic identity/inequality (`Bool.true` vs `Bool.false`), cached WHNF,
     and 1-step native `Nat` predicates (`TryReduceNatOp`). A non-speculative call
     with at least two arguments can reuse ordinary value reduction when its final argument
     is a fully applied visible constructor with fields and no inductive parameters.
     This shape is common when checking a proposed arithmetic result. Reduction has to
     produce the requested Boolean constructor. The shape alone proves nothing.
     Other calls continue on the call-by-name Krivine closure stack
     (`TypeChecker.TryWhnfClosedIsConst`). This is a
     principled evaluation-strategy split: a call-by-value interned `ValueStore` eagerly evaluates
     discarded proof/type/instance arguments (such as `Nat.mod_lt` inside `Fin.mk` in
     `magma-list-deep-n36`) and appends every ephemeral spine to permanent arrays, whereas the
     call-by-name closure stack leaves unused arguments unevaluated and reclaims intermediate frames
     in O(1) stack rollback. This rule leaves speculative comparisons on the original
     evaluator. Neither path chooses based on store size or thread count. Soundness is preserved because
     validated `Bool` is a 2-constructor `Type 0` inductive (so `t = Bool.true`/`Bool.false` iff
     `Whnf(t)` is that constructor), `TryWhnfClosedIsConst` increments `_classicDepth`, preserves
     `_visibleBelow` (parallel visibility), synchronizes `_fuel`/`_fuelBurned`/`_traverseSteps`/
     `ResourceBudget`, discards the classic term memos on exit, and rolls `ExprArena` back to its mark so
     no scratch `ExprId` survives. The classic local context is not part of what is discarded.
     The call is made in the middle of work that holds terms over the variables already in it:
     `RuleMatches` then opened a stated recursor rule's binders one by one, compared each binder
     type through `IsDefEq`, and compared the bodies as terms over the variables opened
     so far. (It compares whole terms now and opens nothing.) Emptying the context there gave the
     next binder the id of an earlier one, and a
     rule naming the wrong variable matched (found by review, 15 December 2026). The call now
     takes back only the variables it entered itself (`RestoreLocalContext`), whose types are
     among the terms rolled back, and `RecursorRuleLocalContextTests` fails under either fault:
     the context emptied, or the call's own variables left in it. A session of direct calls
     also ends when the local context it was made under has been emptied
     (`TypeChecker.LocalContextGeneration`), since a term over a free variable keeps its id
     when the variable's id is given to another variable. `ValueCheckerTests.Closed_bool_true_reflection_rolls_back_scratch_and_honors_ceilings`
     exercises both paths (`UseClosedBoolMachine = true` and `false`) on acceptances, rejections,
     stuck axioms, ceilings, and transitive parallel visibility.
     A cached weak-head normal form must still be the requested constructor.
     `A_cached_closed_boolean_must_match_the_requested_constructor` checks the
     domain of an identity lambda against a predicate of one constructor,
     then checks the body against the predicate of the other constructor
     in the same declaration. Returning true on any cached normal form
     accepts this invalid implication in both directions.
   - *In-kernel 2-space copying scratch compaction (`ReduceClosedInScratch`).* For general closed
     weak-head reductions in `Whnf` or `WhnfCore` (and when `UseClosedBoolMachine = false`), once
     a closed reduction exceeds `ClosedScratchSwitchSteps` (8,192 steps at depth zero,
     1,024 in other builds,
     depth-scaled `32,768 << min((d - 1) * 2, 8)` when nested), `ReduceClosedInScratch` copies the
     closed root into a pooled pair of compact scratch `ValueStore` spaces, takes the contents of one in
     exchange for its own (`Exchange`, every field, given back at the end and after an error), and runs the exact same
     reduction loop (`includeDelta` matching `Whnf` vs `WhnfCore`). Whenever the active scratch
     space reaches `compactAtVal = max(131,072, max(ValueCount, EnvCount) * 4)` or
     `compactAtPool = max(262,144, max(SpinePoolCount, EnvPoolCount) * 4)`, `CopyClosedValue`
     copies the live root into the partner scratch space (collapsing sub-values to their cached
     WHNF when `followWhnf` matches `includeDelta`, except the head of an application, which is
     copied as it is: an application is built without reducing it, and no rule reduces one whose
     head is a function, so a head replaced by the function it had been unfolded to left a redex
     that was remembered as a normal form, and a valid theorem was refused or not according to
     what the session had unfolded before (`ClosedScratchReductionTests`); translating level lists via
     `CopyLevelListBetween` and closure substitutions via `CopySubBetween`, and preserving
     `Whnf`/`WhnfCore` memos only on self-fixed nodes) and reclaims dead intermediates
     via `ResetForCompaction()`. Pooled scratch stores reuse the backing arrays within
     a declaration (avoiding LOH churn and mid-declaration `GC.Collect` pauses) and are released in
     `CheckDeclaration`'s `finally`; exiting `ReduceClosedInScratch` bumps `_scratchGen` so
     ancestor `Whnf` frames reset their local switch counter instead of cascading into empty
     scratch stores. A scratch store numbers its locals from zero, and none of its locals
     stands for a caller's variable, so a local met while reading back inside one is a binder
     the readback entered; the maps from the session store's local ids to a direct call's free
     and loose variables are not asked there
     (`A_function_read_back_in_a_scratch_store_keeps_its_bound_variable`). That no scratch
     local stands for a caller's variable rests on what counts as closed: a function or a
     function type is open when the environment it captured is, and also when its term names
     a free variable or a metavariable (`ValueStore.MkLam`, `MkForall`, `MkForallLam`), since
     its body becomes a value over that variable when it is applied. Before 15 December 2026
     only the environment was asked, a count-down whose step named a free variable moved into
     a scratch store, and the direct call ended in an internal error or recorded a scratch
     local's number as the variable's among the session's own
     (`A_function_over_a_free_variable_is_not_reduced_as_a_closed_term`).
     `EvalExternalFVar` refuses to make a local in a scratch store. A constant cannot bring a
     variable in by being unfolded there, since no declaration that names one is admitted or
     registered (**Admission** above).
8. **Cache sizing, buffer sizing, ceilings, and capacity bounds.** Fixed direct-mapped caches in
   `ValueStore` (~2.7 MiB/worker: `_evalOpenSlots`, `_checkedExprSlots`, `_inferOnlySlots`,
   `_inferCheckOpenSupSlots`, `_inferOnlyOpenSlots`, `_inferOnlyOpenSupSlots`, `_lamCheckSlots`,
   `_defEqPosSlots`, `_defEqNegSlots`, `_argFailSlots`, `_instForallSlots`, `_constValSlots`,
   `_constTypeSlots`, `_subFastSlots`, `_recRuleSlots`, `_lvlSubstSlots`, `_lvlListSubstSlots`,
   `_evalConstSlots`, `_identLevelListSlots`, `_envPushSlots`) and `ValueChecker` (~112 KiB/worker:
   `_notProofSlots`, `_proofArgMaskSlots`) are pure bounded caches whose eviction only costs time
   and never alters a verdict (`ValueCheckerTests.Overflowing_session_budget_uparam_table_and_direct_mapped_caches_preserves_verdicts`).
   `SessionValueBudget` is derived from `RunTerms / 8` on one thread and `ForkRunTerms / 8` on
   worker forks. By default each value worker can retain the same number of values as a
   sequential checker. The shared input stays in one arena. Growable `ValueStore` pools start
   below the 85 KiB LOH threshold, trim independently back to SOH sizes after spikes (triggering
   one-shot LOH compaction immediately in `ResetSession` when a declaration spike releases 32 MiB
   or more of large arrays, or on the next natural Gen2 GC otherwise), and trim eagerly on budget
   overrun and in `FinishFork`. Genuine ceilings (`FuelPerDeclaration`,
   `MaxTraverseStepsPerDeclaration`) and table capacities (`ValueStore`, `ExprArena`, `LevelArena`
   including the `ForkBit`-split id space) always decline cleanly with `BudgetExceededException`
   (never as invalid and never crashing).

*What emptying does to a table.* A memo is emptied where it stands when that is cheap enough and
replaced by an empty one when it is not; either way it holds nothing afterwards, and no answer
depends on a capacity. Clearing a dictionary zeroes its whole bucket array, so a table one huge
declaration grew must not be cleared for every small declaration after it; but a table replaced
at the end of every run of declarations is regrown by the next run, doubling by doubling, and
that was most of what checking allocated (6.5 GB of large arrays over Mathlib, of which a
gigabyte or more was garbage waiting for a full collection at any moment). So the cost is
counted (`TypeChecker.MayClearInPlace`): each entry emptied out of any of a checker's memos pays
for sixteen bucket slots cleared; a table of more than 16,384 slots (131,072 in a worker that
checks in runs) is cleared in place while that account covers it and replaced when it does not;
a smaller one is always cleared in place, and an empty one is left alone. The slots cleared in
large tables are thus never more than sixteen for each entry the memos have held. The tables
emptied by stamp (`TraversalMemo`: universe substitution, the visited subterms of the
universe-parameter check, the constants a term names) cost nothing to empty, and what is
weighed for them is the use of a table that is too large: a period, between two of its owner's
boundaries, that filled a thirty-second of the slots needed the table; the entries recorded in
other periods are counted, and when they come to as many as the table has slots it is replaced
by the smallest (`TraversalMemo.EmptyAndTrim`).

## 4. Inductive types

`AddInductiveFamily` takes the declared types with their constructors and the names to give the
recursors. The rules follow `inductive.cpp` of Lean 4.36, and each one is tested against it in
`InductiveConformanceTests`, for being too strict as well as too lax. It checks:

- the family's names are new, and universe parameters are declared, distinct and shared;
- every occurrence of a type being declared, in a constructor type as written, is applied to the
  family's parameters (as bound variables, in place) and to exactly its universe parameters
  (`check_uniform_ind_occs`). An occurrence applied to more arguments is searched inside. This runs
  first, on the terms as written, because the later checks reduce fields and can erase an
  occurrence;
- each type is a type. The first type's parameters are written out. After them, each type is put
  in weak head normal form before and after every binder, must have exactly the stated number of
  indices that way, and must then be a sort (`check_inductive_types`). So indices and the universe
  may sit behind definitions, as in Mathlib's `Presieve.ofArrows ... : Presieve X`;
- every later type's parameters, read the same way, are definitionally equal to the first type's;
  every constructor starts with the first type's parameters as written;
- each constructor, read as written, ends in its own type applied to the parameters themselves,
  with indices that do not mention the family;
- each field's universe is at most the family's, unless the family is in `Prop`;
- strict positivity requires that the family occur in no binder domain of a reduced field
  type. Where it occurs in the conclusion, it must be a member applied to the parameters
  with indices that do not mention the family;
- all members of a mutual or nested family live in one universe.

The kernel checks whether a constructor field or an opened codomain mentions a family member
before reducing it for positivity. Unfolding an earlier declaration cannot introduce
these fresh names. A field with a mention still goes through reduction and the usual
positivity checks, even if reduction subsequently erases the mention. This leaves the
separate syntactic tests for uniformity and structure eta unchanged.

The occurrence memo records a Boolean for each expression id visited.
It belongs to one checker and one dictionary of family names. During
admission the dictionary can grow, and an existing member is never
removed or replaced. A different dictionary, a different member count
or an arena rollback invalidates the memo. This keeps a reused expression
id from inheriting the answer for an earlier term or family.

The loader notes the first node that names each constant. A loaded term is
newer than its subterms, so no loaded term older than that node mentions the
constant, and the searches for a family stop there. The table is written only
while a file is loaded into an empty arena. A rollback that could remove a
loaded term drops it, and the searches then visit everything again.

**Nested occurrences.** When a constructor mentions the family inside the parameters of an existing
inductive `J`, the application `J As` becomes an extra member of the family whose constructors are
`J`'s at those parameters. Occurrences are collected by walking each constructor type outside in and
left to right. An occurrence is taken whole. When `J` was declared together with other types, all of
them are added in their declared order. The search continues into the new members' constructors.
This is intended to reproduce the order of Lean's auxiliary types. The parameters of a nested
occurrence may not mention the constructor's own fields. No auxiliary type enters the environment:
the member is `J As` itself.

Lean checks the constructors after it has put the auxiliary types in place of the occurrences, so
inside the family a field of type `J As` is not known to be a `J As`. Diesis makes the same check
(`CheckOpaqueOccurrences`). In every constructor of the enlarged family, the containers' included,
it replaces each occurrence as written by a local variable, whose type is that of `J As`. The
constructor must still be well typed, every field strictly positive and the conclusion the member
it belongs to. A constructor can therefore pass such a field on as a value of its own type, but
cannot project from it, eliminate it or give it to a function that takes a `J As`, not even where
reduction would discard the result. An occurrence that appears only by reduction is refused, even
where the same `J As` is also written out. The indices of an occurrence are left as they are, as in
Lean. This comes after the checks on the constructors as declared, which still decide what the
recursors are. It runs only for a family with nested occurrences and adds nothing to the
environment.

**Elimination.** A family eliminates into every universe when its level is nonzero under every
assignment, judged structurally (`succ`; `max` with such a side; `imax` with such a right side). A
single inductive that may be a proposition also does so when it is a subsingleton: no constructor,
or one constructor whose every field is a proof or is itself one of the indices of the conclusion.
Mutual and nested families never get subsingleton elimination.

**Rule flags.** A format 3.2 export states five choices for each type, and the 4.38.0-rc1 profile
checks them (`ValidateFeatures`). An auxiliary member of a nested family is impredicative and
eliminates as the declared types do. It takes K from its container, and is then refused, because no
family of several types has K. It has no projections and no eta of its own. The container keeps
those of its own declaration, which was checked for them at every parameter. So an impredicative
proposition may be nested in a structure such as `And`. It still has no projections itself, and
every recursor of its family eliminates into `Prop` only.

**Admission.** The type formers are admitted before the constructors are checked, because the
constructor types mention them. The constructors are admitted together after all are checked, so no
constructor type can mention a constructor (`declare_constructors`). A declaration is admitted all
or nothing: what the kernel admits while checking it is withdrawn, with everything recorded about
it, when a later check fails. `OpenAdmission` extends that to a caller's own checks; the driver uses
it. Everything admitted while an admission is open goes with it when it is not kept: a
definition, theorem, opaque constant or axiom too, whether checked or taken from a manifest,
since it was checked against what the admission had admitted and may name it. Until
15 December 2026 only the constants of inductive declarations went, and a theorem proved inside
an admission by a constructor that was then withdrawn stayed behind as checked (found by review;
`OpenAdmissionTests`; the driver admits only the family inside its admissions). While an
admission is open nothing is registered for a later check and no quotient constant is admitted.
Withdrawal empties the memo tables, those kept from one declaration to the next included, and
the record of which terms the walk for what an admission reads has been over (section 11). It is
the only removal from the environment, and it happens only while one thread uses the checker: the
environment is frozen while several check (section 11).

An environment that has several checkers does nothing but grow. A checker that withdraws a constant
empties its own tables, but another one may have kept a type of that constant, or a theorem that names it.
So no admission can be opened when a second checker was made, and no second checker can be made while an
admission is open (`WithdrawnTypesTests`). An inductive declaration opens one, so it needs an environment
with one checker. Until December 2026 nothing kept two checkers apart (found by review); the driver was
never affected. The driver makes a new environment for the one checker it makes,
and the forks of a checker read an environment that is frozen.

**From outside.** Everything that checks, adds, registers or withdraws a constant is internal, as a
whole type and not member by member. Another program checks with `ProofChecker` and `ProofSession` of
`Diesis.Kernel`, which take text. Public in `Diesis.Core` and `Diesis.Load` are only ways to read the terms of
an export and to make terms, for programs that compare them, and `PublicSurfaceTests` lists every member.
They take a number that is no term without a word where they only read, and give back something of no
meaning. An export is handed out only after its check (`AcceptedExport.File`), so nothing made there can meet
a check. The second kernel takes a whole file and leaves nothing out, and only a check makes its answer. One thing
`AcceptedExport` does take from its caller: that the second kernel has accepted this very text before
(`saidBefore`). The first kernel checks everything all the same. Until January 2027 these classes were public,
and a program could get a false theorem from them in several ways (found by review). Reflection, unsafe code,
`Unsafe`, `MemoryMarshal` and an assembly that takes a name from an `InternalsVisibleTo` still get in, and no
library can stop them.

So what the kernel asks of its caller, it asks of our own driver. Some of it the kernel checks
(`NumberOfNothingTests`):

- The type and the value of a declaration, the types of a family and of a quotient constant are terms of the
  arena. A number in the middle of a term is none.
- The universe arguments of a constant are levels of the arena. That is asked when a new list of them is stored.
- A constant, a universe parameter and a built-in have a name, which is a number from 0.
- The built-ins are reserved all at once or not at all, before any of them is declared.
- All checkers of an environment share one arena, and a fork gets a fork of it: a constant holds the numbers of
  its terms, and in another arena the same numbers are other terms.

The rest the driver has to keep, and nothing notices if it does not:

- It does not write into an array that it has handed over, such as the names of the universe parameters.
- One thread at a time uses an arena, its levels and its environment. Forks read them while they are frozen.
- It calls nothing of a checker in the middle of a check, as a resource budget could.
- It takes terms back only as far as no constant names them (`RollbackTo`), and it admits without a check only what
  an earlier run checked. What it registers is checked before the verdict.
- Admissions are closed in the reverse order.

`Env.Add` itself checks nothing of a constant's type or value. It refuses a name already declared, a constant
already in an environment and an environment that is frozen.

**Recursors.** The kernel derives every recursor type: parameters, one motive per member, one minor
premise per constructor with an induction hypothesis for each recursive field, then indices and the
major premise. It is written as Lean writes it: every binder's type has `optParam`, `autoParam`,
`outParam` and `semiOutParam` stripped from its head and nothing unfolded
(`consume_type_annotations`, applied by `mk_local_decl_for`), and the binder annotations come from
`infer_implicit` with `strict` over the whole type. The four are built-ins (section 3): each is
stripped only once its declaration has been admitted as Lean's, the identity on its first argument.
Stripping a gadget with any other body would change the type, which is how a file with its own
`autoParam` would give a proposition large elimination.
The derived type is itself type-checked. The kernel also derives each computation rule as
`mk_rec_rules` states it, `fun params motives minors fields => minor fields hypotheses`, only so
that a stated rule can be compared with it (`RuleMatches`); reduction builds the same reduct
directly. For a family of one type, the kernel makes the derived terms beside the stated ones. Each
derived node first looks at the stated node in the same place and takes over its id if kind,
binder annotation and children are the same. The stated terms never decide what is derived, and
the comparison that follows is unchanged. It is then mostly between equal ids. A recursor has the K property when the type is a single inductive in `Prop` with one
constructor and no fields. A type with one constructor is recorded as a structure, which permits
projections; from Lean 4.38 it must have no indices. It also supports eta when it has no indices and
no constructor field mentions a type of the family as written (Lean's syntactic `is_rec`), even where
reduction would erase the mention.

**The reserved prefix.** Lean refuses a family whose types or constructors mention a name below
`_nested`, the prefix of its auxiliary types (`check_no_nested_aux`). Diesis builds no auxiliary
types; the driver refuses such a family because Lean does. A file whose name table lacks the prefix
is not searched.

**Constructor names in a container.** For a field such as `Option T` in the declaration of `T`, Lean copies
`Option`, and every type declared with it, under a helper name and exchanges the name in front of each
constructor. A constructor that does not begin with its type's name keeps its own, and Lean refuses `T`
because that name is taken. Diesis makes no copies; the driver refuses `T` because Lean does. A private
constructor has such a name, so Lean's own language refuses `T` as well. The helper names can also meet one
another, as when containers `A` and `A_1.c` are declared together and `A` has a constructor `A.c_2`. Lean
refuses that too. Diesis does not work out the helper names and accepts it.

**Annotations.** The reader drops annotations (`mdata`), which mean nothing to a kernel in other
declarations. In an inductive type, its constructors and recursors and in the quotient constants Lean
does see them: it refuses a type or constructor inside one, and compares the rest as written. A file
with an annotation there is therefore left undecided (exit code 2). Only
`leanexport --export-mdata` writes annotations at all.

**Known differences from Lean.** Lean compares a field's universe with the family's by `is_geq`, which is
incomplete; Diesis decides the comparison exactly, so it can accept a field universe that Lean's
check would not confirm.
Lean 4.38.0-rc1 gives an auxiliary type the projections of its container, and so refuses an
impredicative proposition nested in a structure. Diesis follows the rule Lean adopted for that case
after the release candidate ([lean4#17366](https://github.com/leanprover/lean4/pull/17366)). It does
not apply that change's two new refusals, which 4.38.0-rc1 does not make: a type with large
elimination nested in one without, and a type that is not impredicative nested in one that is.

**String literals under Lean 4.38.** A string literal has a type only in a file that has `Nat`, `Char.ofNat`
and `String.ofList`, and it is computed with only if `ByteArray.mk`, `Array.mk` and `UInt8.ofNat` are declared
before `String.ofList`. Lean 4.38 asks for less, so it can accept a file made by hand that Diesis refuses.
Lean's exporter writes all of them with every literal.

**Half a surrogate pair.** Lean's reader up to 4.37 takes a text with half a surrogate pair, such as `"\ud83d"`, though no
character has that number. Diesis refuses the file. Lean's exporter does not write such a text.

**A universe recorded twice.** When Lean fills in the parameters of `max u v`, it asks whether two
universes are the same object in memory. A file that records one universe under two numbers can so keep
a `max u u` where Diesis has `u`, and the stated recursor is then refused by one and accepted by the
other. The two universes are equal, so this concerns no proof. Lean's exporter records each universe once.

Recursors are named by the caller. The driver uses `<Type>.rec` for declared types and
`<FirstType>.rec_1`, `rec_2`, ... for nested occurrences.

## 5. The driver

`diesis --check-export <file>` reads the whole file into memory and then checks declarations in
file order. The reader accepts `lean4export` format `3.1.0`. The Lean 4.38.0-rc1
profile also accepts format `3.2.0`. The checking driver also
requires a single leading header matching the [build profile](lean-versions.md).
The diagnostic `--show` can inspect other toolchains without checking declarations.
The reader decodes common records in the writer's exact layout directly from UTF-8.
These include applications, names, binders and constants. When decoding ahead,
workers can extract indices without reading the tables. The thread that owns the tables
resolves references in file order ([section 11](#11-checking-on-several-threads)).

Only that thread decodes declarations. It recognizes a compact theorem or safe definition
with one entry in `all`. A definition must have an `abbrev` hint or a regular height
that fits a nonnegative Int32. It counts the level parameters and checks that each name
exists before allocating the array. It resolves the member of `all` independently of
`name`, just as the general reader does. It appends a declaration only after matching the
whole line and resolving every reference. Other layouts go through `Utf8JsonReader`.
The reader rejects unknown properties, text that is not well-formed Unicode, references to indices
that are not yet defined, and
declarations marked `unsafe` or `partial`. For a check it otherwise takes a text exactly as
`leanchecker --from-export` of the same Lean version does: a property twice in one object, a member
left out and a blank line are refused. Table indices need not be consecutive in format 3.1.0 and must
be in 3.2.0. Numbers with an exponent are natural numbers in 3.1.0 only, and one above 100,000
is refused there, also in the data of an annotation. Lines in the writer's exact layout do not reach
these tests, because the direct readers match a whole line byte for byte.

For an inductive record the driver first checks that the record is consistent: who owns which
constructor, and that every member lists the same family. It hands the declared types to the kernel
and then compares what the record states with what the kernel derived: the number of nested
occurrences, the number of fields of each constructor, from format 3.2.0 on whether each type is
recursive, the set of recursor names, and for each recursor its universe parameters by name, its counts
of parameters, indices, motives and minor premises, its K flag, the constructor and field count of
each rule, its type, and the right-hand side of each rule. The universe a recursor eliminates into is
called `u`, or the first of `u_1`, `u_2`, … that is no parameter of the family. The type and the
rules must be the derived terms, binder names and annotations aside. That is Lean's `==` on terms,
with which its own program compares them; being definitionally equal is not enough. A difference is
a rejection, and the family is withdrawn: the driver
holds an admission open around the kernel's checks and its own. The kernel still reduces with its
own derived recursors in every case and never uses a stated rule.

When the first structural comparison fails, the kernel compares the two rule expressions
again with binder annotations ignored. The walk remembers pairs of subterms so
that shared bodies stay shared. It checks every expression kind, domain, body
and leaf.

A recursor type that differs in binder annotations alone is counted as differing in form.
On `Init` (Lean 4.36) three do, each in one binder annotation: `Lean.Order.PartialOrder.rec` and
the `rec` of `Lean.Grind.Linarith.Poly.NonnegCoeffs.below` and
`Lean.Grind.CommRing.Poly.NonnegCoeffs.below`. The export, not the kernel, is the cause.
`lean4export` writes one term for all terms that are equal up to binder names and annotations,
because Lean's term equality ignores both. `PartialOrder.mk`'s field `rel_refl` is written as a
term first exported for an earlier declaration with an explicit binder, where Lean's constructor
has `{x}`; the recursor's minor premise, a term of its own, keeps `{x}`. The derived recursor copies
the constructor as the export states it and so has `(x)`. The two `below` families are the same
with the type former's index binder `a`.

A check that runs to its end prints a last line `VERDICT accepted|rejected|declined`. A file the
reader refuses prints one line instead, `REJECTED` or `DECLINED` and the reason. Either way it exits:

- **0, accepted.** Every declaration was checked and accepted. A file without a declaration is accepted as well, as Lean
  does it, and in place of "every declaration was checked" the report of each command says "the file has no declaration, so nothing was checked".
- **1, rejected.** A declaration was found invalid while everything before it had been checked, or
  the file is not a well-formed export (malformed JSON, a record cut short). "Invalid" means the
  kernel answered with `TypeCheckException` or `InductiveException`, its two ways of saying a
  declaration is ill-typed.
- **2, declined.** No verdict. The [second kernel](second.md) contradicted the first one. Or a
  declaration raised `BudgetExceededException` (a limit the caller set, the stack, a numeral rule of Lean's, or a full term table, section 8), or it failed after
  an earlier declaration was left undecided, or the file has no header, a format version the
  reader does not know, or more distinct terms than the term table holds. Or it is from a version of Lean
  that [may run compiled code](lean-versions.md#lean-4331-to-4350) for one of its declarations.

With gate options (section 9) one more verdict exists: **3, refused**, for a file the kernel
accepted and the gate's policy did not.

Everything else ends the run without a `VERDICT` line and with a status from the `sysexits` range:

- **64.** The command line was not understood.
- **66.** The input could not be opened or read.
- **70.** Internal error. An exception other than the kernel's three answers was raised (an index
  out of range, a null reference, a broken invariant). The run stops at once and prints the
  declaration being checked and the exception. Until 10 December 2026 an
  `InvalidOperationException` here was counted as a rejection, and any other exception ended the
  process with the runtime's own status.
- **75.** Memory ran out: the optional process memory ceiling was reached, or an
  allocation failed. Neither the file nor the checker is at fault and the same run can finish
  with more memory, which is what `EX_TEMPFAIL` means. This was 70 until 10 December 2026; 70 is
  now the internal error, as in `sysexits`.

A file cut at a line boundary cannot be told from a shorter export: the format has no closing
record, so such a file is checked as what it is.

Checking runs on one worker thread whose stack is the largest the .NET thread API accepts,
`int.MaxValue` bytes (2 GiB less one byte). That reserves address space; pages are committed only as
the recursion reaches them. `--jobs N` after the file name, or `DIESIS_JOBS`, asks for N such
threads (`auto`: one per processor the process may use); section 11 says what they do. Without it
the check is the single-threaded one, which is the reference. There is no default memory ceiling.
`--memory-limit BYTES` accepts a positive decimal byte count. The smaller of that value and
`DIESIS_MEMORY_LIMIT_BYTES` applies. A malformed option exits 64 and an invalid environment
limit still stops the run with 75. The worker reserves its stack before sizing the Linux
address-space limit, so untouched stack pages do not consume the requested resident budget.
The process samples its memory and also installs a Windows job object limit or a Linux
address-space limit where supported. Sampling can overshoot between checks.

These environment variables change what the driver does. Each is read once, when the run starts,
and none is needed for a normal run.

| Variable | Effect | Unset |
|---|---|---|
| `DIESIS_FUEL` | Ceiling on reduction, inference and universe level steps per declaration; a declaration that reaches it is declined | No ceiling |
| `DIESIS_WORK` | Ceiling on substitution node visits per declaration; declined likewise | No ceiling |
| `DIESIS_MEMORY_LIMIT_BYTES` | Process memory ceiling; reaching it ends the run with 75 | No ceiling |
| `DIESIS_JOBS` | Number of checking threads, or `auto`; `--jobs` on the command line wins (section 11) | 1 |
| `DIESIS_STOP` | Stop right after the declaration with this exact name; the rest are not reached, so the file is declined | Run to the end |
| `DIESIS_TARGET_FUEL`, `DIESIS_TARGET_WORK` | `DIESIS_FUEL` and `DIESIS_WORK` for the `DIESIS_STOP` declaration only | |
| `DIESIS_LIMIT` | Process only the first N declarations; the rest are not reached | All |
| `DIESIS_CACHE` | Entries per term memo before it is emptied and refilled; answers are unchanged | 4,000,000 |
| `DIESIS_SLOW` | Name every declaration that took at least this many milliseconds | 1,000 |
| `DIESIS_EARLY_ARGUMENT_STEPS` | Steps a declaration may spend comparing arguments ahead of Lean's order of rules without finding them equal (section 3). 0 makes no such comparison: the rules in Lean's order and nothing else | 131,072 |
| `DIESIS_PROOF_ARGUMENTS=0` | Compare every pair of differing arguments, the ones that are proofs by their constant's type too (section 3) | Those are not compared |
| `DIESIS_TRACE` | A declaration name: keep its intermediate terms and, if it fails, trace the two terms Core failed to equate (section 6) | Off |
| `DIESIS_CROSSCHECK` | Set: re-check every admitted constant with the reference checker after the run (section 6) | Off |
| `DIESIS_SHARING` | `1`: count substitution visits to an already visited node over the whole run; a declaration name: for that one. Slow | Off |
| `DIESIS_INFERONLY=0` | Inference inside reduction and equality checks arguments too | Lean's unchecked inference |
| `DIESIS_WHNFCORECACHE=0` | Do not cache reduction without delta | Cached |
| `DIESIS_CLCACHE=0` | Do not cache a constant's value at its universe arguments | Cached |
| `DIESIS_RUN_TERMS` | Terms a run of consecutive declarations may keep, with the memos about them, for its next declaration (section 2). 0: every declaration starts with what was loaded and empty memos | 1,048,576 or 7,340,032 for the value kernel |
| `DIESIS_VALUE_CHECKER=0` | Disable the interned value kernel (`ValueChecker`) and check all declarations with the term-based `TypeChecker` (section 3) | Enabled |
| `DIESIS_INTERN_LOAD=1` | Intern every expression node into the main term table during export loading instead of bulk-loading (section 2) | Bulk-loaded |
| `DIESIS_SCOPEDLOCALS=0` | A new free variable every time a binder is entered (section 2, Locals) | The variable of the last entry in the same place with the same type |
| `DIESIS_NOPOOL` | Set: allocate substitution stacks per call instead of pooling them | Pooled |

The last four exist to measure what each of those mechanisms saves. The numeric ones refuse a
malformed value (section 8). `DIESIS_EXPORT` is read only by the unit tests: the path of an export
that `ReaderTests` reads in full, skipped when unset.

### 5.1 The driver inside another program

`Diesis.Kernel` is a library with one call for a whole file, and a session for many questions about one
library (section 5.2). The call starts the driver above with a `CheckHost` of
its own in the place of the command line's. Through that object alone the driver reaches what it would share
with the calling program: where the report goes (here nowhere), the `DIESIS_` variables (here none is
set) and a request to stop. The driver tells it the first declaration that was rejected or not
finished, a file that could not be loaded, and an accepted file. The library copies what the caller
asked for out of that file as text. There is no second path to a verdict: the
exit status of the driver is translated, and a status that is no verdict throws.

What one run counts for its report belongs to that run, so checks can run at the same time. The
memory limit of the library is sampled by the same budget as `--memory-limit`. It does not apply a
limit of the operating system, which would hold for the calling program too.

A request to stop is read where a fork reads the one of its round (section 11): at every
step or every few steps of a check, and between declarations. The stopped check throws
`OperationCanceledException`, which the driver does not count as a rejection. With
several threads the round's own request also asks this one, and the file is not checked again on
one thread afterwards. The reader does not look for the request.

The package gives a compiler one assembly, the public types of `Diesis.Kernel` in `ref/`. The driver
and the kernel are in `runtimes/any/` and are loaded when the program runs. A program that uses the package therefore cannot be built against anything that may
change. `LibraryTests` lists the public types, and `scripts/pack-library.sh` builds a program outside the
repository against each package, runs it, and checks that it cannot name the kernel's types.

### 5.2 A session: one library, many questions

`ProofSession` checks a file as above and keeps the checker that accepted it. Each question is a file of
its own, checked as if its declarations stood after the last one of the base. What the base holds has been
checked by this process, from its first declaration to its last. No record, digest or name from
outside takes the place of that check.

**The base is closed.** `TypeChecker.Close` ends its run, drops every memo that a declaration leaves
for the next, and refuses any further declaration. From then on nothing is written to the base,
and that is what lets several threads ask at the same time without a lock.
It also gives back what only a long check gains from, above all the words that name the loaded
terms, which are more than a quarter of what a kept library takes. A question then describes the few terms it reads.

**A question is a branch.** `TypeChecker.Branch` makes a checker with its own environment, term table, level
table, name table and memos. Each of these looks below when it does not have something itself, and writes
only to itself. The names of a branch start after the last name of the base, and its terms after the last term, so
an id of the base means the same in every branch. The question is read into tables of its own first
and then copied into the branch, term by term. When it is answered, the branch is dropped whole. Nothing is undone,
so nothing can be left undone: accepted, rejected, declined, cancelled and failed end in the same way.
The memos are new for every question. A judgment of one question cannot reach another.

**What a question may declare.** A name the base has cannot be declared again. The exception is a
declaration that the base has word for word. Every ordinary export brings those along, because it holds all that the
theorem rests on. `KnownDeclarations` compares the kind, the names of the universe parameters, all terms,
the hints and, for a type, every constructor, recursor and rule. Terms are compared node by node, not by
hash, and without the names and annotations of binders, which take no part in typing and can differ between two exports. If all are equal the declaration is passed over, and the constant of the base stands for it.
Anything else is an attempt to declare the name twice and is rejected.

**What is reported.** The axioms of a declaration are followed through the base, so a question on top of a
base with an axiom or a `sorry` names it. The fingerprint of a statement is the one the whole file
would give.

**How it is tested.** `SessionAgreesWithWholeFileTests` cuts files into a base and a question, in every place, with and
without damage, and asks for the verdict of the whole file; `SessionAgreesOnChangedFilesTests` and the classes in
`SessionAgreesOnRuleBookTests.cs` do so for random changes and for the rule book. `SessionLeavesBaseAloneTests` compares everything the base
holds before and after questions of each kind of ending. `ProofSessionTests` holds the attacks: names used again,
universe names, built-ins that come with the question, half of an inductive family, questions at the same
time, a base with an axiom.

## 6. The reference checker

`Diesis.Ref` re-implements reduction, inference and definitional equality in the plainest way: no
memoisation, no lazy delta (both sides are fully reduced and then compared), no built-in arithmetic
(a numeral is turned into a constructor one step at a time, `n + 1` into `Nat.succ n`, as Lean's
`nat_lit_to_constructor` does), and no string literal expansion. It reads the type of a literal and
the names of `Nat`'s constructors from Core, which gives them only once `Nat` (and, for strings,
`Char.ofNat` and `String.ofList`) has been admitted as the built-in, so it needs no protection of
its own. It has no step limit unless the
caller passes one to `ResetFuel`; its recursion is bounded by the stack. It shares the arena, the
environment and the metadata Core derived from inductive declarations: constructor and recursor
tables, which types are structures, the quotient positions. It can therefore catch a wrong fast path
in Core. It cannot catch a wrong recursor, or a rule both checkers misread.

It is run in three places:

- Unit tests (`StructureEtaTests`, `MutualInductiveTests`, `NestedInductiveTests`) compare
  `Whnf` and `IsDefEq` answers from both checkers on small hand-built terms.
- With `DIESIS_CROSSCHECK` set, after the whole file is checked the driver re-checks every admitted
  constant with it (type is a type, value has the declared type) and prints how many agreed, differed
  or were stopped by its stack. While it runs it prints a line every 1,000 constants, each
  disagreement and each constant it could not finish as it happens, and the slowest re-checks with
  the reference's steps. This is off by default and is not part of CI. Each re-check gives
  back the terms it made: `Recheck` takes an arena mark on entry and rolls back to it on exit,
  however it exits, and forgets the free variables it opened. The rollback discards only ids issued
  to the reference during that re-check, which no memo of Core's can hold, since Core is not called
  while it runs and no term leaves it. Re-checking a library therefore needs the memory of its
  largest constant rather than of all of them; until 13 December 2026 nothing was given back and
  the reference phase stopped out of memory on `Init` (37.7 GB) and `reachability` (about 18 GB).
- With `DIESIS_TRACE` naming a failed declaration, the two terms Core failed to equate are put to it.

## 7. Recursion

`Whnf`, `IsDefEq` and inference recurse on the CLR stack in both checkers.
The runtime reports whether enough stack remains through
`RuntimeHelpers.TryEnsureSufficientExecutionStack`. The step check
uses a fixed, non-inlined frame on a downward-growing thread stack.
It asks the runtime on first use and at every new deepest address.
A successful check covers shallower frames during that synchronous
call. Each new declaration or direct query resets the saved address.

The kernel compares the running step count with the earlier of the fuel
limit and the speculative conversion deadline. With a resource
budget installed, it reports every attempted step before charging
the allowance. If that callback throws, the attempted step remains
in the count and the caller retains the unspent fuel.

Lean's kernel bounds its recursion by stack space in the same way. The depth needed can be
large on valid input: evaluating a numeral built by `n` nested `+ 1` nests `Whnf` `n` deep, in
Lean's kernel as here, because arithmetic normalises each operand in full. The Arena's
`perf/unfold-before-literal` tests evaluate one with `n` = 2^19, a `Whnf` nesting of 524,291. On 10
December 2026 that ran out of a 512 MiB stack at a nesting of 425,197, and fitted in it once the
frame of the recursion was made smaller: `TryNatOp` normalises the operands and `ComputeNatOp` does
the arithmetic. Substitution, the positivity and occurrence walks, and the reader do not recurse.
Universe levels are normalised, substituted, instantiated and compared by recursion on their
structure, and each of those steps makes the same check.

## 8. Limits

"Declined" means the declaration gets no verdict and the file exits 2. Lean's kernel bounds its
work only by the stack, by the size of numerals and by memory, and otherwise runs until it finishes
or is interrupted. Diesis does the same: every limit below is a real bound, one of Lean's own rules,
a ceiling the caller asks for, or a memory policy that cannot change an answer. Checked 10 December
2026.

| Limit | Value | Override | When it trips | Basis |
|---|---|---|---|---|
| Recursion depth of `Whnf`, `IsDefEq`, inference and universe level work | the thread's stack | none | Declined | Real: the stack of the checking thread, as in Lean |
| Worker stack | `int.MaxValue` bytes | none | Sets the recursion depth above | Real: the largest stack the .NET thread API accepts |
| Size of a computed numeral | 128 MB | none | Declined | Lean's rule and Lean's default (`LEAN_NAT_MAX_SIZE`) |
| Second argument of `Nat.pow` and `Nat.shiftLeft` | 2^32 - 1 | none | Declined | Lean's rule |
| Bytes in one record | 2,147,483,590 | none | Exit 75, no verdict | Real: largest .NET byte array |
| Live term nodes | 715,653,120 | none | Declined (exit 2): while a declaration is checked, that declaration, and the arena is left intact; while the file is loaded, the file. Not exit 75, because no amount of memory lets the same run finish. The growth rule and both refusals are unit-tested on a small table; the bound itself has not been reached on a real file | Real: the intern table is one array addressed by a power-of-two mask, and 2^30 is the largest power of two that is a legal .NET array length; one slot must stay empty. In V5 the numbers end first: they go up in steps of three and stay below 2^31, because the bit above marks terms in several tables (`ExprArena.MostBlocks`, `TermNumberTests`) |
| Live level nodes (base or fork) | 2^30 (`LevelArena.MaxLevelsPerSpace`) per side | none | Declined (`BudgetExceededException`), never an overflow or invalid verdict | Real: bit 30 is reserved for `LevelArena.ForkBit` so fork-owned levels stay disjoint from base levels, and `MaxLevelsPerSpace = ForkBit` |
| Live value nodes / environments / spine entries per session | 2^29 − 15 (`ValueStore.DefaultMaxValues`) / `EnvNodes.Most`, half of `Array.MaxLength` / `Array.MaxLength` | none | Declined (`BudgetExceededException`), leaving the arena and environment intact; never an overflow or invalid verdict | Real: .NET maximum array (in V5 the values lie in one array of words of eight bytes) / power-of-two table length (`MaxTableSlots` = 2^30); tested directly with `ValueStoreMaxValuesForTesting` |
| Reduction, inference and universe level steps per declaration | none | `DIESIS_FUEL` | Declined | Caller's choice. Unset means none. Level steps are counted apart (the report's "universe level steps") and charged against the same ceiling. Each `ReduceClos` entry and each reduction rule (`LetE` block, `Lam` beta block, `Proj`, `Iota`, `Quot`, `Delta`), each `WhnfCoreUnfoldedChain` step, each `InferCore`/`Check*` entry, each `IsDefEqCore` entry, and each `InstantiateLevelsCore` node visit burns one step |
| Substitution / value-evaluation node visits per declaration | none | `DIESIS_WORK` | Declined | Caller's choice. Unset means none. Enforced by both `Subst.Traverse` (classic kernel) and `ValueChecker.Eval` / `Infer` (value kernel) |
| Steps or node visits for one named declaration | none | `DIESIS_TARGET_FUEL`, `DIESIS_TARGET_WORK` with `DIESIS_STOP` | Declined | Diagnostic |
| Process memory | none | `--memory-limit` or `DIESIS_MEMORY_LIMIT_BYTES` | Exit 75, no verdict | Caller's choice |
| Declarations processed | all | `DIESIS_LIMIT` | The rest are "not reached": declined | Diagnostic |
| Memo entries per cache | 4,000,000 | `DIESIS_CACHE` | Cache emptied and refilled. No effect on answers | Memory policy, not a limit on checking |
| Value-store session retention budget | 131,072 per value worker, including a sequential run (917,504 for the CLI, up to 3,670,016 on a large file) | `DIESIS_RUN_TERMS`, `DIESIS_FORK_RUN_TERMS` or the `ValueSessionBudget` property (section 11) | Between declarations, clears the value slots, advances epochs and trims oversized growable arrays back to SOH sizes. Never triggers a kernel switch or interrupts checking; no effect on answers | Memory / L3-cache policy derived from `DIESIS_RUN_TERMS`, not a limit on checking; tested with `ValueSessionBudget = 1` |
| Steps a declaration spends on routes tried ahead of Lean's order of rules without finding the sides equal | 131,072 | `DIESIS_EARLY_ARGUMENT_STEPS` | The route is given up and the declaration goes on in Lean's order alone | Not a limit on checking: it chooses between two routes to an answer (section 3). A measured value, not a rule's |
| Terms a run of declarations keeps for its next declaration | 1,048,576 or 7,340,032 for the value kernel | `DIESIS_RUN_TERMS` | The run ends: memos emptied, arena rolled back, and the next declaration starts a new run. No effect on answers | Memory policy, not a limit on checking. A measured value: 65,536, 1,048,576, 16,777,216 and no bound side by side in [performance](performance.md) |
| Reference checker steps | none | `ResetFuel(n)` | Counted separately in the cross-check | Caller's choice |

A value of `DIESIS_FUEL`, `DIESIS_WORK`, `DIESIS_CACHE`, `DIESIS_LIMIT`, `DIESIS_TARGET_FUEL` or
`DIESIS_TARGET_WORK` that is set and is not a whole number from 1 to the largest its type holds
(2^31 − 1 for `DIESIS_CACHE` and `DIESIS_LIMIT`, 2^63 − 1 otherwise), or of `DIESIS_SLOW`,
`DIESIS_EARLY_ARGUMENT_STEPS` or `DIESIS_RUN_TERMS` (to 2^31 − 1) that is not one from 0, is a usage error (exit 64): ignoring it would
run without the setting the caller believes is in force.

Removed on 10 December 2026, because no rule called for them and Lean's kernel has none: a default
of 350,000,000 reduction steps and 32,000,000,000 node visits per declaration (taken from the
largest need seen in partial Mathlib and `Lean` runs), 1,048,576 steps per universe comparison
(complete `imax` splitting always ends, since each split removes an `imax`, and is now bounded by
the stack like the rest), and the reference checker's 20,000,000 steps and its refusal to expand a
numeral above 4,096 (it now exposes one constructor at a time). Without them a file whose check does
not end runs until it is stopped. On the Arena tests (see the README's measured results) that changed three
results from declined to the time limit: `corner-cases/eta-struct-major-no-whnf` and
`corner-cases/eta-struct-major-and-no-whnf`, which Lean's kernel does not finish either and on which
Diesis held a steady 51 MB resident for ten minutes before the constant-branch rule above,
and `perf/magma-list-deep-n36`, which Diesis
now accepts by itself after 892,128,063 steps and 281 seconds (1.3 GB peak), more than the 180
seconds of the local run and less than the Arena's 360 for that test. On `Init` the result, the
step and node counts and the time are unchanged.

Until 10 December 2026 this table also listed two guards on numeral reduction, a depth limit on a
normalise-both-sides fallback, and a `Nat.add` shortcut. They existed because Diesis's reduction
strategy started long computations that Lean's never starts. Since commit `2f3bc49` the strategy
follows Lean's rule order (section 3) and they are gone. `Int32.instRxcHasSize_eq` in `Init`, which
was accepted only because one of them stopped a walk of 2^31 steps, now checks in 1,686 steps and
2 ms, against 11,930,220 steps and 11 seconds at commit `b34260c`.

## 9. The gate: axiom report, fingerprints and manifests

The kernel answers one question: is every declaration in the file well typed? A file that passes
can still prove the wrong statement, rest on an axiom nobody agreed to, or name its theorem with an
axiom of the same name. The gate (`src/Diesis.Cli/Gate.cs` and the files it uses) answers the
questions a caller asks after that, for the declarations they name. It runs only when
`--check-export` is given options beyond the file name. A plain `diesis --check-export <file>`
takes none, prints nothing new and exits as in section 5.

`--jobs N` works with every option below but `--manifest`, `--write-manifest` and `--memory-limit`, which
keep the check on one thread. The verdict, the exit status and the report are the same on any number of
threads (section 11).

The gate judges only a file the kernel accepted. A rejected or declined file keeps its verdict
whatever the policy says, and its report says the policy was not judged.

### 9.1 Options

| Option | Effect |
|---|---|
| `--target NAME` | Report on `NAME`. It must exist; by default it must be a theorem |
| `--all-theorems` | Report on every theorem and refuse a file with no theorems |
| `--expect-kind NAME=KIND` | `NAME` must be of this kind: `theorem`, `definition`, `opaque`, `axiom`, `quot`, `inductive`, `constructor`, `recursor` or `any`. Implies `--target NAME` |
| `--expect-statement NAME=SHA256` | `NAME`'s statement fingerprint (9.3) must be this. Implies `--target NAME` |
| `--statement-scheme v1\|v2` | Select the target statement scheme for reporting and comparison (9.3). Defaults to `v1` |
| `--allow-axioms A,B=SHA256,...` | Every target may rest only on these axioms (9.2). Requires a target selector |
| `--json PATH` | Also write the report as JSON, schema `diesis-gate-report-1` |
| `--write-manifest PATH` | After a run the kernel accepted, write the fingerprints it checked (9.5) |
| `--manifest PATH --manifest-sha256 SHA256` | Admit, without checking, the declarations this manifest lists (9.5). The manifest must have this SHA-256 |

Names are written as Lean prints them: components separated by dots, a component made of digits
read as a number, and `«...»` around a component that contains a dot or is not an identifier. A
target is found by its exact name in the export, never by its printed form.

### 9.2 The axiom report

For each target the gate lists the axioms it rests on, as Lean's `#print axioms` does. Lean 4.36's
`Lean.CollectAxioms` walks the environment from the target: for an axiom it records the axiom and
walks its type; for a definition, theorem or opaque constant, its type and value; for a quotient
constant, nothing; for a constructor or recursor, its type; for an inductive type, its type and its
constructors. The gate walks the same edges (`AxiomDependencies.cs`). It computes reachability
exactly, with strongly connected components; Lean marks a constant as visited before its walk ends,
so on a cycle through an inductive type and its constructors Lean can report fewer. Where the two
could differ the gate reports more, never fewer.

With `--allow-axioms`, a target that rests on an axiom outside the list is refused, and the axioms
are named. An allowed axiom is matched by name and statement, never by name alone: a file can
declare `axiom propext : True`. The three standard axioms, `propext`, `Quot.sound` and
`Classical.choice`, carry built-in statement fingerprints, computed from Lean 4.36's `Init`
(`StandardAxioms.cs`). Any other allowed axiom must be given with its fingerprint as
`NAME=SHA256`, or the command line is refused. An allowed axiom present in the file with another
statement refuses every target that rests on it.

### 9.3 Fingerprints

The default SHA-256 scheme `diesis-fingerprint-1` defines declaration and statement fingerprints.
Both are independent of the export's numbering. The same declarations exported in another
order, with other table indices or other sharing, give the same fingerprints. `Fingerprint.cs` is the only implementation.

Every object is encoded as bytes that start with a tag naming its kind, give every variable-length
part its length, and contain the digests of its parts, never their table indices. Integers are
little-endian. Names: anonymous `0x31`; a string component `0x32`, the prefix's digest, the length
and the UTF-8 bytes; a numeric component `0x33`, the prefix's digest and the number as 64 bits, or from 2^63 on `0x34`,
the prefix's digest, the count of its decimal digits and the digits.
Levels: `0x21` zero, `0x22` successor, `0x23` max, `0x24` imax, `0x25` a parameter with its name's
digest. Terms: `0x01` bound variable and index, `0x02` sort, `0x03` constant, `0x04` application,
`0x05` lambda, `0x06` forall, `0x07` let, `0x08` natural number literal (its bytes), `0x09` string
literal (its UTF-8 bytes), `0x0A` projection, `0x0C` byte array literal (encoded as the let it is
read as). A constant or projection carries the referenced
name's digest followed by a *reference*: `0` and the declaration fingerprint of the declaration
that introduced the name; `1` for a member of the inductive declaration being hashed; `2` for a name
not yet admitted. Binder names, binder annotations, `mdata` and the `nondep` flag of a let are not
encoded.

The **declaration fingerprint** D of a declaration is the digest of a domain string, a tag (`0x41`
axiom, `0x42` definition, `0x43` theorem, `0x44` opaque, `0x45` quotient, `0x46` inductive), the
name, the universe parameters by name, the digests of its terms, and then everything else the
record states: a definition's hint kind, height and safety; an opaque constant's unsafe flag; a
quotient constant's kind; for an inductive declaration, all of it as one unit — every type with its
parameter, index and nested counts, flags and constructor names; every constructor with its type,
type name, index, counts and flag; every recursor with its type, counts, K flag and every rule.
Because references carry D, a declaration's D covers its whole dependency cone. The `all` lists of
definitions and theorems are not encoded; the kernel does not read them.

The kernel types and expands literals at constants it finds by name, not by reference: `Nat` for a
number; for a string also `String`, `Char`, `Char.ofNat`, `String.ofList`, `List.nil` and
`List.cons`, and from Lean 4.38 `ByteArray.mk`, `Array.mk` and `UInt8.ofNat`. So when the cone of a declaration contains a literal, D also covers those names as the
environment holds them when the declaration is checked: their D, or that they are absent.

The **statement fingerprint** S of a constant is the digest of a domain string, its universe
parameters by name and its type's digest, with the same literal rule. It says what the constant
states, including what every constant in its statement means, and nothing about its proof. A
theorem and an axiom that state the same thing have the same S; `--expect-kind` tells them apart.

The optional **v2 target statement** uses the domain `diesis-fingerprint-2/statement`
followed by a zero byte, the universe parameter count as a 32-bit word, the type digest
and the same literal rule. Each use of a bound universe parameter (including a constant's
universe arguments) is encoded as `0x27` and its zero-based 32-bit position. The digests
of expressions and levels are local to this signature. Even identical term ids can use
different parameter positions in the next declaration. Only name digests and the recorded
declaration identities are shared with the original fingerprinter. Dependency declarations
retain their exact v1 identities, including their universe names. This option never changes
manifest admission or the standard and custom axiom pins, which always use v1.

### 9.4 Exit status

The gate adds one status to those of section 5:

- **3, refused.** The kernel accepted every declaration, and the policy refused a target, or an
  allowed axiom has another statement, or the manifest given cannot be used. The last line is
  `VERDICT   refused: ...`, or for the manifest a single line `REFUSED   ...`.

The kernel's verdict comes first: rejected (1), then declined (2), then refused (3), then accepted
(0). A file that is both rejected and against the policy exits 1. When `--json` is given and the
options are understood, a report is written whatever the outcome, an unreadable file or a fault
included, so a report left by an earlier run is never taken for this one.

Every emitted report carries `kernel` and a stable `reason`. The schema remains
`diesis-gate-report-1` with these additive fields. A completed gate report also identifies
the target scheme in `statementScheme`. The field `policyJudged` is false when there is no
target policy, on a kernel failure, and on any stop before the gate.

| Exit | Reason |
|---|---|
| 0 | `accepted`, or `no-declarations` for an export that has none |
| 1 | `malformed-export` for a reader rejection, `kernel-rejected` for an invalid declaration |
| 2 | `declined` |
| 3 | `manifest-refused` before checking, `policy-refused` after checking |
| 64 | `usage` if a report was requested and parsed before the error |
| 66 | `no-input` |
| 70 | `internal-error` |
| 75 | `resource-limit` |

An invalid command line, an unwritable report path or an external process kill can leave
no new report. Use a fresh report path per run and check the process status first.

### 9.5 Manifests: checking a certificate against a checked base

A full check with `--write-manifest` records the D of every declaration the kernel accepted,
including inductive and quotient declarations, and writes them sorted, as JSON (schema
`diesis-manifest-1`), with the scheme, the kernel build and its settings (9.6), the export's name and SHA-256 and
the Lean version. The SHA-256 is that of the bytes that the reader was given, so a file that is replaced
during the run, or a pipe, is named by what was checked. A manifest is written only when the kernel accepted
the whole file. The run prints the manifest's own SHA-256.

A later run with `--manifest` first checks the manifest's SHA-256 against `--manifest-sha256`,
its schema, its scheme, its kernel build and settings, and refuses it (exit 3) if any differs. It then reads
the certificate as usual and, for each declaration in file order, computes its D against what has
been admitted so far. A definition, theorem, opaque constant or axiom whose D is in the manifest
is admitted without its check. Admission still requires a new name, distinct and declared universe
parameters, a value where the kind needs one and that every constant its terms name exists, and
computes the definition's height as the kernel would. Everything else is checked in full:
declarations not in the manifest, and every inductive and quotient declaration, because the kernel
derives recursors and reduction rules from them. The last line states how many declarations were
checked and how many were admitted, and from which manifest.

### 9.6 Why admission is sound

*Claim.* If the same build of the kernel accepted a declaration with fingerprint D in one
environment, it accepts any declaration with fingerprint D in any environment in which every
constant the declaration names was itself accepted or admitted, given the assumptions below.

*Argument.* The kernel's check of a declaration reads only: its own record; the declarations of
the constants its terms name, and transitively theirs; and the constants it finds by name, which
are the literal built-ins above and, for arithmetic on literals, constants such as `Nat.add` and
`Bool.true` that it uses only when a term already names `Nat.add`, whose cone contains `Bool`
through its type. D encodes the record, minus parts the kernel does not read, and through the
references the D of every named constant, recursively, so equal D means an equal cone, and the
literal rule covers the built-ins. With equal inputs the same deterministic program gives the
same answer. Universe parameter names, hints, safety and kind are encoded, though not every one
changes the answer: this costs a match now and then and keeps the argument free of a proof that
the kernel ignores them. The order of declarations is not encoded, and the kernel's answer for a
declaration does not depend on it beyond which constants exist, which the references fix.

*What is trusted.*
- SHA-256 is collision-resistant.
- The encoding is injective: every part is tagged or length-prefixed. Strings are encoded as
  UTF-8 by a strict encoder; the reader yields only well-formed UTF-16, and a malformed string
  would stop the run rather than collide.
- Whether a definition, theorem, opaque constant or axiom is well typed does not depend on binder
  names, binder annotations, `mdata`, a let's `nondep` flag or the `all` lists: Lean's type theory
  ignores them, and Diesis's definitional equality compares terms by de Bruijn structure without
  reading them. They can change which cache entries are hit and so the step counts, which matter
  only under a step ceiling the caller sets; a ceiling can decline a declaration, never accept one.
- The kernel looks up no constant by name other than those listed. A change that adds one must
  add it to the literal rule and change the scheme name.
- The manifest is the one the caller pinned, and it was written by a run of this kernel build. The
  build is identified by its Lean profile, its informational version and the SHA-256 of `Diesis.Core.dll`,
  `Diesis.Load.dll` and `diesis.dll` (or of the executable when compiled ahead of time). A fix to
  the kernel therefore invalidates every manifest written before it. Every `DIESIS_` setting of the run is
  named with it, except the number of threads and the limit of memory, which change no answer. Release builds use
  the exact SDK in `global.json` and normalize checkout paths in compiler debug records.
  The manifest comparison still requires byte-identical checker binaries. The .NET runtime and JIT
  are not part of the identity: they are trusted for every verdict, with or without a manifest.
- The reader produced, for both runs, the terms the file states. It is trusted in a plain check
  too.
- The gate's own code: `Fingerprint.cs`, `ManifestFile.cs`, `Gate.cs` and
  `TypeChecker.Preverified.cs`.

*The attacks considered, each with a unit test in `ManifestTests` or `FingerprintTests`:*
- **A name clash.** A certificate that declares a name the base declares, with other content, has
  another D and is checked; the kernel rejects a second declaration of a name. With the same
  content, the second copy fails the new-name rule.
- **A reordered or renumbered copy.** Same D, admitted: nothing the kernel reads has changed.
- **A renamed copy.** The name is in D, so it is checked.
- **One altered subterm.** Its digest changes, so the declaration's D changes and so does the D of
  every declaration that names it, directly or not. They are all checked. An altered base
  declaration that still type-checks is accepted, as it would be in a plain check, and a target
  that rests on it has another statement fingerprint.
- **Other universe parameter names.** Encoded, so checked.
- **Other binder names or annotations.** Not encoded, so admitted; the kernel's answer does not
  depend on them. `lean4export` shares terms that differ only in these (section 5), so two
  exports of one environment can disagree on them, and both must match.
- **Other hints, safety or kind.** Encoded, so checked.
- **A swapped proof.** The value is in D, so the declaration is checked, and the kernel rejects a
  proof of another statement.
- **A redefined literal built-in.** A declaration whose cone holds a literal also covers `Nat`
  (and the string built-ins), so a certificate that defines its own `Nat` before the
  declaration gets another D for it.
- **A forged or edited manifest.** The SHA-256 the caller pins does not match. A manifest from
  another kernel build is refused by its kernel field.

*Not shipped.* Inductive and quotient declarations are never admitted. Admitting them would
need the kernel's derived recursors to be part of what the manifest vouches for, and they are not
recorded. In Lean 4.36's `Init` they are 609 of the 58,547 declarations (605 inductive, 4 quotient).

*Built-ins are never admitted either.* The kernel computes with a built-in such as `Nat.add` only
after checking that its declaration is the one Lean's core library gives (section 6), and that
check belongs to admitting the declaration in full. A manifest run therefore checks every
declaration with a reserved name, whatever the manifest lists, and ends with the same built-ins
trusted as a full check of the same file.

## 10. Not built

Earlier versions of this document described the following in the present tense. None exists: a
cross-kernel conformance harness and protocol; a binary arena format and memory-mapped loading;
selectable strategies that emulate other kernels; an explicit-stack `Whnf`
and `IsDefEq`; property-based tests, mutation testing and a mechanised proof
of any component; per-commit benchmark tracking; an analyzer that enforces the API restrictions on
Core; a NuGet package. The JIT-against-NativeAOT comparison (`scripts/aot-differential.ps1`) has been run on Linux
over the Kernel Arena inputs (10 December 2026, commit `2e080d0`: 266 of 269 agree, 3 did not
finish in 180 s) and not over a full library such as `Init`.

## 11. Checking on several threads

`--jobs N` with N above 1 checks a file on N threads. It is a second way of reaching one of the
single-threaded check's three verdicts, the accepted one, and no way of reaching the other two.

**What runs.** One thread goes through the declarations in file order, as always. Inductive
types, quotient constants and the built-ins are admitted in full on that thread, exactly as in
the single-threaded check (sections 3 and 4). Every other declaration (definition, theorem,
opaque constant, axiom) is only registered (`TypeChecker.Register`): entered into the environment
with what its record states, unchecked. A registered declaration is checked (`CheckRegistered`)
exactly once, in a round:

- before each admission, the registered declarations that it or a later admission can read and
  that are not yet checked (below);
- after the last declaration, all the rest.

A round of at least N declarations is checked on N threads, the first thread being one of them:
the arena and the environment are frozen for the round, each thread has a fork of the checker,
and each declaration is taken by exactly one thread (`RoundPieces`, below). A smaller
round is checked by the first thread itself, between two admissions. When every check has
passed the file is accepted. On Mathlib with 8 threads 100,915 of the 714,690 registered
declarations are checked before an admission (97,466 in 470 rounds on the threads, 3,449 in
1,603 rounds on the first thread) and 613,775 in the last round.

**A run starts on one thread.** The first thread checks
the first 131,072 steps of a run itself, or what it gets through in one second,
and up to 262,144 steps or one second of each later round but the last. The
rest of a round goes to the workers. A small file is finished before eight
checkers and their tables would have been built. The limits decide where a
declaration is checked, never whether. `DIESIS_FIRST_THREAD_STEPS=0` hands out
every round from its start. Up to 2.3.0 only `--arena-export` ran like this, and
`--check-export` handed out every round from its start. Now both run in the same way,
and `--arena-export` only reads more forms of the first line (`CheckHost.ReadsArenaHeaders`).

**What an admission reads.** An admission checks terms, and a check can run on without end
against a declaration that is not well typed: with `loop : Type := (fun x => x x) (fun x => x x)`
registered, admitting `inductive I : loop` asks whether `loop` is a sort and unfolds it for
ever. The single-threaded check never meets this, because it has rejected `loop` before it
reaches `I`. So on several threads an admission, too, runs only against declarations that have
been checked, and this is held in two places:

- Each constant has a state (`_checkState`, by its order): pending when it is registered,
  scheduled when it is put in a round, checked when its check has passed; a constant admitted
  in full is checked from the start. Every read of a constant's type or value goes through
  `FindConstant`, which refuses a constant less advanced than the reader may see: the checker
  that admits sees checked constants only, and a fork sees those and the ones scheduled in its
  own round. A refusal is not a verdict; the attempt on several threads ends (below).
- Before an admission the driver gives the record's terms to `ScheduleCone`, which walks them
  and, through the type and value of every registered constant they name, everything those
  name in turn. Whatever is still pending is scheduled and checked in a round first. This is
  everything the admission can reach, and usually more than it reads.

**In what order.** The checker that admits keeps what it found from one declaration to the next
only while their places in the file ascend, and an admission has a place too. Once only what the
next admission needed was checked before it. The rest had to wait for a later admission that
needed it, came then at an earlier place than the admissions in between, and ended the session:
about 400 times in the first 100,000 declarations of Mathlib, where one thread starts 27 sessions. So
`AdmissionCone` finds before the first check which declarations any admission of the file can
reach, and `ScheduleCone` has all of them that are registered checked before the next admission,
whether it needs them or not. The places ascend, and one session goes on. `AdmissionCone` goes
once over the records from the last to the first: the parts of a term have lower ids than the
term, and what a term names is declared before it. The terms written for a record that is reached
are read straight through, and of the others only the ones that something led to. It gives no
answer for a file in another order, and then only what an admission needs is checked before it.
The answer is a hint, and it may name a declaration too many, for a term that nothing uses.
It decides when a declaration is checked and never whether, and a wrong one meets the lookup.
This order is used with the value kernel where the first thread checks the start of each round
itself. Where every round is handed out from its start, more rounds would only mean more forks.

**Admissions ahead of checks.** With the value kernel, an admission does not
wait in a file of more than 2^20 terms, or once the first thread has used up its share. Everything
registered is then checked in the last round, where the threads share it best.
Such an admission is an attempt, opened by `BeginAdmissionAhead`, and it may read pending
declarations until `EndAdmissionAhead`. No verdict rests on it alone:

- The file is accepted only if every registered declaration passes its own check, and that check is
  the same as before. The attempt saw the records before it in the file, the ones that one thread
  has there. So if all checks pass, then by induction in file order one thread would have
  admitted the same. This is the argument that forks rest on.
- What the checker that admits remembers is about terms, and its reasons lie in the declarations
  those terms can reach, which come earlier in the file. So nothing it remembers from an invalid
  declaration can help that declaration, or one before it, to pass.
- An attempt that throws decides nothing. It is withdrawn, what it can read is checked, and the
  admission begins again under the rule above. If the driver refuses a family after the attempt
  succeeded, the check on several threads ends and one thread decides.
- Against an invalid declaration an attempt need not end. It is stopped after three seconds, polled
  like a stop request. That limit can cost time and never changes a verdict: the admission begins
  again without it, or one thread checks the file.
- A check on the first thread has no such limit and could meet what was admitted. So the terms
  of an attempt are kept, and the next `ScheduleCone` starts from them too: everything they reach
  is checked first.

**Related declarations together.** A checker forgets what it found when its session is full, about
100 times on Mathlib, and a file lists the declarations of a namespace in many places. So the last
round of a large file is laid out as the tree of its names (`RelatedOrder`). Everything up to the
last built-in stays where it was. Where a session may not go back (invariant 1 in section 3), the
round is cut into chunks of about one session, and each chunk keeps the order of the file. The new
order is checked to be a permutation, and no verdict depends on it.

Where a session may go back, one more step follows. The declarations after the last built-in are
grouped by the first instance argument of their type, by the constant that heads it as far as 16
bits tell it apart, and within that by the whole argument as far as 20 bits do. Such declarations
use the same projections and conversions even in different namespaces. The groups come in the order
in which the names first lead to them, those without an instance argument come last, and within a
group the order of the names stays. Two that share these bits share a group, which changes the
order and nothing else. The search for these arguments looks at no more terms than the file has.

The first thread does little of this itself, because the workers wait for it. The tree of names is
built on a thread of its own while the declarations are registered, and is used only if no name was
added since. Whether sessions may go back is found on another thread, between the last registration
and the moment the terms are frozen. The waiting workers look for repeated declarations and for the
first instances. None of this changes the round or its order.

What does depend on it is whether a check ends. In file order nothing invalid lies before what a
thread checks, up to the earliest invalid declaration. In another order a check can meet an invalid
declaration that nobody has checked yet, and against that one it need not end. So each check gets
2^20 steps. One that takes more is put off (`CheckPostponedException`): nothing is concluded, its
session is dropped, and it is checked again without a limit, in file order, once all others have
passed. There the argument below holds as it stands. No check of Mathlib takes that many steps. The
first invalid declaration of a file may be found later than before.

**Repeats in the last round.** After such admissions the declarations with the kind, type, value and
universe parameters of an earlier one are set aside before the last round
(`ScheduleRestWithoutRepeats`) and are not looked for by each thread. `ConfirmRepeats` compares all
of these again when the round is over, and records a repeat as checked only if the earlier
declaration was. A repeat that the search misses is checked like any other.

The lookup is what makes the property hold; the walk is what makes the lookup never refuse on a
valid file. The walk goes over each term of the file once in the whole run, so it can miss a
constant in one case: the term named it before it was declared. The declaration that term
belongs to is then not valid, and the file is not accepted either way. A withdrawal from the
environment frees names to be declared again, so the end of an admission that is not kept
makes the walk forget which terms it has been over, whether or not anything had been admitted
in it; until 15 December 2026 it did not, and a name registered again after a withdrawal,
under a term walked before it, was left pending and refused when read (found by review;
`ParallelCheckTests`). The driver ends its attempt on several threads at the first failed
admission, so no file reached this.

A scheduled declaration is checked against the ones scheduled with it, which other threads may
still be checking, and one of which may be invalid. Nothing is concluded from that, since one
failed check ends the attempt. A check that runs on against an invalid declaration is stopped
by that declaration's own check. A thread goes through a piece of the round from its first
declaration up, and everything before the earliest invalid one is valid, so the checks before it
in its piece end and it is reached. It is checked against valid declarations only, which is the
position of every check on one thread. When it ends it asks the other threads to stop, which
each of them reads at every step. In the last round that declaration is the first invalid one
of the file, and its check is the single-threaded one step for step. (For a round that is not in file
order this is the pass over the checks put off, above.) In a round before an
admission, an invalid declaration that the admission cannot read may come earlier in the file
and still be pending; the single-threaded check would have stopped there. The check that
decides the round is then the one the single-threaded check makes on the file without the
declarations it does not read. So where a file is rejected on one thread, several threads can
run on without end only if the check of one declaration against valid ones does not end; the
single-threaded check then does not end either on the file made of that declaration and the
ones it reads.

**What a thread sees.** For a round each thread has a fork of the checker (`TypeChecker.Fork`)
on a fork of the arena (`ExprArena.Fork`, `LevelArena.Fork`):

- shared and only read: the arena's node blocks and main intern table; its tables of universe
  lists and literals; the levels; the environment; and the tables derived from inductive types
  (constructors, recursors with their rules, structures) and quotients. They are written only
  by the first thread and only between rounds: the arena, the levels and the environment refuse
  every write while frozen, and a fork of the checker refuses to check once the environment was
  thawed (`Env.Freezes`);
- shared and written while the threads run, with the value kernel only: the table of finished
  checks and the compiled code of loaded terms (both below);
- its own: the terms it makes (their ids start at the next block boundary above the shared ones
  and are interned in the fork's scratch table, as a declaration's terms after a mark always
  were); the levels, universe lists and literals it makes, numbered on from the shared ones and
  kept in tables of the fork's own; every cache including those kept from one declaration to
  the next; the local context, the substitution stacks and all counters. A fork cannot keep a
  term past a mark or roll back below what it started with, because either would write a shared
  table.

Freezing moves the outstanding scratch terms into the main intern table and advances the
scratch boundary to the next id. This is done before sharing the table. Every term and its
children keep their ids, so no memo changes meaning. Looking up an application may skip the
main table when a child is scratch. After the move no such child remains, so a lookup can
still find every moved application, even while writes are forbidden. A later rollback to
an older mark removes moved entries from the main table before their ids can be reused.
Previously freezing left the old boundary in place. A lookup could miss the moved term and
try to create it again.

A fork copies nothing that grows with the file, so making one costs the same for Mathlib as
for a small file; a run makes several thousand. Between rounds a thread's new fork takes only
emptied backing storage from the thread's finished fork of the round before: its node block,
its cleared scratch intern table (when not oversized), and its cleared empty memo dictionaries,
sets and stacks (`ExprArena.Fork`, `TypeChecker.Fork`). Every term-checker cache is emptied
before transfer and the spent fork is permanently disabled, so zero term-checker cached answers
cross a round boundary. The spent fork must be a fork of the same checker (`TypeChecker.Fork`
refuses any other with an `ArgumentException`): the value checker that goes with the storage is
bound to the environment it was made for, and a fork of a checker over another environment that
took it accepted a theorem a fresh fork refused (found by review, 15 December 2026;
`ForkReuseTests`). The driver has one checker and was not affected.

**Cross-round value-store reuse (`LevelArena.ForkReusable` and `RebindForNextRound`).** For
`ValueChecker`, each worker's `ValueStore` is private to that worker thread and carries
`LevelId`s created in its `LevelArena`. When the driver uses `LevelArena.ForkReusable(spent)`
across rounds, fork-owned level ids are tagged with `ForkBit = 1 << 30`, keeping them disjoint
from parent level ids (`0 .. _forkBase - 1`) added between rounds. Before transferring `spent`'s
fork-local level tables to the new round's fork, `HasParentOverlap(spent)` scans every parent
level added since `spent` was created (`[spent._forkBase .. _nodes.Count - 1]`) and verifies
none has the same structural `Key(Kind, A, B)` as an entry in `spent._intern`. By induction on
parent index, parent and fork-local level trees are then strictly pairwise structurally distinct,
preserving hash-consing uniqueness so `LevelArena.LeqCore` (`l == r`) and `Substitute` stay exact.
Only when `ReusedForkLevelsFrom(spent)` is true does `TypeChecker.Fork` call
`spentVc.RebindForNextRound(this, _a, _lv)` to keep the worker's `ValueStore` warm across rounds
(still guarded on every declaration by `order > _lastOrder`, unchanged `builtinsMask`, and a
view that is no smaller); on any parent-level overlap, `ForkReusable` declines reuse and
the worker starts a fresh value session.

**Single-pass sequential scan and parallel chunk decoding.** The CLI uses the single-pass
reader for a bulk load without a resource budget when 256-bit vectors are hardware
accelerated, even with several checking threads. This avoids writing an intermediate
decoded record for each line. It saves instructions but can increase elapsed time.
The single-thread reference also uses this reader on scalar machines. It scans canonical
plain records in place in the streaming read buffer. The default buffer is 2 MiB. Lines
longer than the buffer grow it up to `MaxLineBytes`.

The in-place reader and parallel decoders share `TryScanApp`. For the exact writer's
application prefix, the first digit is at byte 14. With 64 bytes available the scanner
can classify the next 48 bytes without a partial load. Three nonnegative Int32 indices,
even at ten digits each, and the intervening and closing punctuation fit in 45 bytes.
Only bytes between ASCII 0 and 9 qualify as digits. After validating the width and
leading digit, the scanner combines up to eight digits in a word, including a separate
hundred-millions digit for a nine-digit number. A mask zeroes every byte preceding a
short field. Wider fields use the scalar overflow check. The scanner still matches each
delimiter and the final newline exactly. Bytes read ahead from the next record cannot
change where a decimal field ends. A failed scan consumes nothing. The ordinary line
splitter and parser handle other layouts and buffer boundaries. The owner still checks
the line length, index order and references.

When decoding ahead with more than one decoder, raw file chunks (256 KiB per parallel chunk, bounded to
`workerCount + 2` chunks in flight with initial `DecodedChunk(8192)` arrays) are decoded
concurrently by worker threads into per-chunk record buffers containing only parsed integers and
byte slices (touching no shared tables) and applied in strict file order by the owning thread via
ordered completion handoff, preserving identical arena contents, error codes, and line numbers.

**What the workers share while they run.** Two tables, neither of which holds a type, a
value or an equality:

- *Finished checks* (`SharedChecks`). A thread enters a declaration after its check has returned,
  as one 64-bit word with the constant's name and its list of universe parameters. Another thread
  that meets the same type and value terms, kind and parameters at a later place in the file
  takes that check for its own. The word only names the constant; the reader compares everything
  else in the frozen environment. The earlier check may have read constants of its round that are
  still being checked, as any check of a round may, and the same rule holds: one failure and
  nothing from the round is accepted. The first check that throws turns the table off for all
  threads. It is emptied after a failure, a withdrawal, or a rollback of one of its terms. The
  check on one thread that decides a file that did not pass does not read it.
- *Compiled code* (`CodeStore`). A plan or a pattern depends on the syntax of a loaded term and
  on nothing else, and loaded terms are never written again. The first thread that compiles one
  leaves a copy for the others. An entry is published after its code is written, and neither
  changes afterwards. The store belongs to one array of loaded terms, so it cannot answer for
  another file. Only forks use it, and a fork takes back none of the terms below it.

A worker also keeps its own compiled code from one round to the next, for the terms that both
forks share. Code for any other term is removed, since its id may name another term.

**Runs on worker forks.** The CLI retains up to 917,504 values per worker by default,
corresponding to 7,340,032 terms. The value kernel defaults to the same session size on every
worker as on one thread, except on a large file (below). Each worker checks the threshold
between declarations. The [Mathlib census](history/experiment-log.md#where-the-97-million-values-come-from) measured
3.17% fewer value constructions on one worker at this setting. The larger
tables can increase peak memory. To restore the previous defaults, set
both `DIESIS_RUN_TERMS` and `DIESIS_FORK_RUN_TERMS` to 4194304.
The term kernel divides the default term budget among workers. An explicit
`DIESIS_RUN_TERMS` still divides that budget among workers in either kernel, and
`DIESIS_FORK_RUN_TERMS` still overrides the per-worker setting.

*Longer sessions on a large file.* A session that ends makes its worker find again what it knew.
So each worker of a large file makes room at its start for the values of its whole share, the terms
over twice the number of workers, rounded up to a power of two, and at most 4,194,304
(`CheckExport.LongSessionRoom`, `TypeChecker.MostValueRoom`). Its session ends at seven eighths of
that room, so the tables do not grow while it lasts: growing them cost as much as the longer
session saved. What is reserved and never touched takes no memory. The room is halved, down to
sessions of the default length, until two things hold. What all workers fill stays a sixth below
the use at which the collector calls memory scarce, and what they reserve stays a sixteenth below
the limit the collector keeps to, which in a container is three quarters of the container's and
counts untouched arrays too. What is in use already is the largest of the process's own memory, the
collector's last look at the machine, and what `/proc/meminfo` says is not available. A memory
limit or a session length set by the caller leaves the default. A worker that cannot reserve its
room goes on with a session of the default length. The pieces in which related declarations lie
together (`RelatedOrder`) do not grow with it.

With `DIESIS_FIRST_THREAD_STEPS=0`, short rounds come before the last one, some 500 on Mathlib. A worker
clears its table of values after each, all of it, however little a round has used. So its tables
start small in these rounds (`TypeChecker.ShortRounds`), and for the last round it makes a new
checker with the room. With sessions of the default length it keeps one checker for all rounds:
making a second one costs `Init` more than the small tables save.

The tables of a checker of such a file ask for 2 MB pages (`LargePages.AdvisesTables`), as those of
the loader do. They are read at random places, and half of the misses of the translation cache came
from them; without large pages every 4 KB of them also takes a page fault of its own. Each table
asks as it is made, before the next one is: the system gives a large page only where no small one
is yet, and an array begins with a header that the runtime writes at once. Many of these tables are
smaller than 2 MB and lie side by side, so each asks for the whole pages it begins and ends in.
Checking a few small declarations (`TypeChecker.ShortChecks`) or a small file does not ask: it
touches little of a table and would pay for clearing whole pages.

Within a round, when `ForkRunTerms > 0`, a worker fork keeps its scratch
terms and term memos across consecutive accepted declarations on the same fork, just as the
single-threaded checker does for runs of `AddDeclaration` (section 2), under four invariants:

1. **Strictly increasing order and fixed built-ins.** A fork continues an open run only when
   the next declaration has `info.Order > _lastForkOrder` and the exact same bitmask of trusted
   built-ins (`BuiltinsMaskAsOf(info.Order) == _lastForkBuiltinsMask`). If either fails, the
   open run is closed and kept caches are dropped before checking the declaration, so nothing
   learned at a later order or with a later built-in can answer for an earlier declaration.
2. **Untouched arena and no absent lookups.** Continuing requires `ArenaIsAsTheRunLeftIt()` and
   that the previous declaration encountered no absent constant (`!_absentRead`), matching the
   single-threaded run invariant. Any failure, budget stop or exception rolls back to the run
   mark and empties all term caches.
3. **Per-declaration negative-equality and step-budget isolation.** Each declaration continuing
   a fork run increments `_declaration`, clears `_argumentFailures` and resets `_earlyStepsSpent`
   so negative `IsDefEq` entries and early-argument step allowances never cross declarations.
4. **Closure before thaw.** Every worker closes any open fork run (`FinishFork`) in a `finally`
   block before the round ends and the shared arena and environment are thawed, and `TakeStorageOf`
   closes and clears any spent fork before reusing its empty containers.

**Handing out a round.** Adjacent declarations share terms, and what one thread found about them
another would find again. So with the value kernel each worker takes its whole share of what is
left as one consecutive piece (`RoundPieces`). In the last round, which holds most of a large
file, a worker with nothing left takes the back half of the longest piece still open. Where admissions run ahead
of the checks, the pieces of the last round are measured by the terms of their declarations and not by their number. The rounds
before it are too short to gain from that. The term kernel takes a quarter of a share, at most 16
declarations, and halves nothing. `DIESIS_FORK_CHUNK` sets an explicit maximum for either kernel.

`CheckExport.TryClaimRange` advances the shared index from the observed start to the exclusive end
with a single compare-and-exchange, and a worker that loses the race recomputes both endpoints. An
open piece is one 64-bit word, its first index above its end, and changes by a compare-and-exchange
too. An index leaves a piece once and never comes back, so none is handed out twice or lost. The
driver waits for all workers and accepts a round only when as many checks passed as it has
declarations. Each worker alone owns its caches. When a piece starts at a lower place than its last
declaration, it begins a new session unless the round may go back, as invariant 1 above asks.

The first thread checks a small round with the checker that admits. That checker has the whole
environment in view and keeps types and equalities from one admission to the next; for a
registered declaration it is set to the declaration's place as a fork is, what it kept is
dropped before the check and again after it, and it then sees everything once more.

A declaration is checked as it would be at its place in the file. Constants get an order when
they enter the environment (`ConstantInfo.Order`), and for the check of a declaration:

- its type and value may name only constants of smaller order, the structures of projections
  included (`RequireDeclaredBefore`, a walk over the terms that reads no cache); it may not name
  itself;
- a constant of the same or greater order does not exist when looked up (`FindConstant`), so a
  later one reached through an earlier, invalid declaration is not found either;
- a built-in is trusted only if it was admitted before (`ViewAsOf`): numerals, string literals
  and the arithmetic on them are available exactly from the declaration on that follows the
  built-in's own. The environment is frozen while forks are in use, so no built-in is admitted
  then: from the place of the last one on, a fork trusts all and does not look again;
- the test for constants that were not scheduled is left out when none is pending, as in the last
  round. The count behind this can be too high, which keeps the test, and never too low.

So each thread is the single-threaded checker run over the file with the declarations it does
not take admitted unchecked, which is what the manifest gate already does for declarations a
manifest vouches for (section 9.5). Its caches hold only what such a run would have put there:
each thread takes the declarations of a piece in increasing file order and starts a new session
when a piece lies before the one it had.

**Why acceptance is the same.** The check of a declaration reads its own terms, the records of
the constants they name, and through those the records of earlier constants; with the three
rules above it reads nothing else. If every check passes on N threads, then by induction along
the file the single-threaded check passes too: when it reaches a declaration, everything before
it has been admitted with the same record that was registered, the declaration names only
those, and the check reads the same things and gives the same answer. The same induction read
backwards gives the converse. A declaration that is checked against an earlier one that is
itself invalid proves nothing, and nothing is concluded from it: one failed check and the file
is not accepted here.

One qualification, and it is new with the early comparison of arguments (section 3). The
induction needs the check of a declaration to give the same answer on a thread as on the single
thread. A check is a function of what it reads in every respect but one: the allowance for early
comparisons is counted in steps, and how many steps a comparison takes depends on the types and
equalities the checker has kept from the declarations it checked before, which are other
declarations on a thread than on the single thread. So a pair of terms can be compared early in
one run and by the rules in Lean's order in the other. Either way only the rules of section 3 are
applied, so neither run can accept a declaration that is not well typed. But those rules are not
complete, and nothing proves that one route finds every equality the other finds. A file could
therefore, in principle, be accepted on several threads where the single-threaded check, taking
the other route at some pair, fails to find an equality that holds and rejects it. (The reverse
cannot be reported: a failure on a thread sends the file to the single thread.) No such file is
known. The eight libraries and the Arena's tests give the same results both ways, and with
`DIESIS_EARLY_ARGUMENT_STEPS=0` there is no early comparison and no qualification.

**Everything but acceptance.** A check that fails, cannot be finished (stack, numeral size, term
table, memory) or faults, on the first thread or any other, ends the attempt: the other threads
are told to stop (`CheckCancellation`, read at every step), and the file is read and checked
again on one thread from the start. A rejection, a declined file, an internal error and every
line reported about them are therefore the single-threaded check's own. The cost is that a file
that is not accepted is checked twice. A pipe can be read only once, so it is checked on one
thread from the start.

Memory is the one place where several threads can still differ from one, on invalid files
only. Several threads hold more than one does, and a thread that is checking against an invalid
declaration of its own round, in the time before that declaration is rejected, can make terms
the single-threaded check never makes. If the runtime then refuses an allocation, on any
thread and in any round or admission, the attempt ends like any other and the single-threaded
check answers. If instead the operating system ends the process for its memory (a cgroup's
limit, the kernel's out-of-memory killer), there is nothing left to answer: a file the
single-threaded check rejects can end that way on several threads. A caller that must have a
verdict on invalid input within a memory bound uses one thread, which a memory limit
(`DIESIS_MEMORY_LIMIT_BYTES`, section 8) selects by itself.

**What is the same and what is not.** For an accepted file the verdict and every count in the
report about the file are those of the single-threaded check: declarations checked and assumed,
inductive types, recursors identical and equal up to annotations, recursor rules, flag
disagreements, structures, built-ins, the sample theorem and its axioms. The lines about the
run (steps, substitution visits, probe steps, cache hits, depths, memory, time) are sums or
maxima over the threads and differ from the single-threaded run and between runs, because each
thread has caches of its own, starts every round with them empty, and which thread takes which
declaration depends on timing. On Mathlib with 8 threads the steps were 49% and the
substitution visits 17% above the single-threaded run: the single-threaded check keeps terms and
memos across a run of declarations (section 2) and a thread does not. Before there were runs
the two figures were 2.2% and 1.5%.

**Reading on two threads.** With decoding ahead and one decoder the reader splits the file into
lines and reads the numbers out of them on a second thread (`ExportReaderOptions.DecodeAhead`,
`ExportReader.DecodeLines`), ahead of the thread that enters them into the tables. That part
is about two fifths of the time reading takes and needs none of the tables. The decoder
leaves declaration lines intact for the entering thread. The entering thread does what it
does on one thread with what comes out: every line in file order, counted, the term table
sized, the budget asked, the record entered, all by the same code. So the file that is read is
the same id for id, and a file that is refused is refused at the same line with the same error.

Why nothing can race. The two threads share only batches of 4,096 decoded lines, and a batch
belongs to one thread at a time: the decoding thread takes an empty one, fills it and hands it
over; the entering thread reads it, empties it and hands it back. Both handovers go through a
blocking queue, the only synchronisation there is, which orders every write to a batch before
every read of it. The stream and the line splitter are the decoding thread's alone; the tables,
the arena and the line count are the entering thread's alone. There are eight batches, so the
decoding thread waits when it is that far ahead, and the queue is first in, first out with one
thread at each end, so the batches arrive in file order. A fault on the decoding thread (the
stream fails, a line is longer than a line may be) travels in the batch it interrupted and is
raised by the entering thread after that batch's lines, which is when reading on one thread
meets it: an earlier line that is itself refused is still what is reported. However the
reader ends, it has first stopped the decoding thread and waited for it, so nothing reads the
stream after the reader has returned. The check on one thread, which is the reference, reads
on that thread alone, as before; a run with a memory limit is such a check, so lines read
ahead are never outside a budget that is being accounted. The eight batches of 4,096 lines
are the size of a buffer between two threads, not a bound on any file.

**The gate on several threads.** The gate judges a file only after the kernel has accepted all of it, so
it has no part in the rounds. Up to version 1.7.0 any gate option kept the check on one thread. That was
not needed for a correct answer. The gate took the fingerprint of every declaration just before its check, as `--manifest`
needs, because there it decides whether the check is left out. Without a manifest nothing reads a
fingerprint before the end. So the gate now waits until every check has passed (`Gate.cs`). It then asks
that every declaration of the file was entered, is in the environment and is no longer unchecked, and
stops the run as a fault of the checker (70) if not. The driver ends such a run earlier, so this is a
second test of the same thing.

What the report needs is then found on the same number of threads (`AcceptedFingerprints.cs`):

- *Statements.* A statement's fingerprint covers the declarations its type names and those that they
  name. Only these are hashed: 18,873 of 67,292 for all the theorems of `Init`. They are taken in layers,
  each declaration after all it names, and what a layer found is recorded when all its threads have
  ended. A name counts as declared only for a declaration later in the file, as in file order. That
  matters for the constants of a literal (9.3), which a fingerprint covers without naming them. They
  are always hashed, and each before every later declaration.
- *Axioms.* What each constant names is found on the threads. The walk over it (9.2) is the same one.

The report is the one of the single-threaded check to the byte, apart from the time it prints. A check on
several threads that ends in anything but an accepted file never comes to the gate. The check on one thread
then makes the report, with the fingerprints taken as before. `--manifest` and `--write-manifest` need
the fingerprint of every declaration in file order and stay on one thread.

**What still runs on one thread.** Entering the file's records into the tables; the admissions
and the small rounds between them (19.1 of 598.8 seconds on Mathlib with 8 threads on 8 CPUs; the rounds on the
threads before admissions took 100.4 seconds more, during which nothing is admitted); and any run with
a manifest, a memory limit, a ceiling
(`DIESIS_FUEL`, `DIESIS_WORK` and the target ones), `DIESIS_LIMIT`, `DIESIS_STOP`, `DIESIS_TRACE`,
`DIESIS_SHARING` or `DIESIS_CROSSCHECK`: each of those is defined by the single-threaded check,
and the driver says so and uses it. `DIESIS_EARLY_ARGUMENT_STEPS` is not among them: every
thread has the allowance the run was given. Each thread has the same stack as the single-threaded
check, since the stack is the recursion bound (section 7).

**The native build for the Arena.** `scripts/arena-native.sh x86-64-v3` compiles
the four profiles ahead of time from the same source, next to the managed
builds. `scripts/arena-check.sh`, which the Arena calls, runs them for every file and never
looks at how long a file is. It first looks for the instructions they need in
`/proc/cpuinfo` and runs the managed build where one is missing or the list
cannot be read. A checker that fails is never replaced by the other one.
The compiler also reads `src/Diesis.Cli/Native/diesis.mibc`, which says how often
each branch was taken and each call made in a training run
(`scripts/arena-profile.sh`). It decides what is inlined and how the code is laid
out, and has no part in what the program computes. Counts of older code can cost more than
they gain, so `diesis.mibc.source` keeps the hash of the source they were taken from, and
`arena-native.sh` says so if that is not the source it is about to build. The hash of the
profile stands in the compiler's response file. Without it a build in a used folder kept
the program made with the old profile and did not say so.

**The collector.** The driver runs the runtime's server collector, which has a heap and a
collector thread for each processor the process may use but at most eight
(`System.GC.HeapCount`), without background collection and
without the collector's dynamic adaptation (`GarbageCollectionAdaptationMode` 0 in the
driver's project file). Every collection stops all the threads of a round. The adaptation
sizes the young generation from what survives in the small-object heap, and this program
keeps its terms in pinned blocks and its tables in large arrays, so under it the young
generation was that of a small program: a check of Mathlib on eight threads was stopped 80 to
340 times, and without it about 11 times, for 1.2 to 1.6 GiB more peak memory. Much of that
memory was the young generation itself, which the runtime lets grow to 200 MB a heap. From 13
December 2026 the project file limited that budget to 32 MB a heap, which gave back roughly
half of the memory (`docs/performance.md`). Since 1.7.0 it is 64 MB
(`System.GC.Gen0MaxBudget`), and the native build also starts with 64 MB. All of Mathlib now
makes about 300 MB of small objects on eight threads, so no heap fills its budget. The budget is not a bound on what can be
checked; reaching it starts a collection. The `Memory` line of the report says whether the
collector adapts, what the budget is and how many heaps there are, as the runtime reports its
own settings. Without the limit on the heaps a machine with 32 processors had 32 of them, whose
threads spin while they wait for each other. When other programs used all processors, the one
collection in the check of a file with four declarations on two threads took more than 30 seconds;
with eight heaps the whole check took less than one. On one
processor the runtime uses its workstation collector whatever the project file says, and
neither setting changed a run there. No verdict depends on the collector. A run given a
memory limit (`DIESIS_MEMORY_LIMIT_BYTES`) stops when the process reaches it, and the process
is larger than it was under the adaptation.

The tables of 85,000 bytes or more are allocated in the pinned heap, where the terms are
(`LargePages.NewArray`). In the heap of large objects their growth started most of the
collections of a check of Mathlib, because little else is alive there and the runtime allows a
heap to grow by a multiple of what is. A collection walks the stacks, which are deep in some
declarations. A file with fewer than about 27 million terms leaves little alive in the pinned heap too. So
such a run makes one array of 512 MB there, or 1/32 of the memory it may use if that is less. Nothing
reads or writes the array, so it takes address space and no memory, and a run that cannot have it
does without. It changes when the collector runs and no result (`Round35Slot268Tests`).

The same scheme, a complete frozen environment with visibility cut at the declaration's own
position and all mutable state private to the worker, is what nanoda (`Env.cutoff`), con-ron and
con-leche use; con-leche states and proves the acceptance argument (`checkDecls_of_jobs`).
Nothing was copied from them.

## 12. Comparing two exports

`diesis --compare OLD NEW` answers a question neither the kernel nor the gate does: do the theorems
of a library still say what they said? A theorem keeps its text and its fingerprint (section 9.3)
when a definition under it changes, so neither shows that `Sorted l` now holds of every list. The
code is in `src/Diesis.Cli/Compare`. Core and Load know nothing of it.

### 12.1 What an accepted comparison says

Exit 0 says two things:

1. The kernel accepted every declaration of NEW, as `--check-export NEW` would.
2. For every theorem of OLD that was compared, NEW has a theorem of that name whose statement means
   the same, and which rests on no axiom the old one did not rest on, or, with `--allow-axioms`,
   only on the axioms listed.

"Means the same" is defined over what a statement leads to: the constants in it, the constants in
their types, the values of the definitions and opaque constants among them, the constructors and
recursors of the inductive types, and so on to the end. A projection leads to its structure and a
literal to the constants the kernel gives it a type and a value by. The proof of a theorem is not
followed, because any two proofs of one proposition are equal in Lean's logic. Two statements mean
the same if everything they lead to is the same, except for definitions that the kernel proved
equal.

### 12.2 How it is decided

**Reading.** NEW is read and checked by the code behind `--check-export`, which calls the comparison
at the end of a run it has accepted. OLD is read by the same reader and not checked.

**Numbering.** Every name, universe and term of both files gets a number in one table, by what it
is made of. Two terms have one number exactly when they are the same term up to the names and
brackets of bound variables. The table compares the parts themselves and not fingerprints of them,
so no hash collision can make two terms look equal. A declaration's number covers everything it
says except a theorem's proof, a definition's reducibility hint, which only orders the kernel's
work, and the `all` lists. If two declarations differ, they are compared again with universe parameters taken by
position, so that renaming those is no change.

**Differences.** A declaration of OLD is a *difference* if NEW has none of that name or one with
another number. A declaration is *affected* if a difference can be reached from it. An unaffected
one leads to the same things in both files, all the way down, and means the same.

**Rewrites.** A definition may be written another way and be the same function. If everything a
difference uses is unaffected, its old form can be read in NEW's environment, and the kernel is
asked. It is given ordinary declarations to check there: for a type,
`fun (x : Old) => x : Old → New`, and for a value of type `T`,
`fun (P : T → Prop) (h : P old) => h : (P : T → Prop) → P old → P new`, each closed over the
universe parameters. These check only if the two are equal by definition. If they do, the
difference stops counting, and the declarations above it that waited for it are looked at in turn.
If not, or if the kernel reaches the step ceiling, or if the declaration is an inductive type or
has changed its kind, it stays a difference. The report says which of these it was.

**Axioms.** The axioms a theorem rests on are found in each file as Lean's `#print axioms` finds
them. Without `--allow-axioms` an axiom of NEW counts as new if the old theorem did not rest on one
of that name or if that axiom is affected. With it, the rule and the pins are the gate's (section 9.2).

**What is compared.** By default, the theorems of OLD, without private and generated helpers (names
with a number or a part that begins with `_`, and `eq_1`, `match_1`, `omega_1`, `proof_1` and their
like). An export made for named theorems also holds the lemmas their proofs use, and a new proof
may use others. A theorem that is missing in NEW and that served the proof of another compared
theorem in OLD is therefore listed as gone and not held against NEW. If that other theorem is
missing too, it is the one reported as lost. The report counts what was left out. `--all-theorems` leaves
nothing out, and `--target` compares exactly what is named.

### 12.3 Why it cannot accept a wrong proof

- The comparison starts only after the verdict on NEW is final and only if that is accepted. It can
  turn an accepted run into exit 3, or into a stop without a verdict (66, 70, 75). It cannot turn
  a rejected or declined one into anything: that output and exit code are passed on.
- The declarations it hands the kernel come after the last one of NEW, under names nothing in NEW
  uses. No declaration of NEW is checked in an environment that holds them.
- Nothing is reused from an earlier run. OLD contributes no result, only the terms to compare with.
- The other commands never set the hook the comparison uses. `--check-export` tests one null
  reference at the end of a run.

The second claim of 12.1 rests on more: the reader, for both files, the numbering and the walk over
it, and, for rewrites, the kernel. Everything uncertain counts as a change. An error there
can call a changed theorem kept. It cannot make an unproved one accepted.

OLD is trusted to say what you mean, and nothing else. If it holds an invalid proof, the comparison
does not notice, and need not: the claim is that NEW, which was checked, states the same. An old
export that cannot be read, comes from another Lean version, or declares a name twice is refused
(exit 3, `REFUSED`), and so is one with no theorem to compare.

### 12.4 Output

Names and terms come from files that may be hostile. Control characters, characters that change
the direction of text, unusual spaces and line separators are printed as `\u{HEX}`, so a name cannot
begin a line, move the cursor or colour the terminal. Letters that look alike are not marked. Terms
are written in a short form close to Lean's, without implicit arguments; if the short forms of two
different terms are the same, the full forms are shown. If a term does not fit, the report shows the
smallest part that differs.

The JSON report has the schema `diesis-compare-report-1`. It is written for every outcome once the
options are understood. Its `reason` is `accepted`, `comparison-refused`, `baseline-refused` for
an old export that cannot be used, or the reason that `verdict` names, and `compared` says whether
the comparison ran. It has the same bounds as the screen.

| Bound | Value | Override | What happens there | Basis |
|---|---|---|---|---|
| Entries shown of one list | 20 | `--list N`, `--list all` | The report says how many more there are; counts are complete | For reading. No effect on the verdict |
| Characters of one name or term | 200 | `--width N` | Cut with `…` | For reading. No effect on the verdict |
| Kernel steps for each of the proofs that a rewritten declaration is equal | 1,000,000 | `--steps N`, `--steps none` | Counts as changed, and the report says so | A definition that computes something long can keep the kernel busy without end. A million steps took one to two seconds of processor time on a Fibonacci function in unary numbers. With the values of 300 definitions of `Init` exchanged, removing the ceiling changed no answer |

### 12.5 When it reports too much

These are reported as changes although a reader might not call them that:

- a theorem that became an axiom or a definition, or a definition that became `opaque`;
- an inductive type with any difference, a renamed constructor included, because the kernel does not
  compare two inductive types;
- a renamed definition: the old name is missing, and what used it uses another constant. For a
  renamed theorem the report names one that states the same, and still counts it as lost;
- a definition that mentions a generated helper by a name that has moved, such as `foo._proof_2`
  for `foo._proof_1`, unless the kernel proves the two equal;
- a statement that is equivalent by a theorem and not by definition.

It does not report changed proofs, new theorems, or changes in declarations no compared theorem
leads to.

### 12.6 Cost

Both files are held in memory, and the comparison runs on one thread after the check. On 22 December
2026, on a machine busy with other work, with the Lean 4.38.0-rc1 build:

| Export | Check alone | Compared with itself |
|---|---|---|
| `Init`, 68,493 declarations, one thread (middle of three runs) | 11.6 s, 0.57 GB | 16.7 s, 1.08 GB |
| Mathlib, 820,355 declarations, `--jobs 4` (one run) | 81 s, 6.1 GB | 206 s, 14.0 GB |

Memory is the peak of the process. `--steps` bounds each proof apart, so a file with very many
rewritten definitions that compute something long takes correspondingly longer.

### 12.7 Other tools

Comparing statements is not new. Lean's
[comparator](https://github.com/leanprover/comparator) checks that a solution proves the theorems of a
challenge file with the same statements and permitted axioms, and
[leaff](https://github.com/alexjbest/leaff), [lean-cut](https://github.com/DanielSwift1992/lean-cut) and
[LeanDiff](https://github.com/grenadeComing/LeanDiff) list what changed between two versions. Going by
their documentation in December 2026, which is all that was looked at, none of them describes having a
kernel prove that a rewritten definition is still the same one, or doing the whole job on two exports
without Lean.

## 13. Why a theorem rests on an axiom

`diesis --why AXIOM EXPORT` says how the theorems of a file come to rest on an axiom and how many of them
hang on each declaration on the way. The gate (section 9) says only that they do. The code is in
`src/Diesis.Cli/Why`. Core and Load know nothing of it. The report starts after the kernel has accepted
the whole file, through the same hook as the comparison (section 12.3), and cannot change that verdict.

### 13.1 The graph

The nodes are the constants of the file. There is an edge from X to Y when the rule of section 9.2 goes
from X to Y. That rule is stated once, in `AxiomDependencies.Follow`, and the gate and `--why` both
read it there. Each edge keeps where Y is named: in the type of X, in its value or proof, or, for an inductive type,
as one of its constructors. X *rests on* the axiom if a path leads from X to it. Any constant can stand
in the place of the axiom; it is called the subject here. A type and its constructors name each
other, so the graph has cycles. Nothing below assumes that it has none.

### 13.2 What is counted

Turn every edge round and start at the subject. A theorem T rests on the subject only through X exactly
when every path from the subject to T passes X. In a flow graph this is "X dominates T", and the nearest
dominators form a tree. The theorems that would stop resting on the subject if X did are therefore those
in X's subtree, X included, and one sum over the tree gives the number for every X. The tree is built by the
algorithm of Lengauer and Tarjan, in time proportional to m log n for n nodes and m edges.

"If X did not rest on it" is not the same as "if X were finished", so the report has two lists.

**Where it enters.** The declarations that name the subject. *Frees* is the number of theorems that stop
resting on it when this one use is replaced by something that does not rest on it, and everything else stays.
If X names nothing else that rests on the subject without X, then removing the use frees X and with it
X's subtree. If X does name something else, X still rests on the subject afterwards, and so does everything above it:
the number is 0, and the report names the other way. Each of these declarations is a child of the root of
the tree, so their subtrees have no theorem in common and the numbers can be added. The rest, theorems
that no single removal frees, are counted below the list.

**What passes it on.** The other declarations with some theorem besides themselves in their subtree. *Frees* is the size
of the subtree: the theorems that stop resting on the subject once X does. X has no use of its own to
remove, or has other ways besides, so there are two ways to get there. Either what X names is freed, or X gets
another proof or value that needs none of it. If X has a nearest dominator D, freeing D frees X, and the
report says "freed with D". Otherwise X rests on the subject in separate ways, and no one declaration
below it frees it. These numbers must not be added: the subtree of D holds that of X.

*Above*, in both lists, is the number of theorems that rest on the subject through X at all, X included. Much above and little
freed means that the theorems there have other ways too.

For a target the report gives a shortest path, found breadth first; the declarations on every path, which are the
target's dominators; and all uses of the subject that can be reached from it. The target is free when
none of those is left.

### 13.3 What the numbers do not say

- Another *proof* of a theorem leaves its statement alone, and in Lean's logic any two proofs are equal. Another
  *value* of a definition can change what the theorems about it say, or break their proofs. The kind
  is shown for each entry so that the two are not confused.
- If the *type* of X rests on the subject, no new proof of X frees it. The report says "in its
  statement", or "its statement rests on it too". The number is then what changing the statement would free.
- A proof still to be written may need lemmas that rest on the axiom. Then it frees less.
- The first entry is the best single step. After it the numbers of the others can grow, because what was
  held twice is now held once. Two uses that hold up everything together each count for little. The
  number above shows this, and `--target` lists both.
- Every theorem in the file counts, generated helpers included, as with `--all-theorems`. An export made for some
  theorems holds only what they rest on.

### 13.4 Finding the edges

Only constants that rest on the subject become nodes. Terms are stored after their subterms, so one pass in
that order marks each term that names such a constant. In an accepted file a constant is declared before
anything uses it, so the answer is known when the pass gets there. A term stored earlier than what it names is left
unmarked and settled by a walk when it is needed. The members of an inductive declaration are settled together. The
edges are then collected from the marked terms alone. With `--jobs` several threads do this, and the report is
the same for any number. The numbers above are found for 64 declarations at a time, one bit each, by passing the
bits along the edges until nothing changes. No walk recurses over terms or dependencies.

### 13.5 Output

Names are made safe to print as in section 12.4. The JSON report has the schema `diesis-why-report-1` and
is written for every outcome once the options are understood. `reported` says whether there is a report, and
`reason` is `accepted`, `target-missing`, or the reason that `verdict` names.

| Exit | When |
|---|---|
| 0 | The kernel accepted the file and the report was made. An axiom that the file does not declare is reported as absent |
| 3 | A `--target` is not declared in the file. The rest is reported |
| others | As for `--check-export`, whose output is shown |

To rest on the axiom is no reason to refuse. The gate's `--allow-axioms` is there for that.

| Bound | Value | Override | What happens there | Basis |
|---|---|---|---|---|
| Entries shown of one list | 20 | `--list N`, `--list all` | The report says how many more there are; counts are complete | For reading. No effect on the verdict |

### 13.6 Tests and cost

`WhyGraphTests` compares every number with a plain search on 375 random libraries with inductive
cycles: remove the use or the declaration, search again, count. Where the subject is an axiom, the gate's own
`AxiomDependencies` counts as well. For the fixture, the proofs were finished in Lean one at a time.
On the exports below, some of the reported declarations were taken out of the environment and the
theorems counted again with `AxiomDependencies`: five on `Init` and three on Mathlib gave exactly the reported number.

Measured on 23 December 2026 on a machine busy with other work, with the Lean 4.38.0-rc1 build and
`--why Classical.choice --jobs 8`:

| Export | Nodes and edges | Check alone | With the report |
|---|---|---|---|
| `Init`, 68,493 declarations (middle of seven runs) | 24,805 and 77,086 | 5.6 s, 1.52 GB | 5.9 s, 1.53 GB |
| Mathlib, 820,355 declarations (mean of two runs) | 521,144 and 4,946,552 | 38 s, 7.0 GB | 46 s, 7.3 GB |

The runs on Mathlib differ among themselves by as much as the report adds. Timed by itself, the report took 6.3 s
there with eight threads and 12.4 s with one. `--list all` counts what is above every entry and takes longer.

## 14. Checking only what changed

`diesis --changed EXPORT` gives the verdict of `--check-export` and leaves out every declaration that an
earlier run accepted and that is still the same, with all it rests on. The code is in `src/Diesis.Cli/Changed`. The
kernel's part is one method, `TypeChecker.AdmitVouched`, and the driver's is `PartialCheck`.
A plain check uses neither.

A manifest (section 9.5) could do the same, but it costs too much for this: computing the
fingerprints of a library takes about ten times the instructions of checking it. Here no term gets a digest. The record holds
the lines of the accepted export themselves, as tables of numbers, and the two exports are compared directly.

### 14.1 The record

A record is about one export of which this build accepted every declaration. It has

- the kernel build (`KernelIdentity`) and every `DIESIS_` setting of the run except the number of threads, each with the length of its value;
- the SHA-256 of every 64 KiB of the export, and its first line;
- the lines: for a name its prefix and last component, for a level and a term its kind and parts, for a
  declaration its text without the numbers, and the numbers;
- the ids of the constants that the kernel finds by name.

Each 8 KiB of the tables has a SHA-256 in the head of the file, and the head has one of itself. No part of a table is used
before it was compared with its digest. The record of Mathlib has 1.2 GB for an export of 6.7 GB.

A run without a usable record checks the whole export. The kernel's reader gets the file through a stream that computes
the digests of the bytes it hands out. After an accepted run the file is read a second time into the tables, and the digests must be
the same, so the record is of the bytes that were checked. It is written under another name and
renamed when it is complete. No record is written of an export that states a name twice, declares a constant twice or
names one before its declaration, or that has a line in another layout than the exporter's.

### 14.2 The comparison

1. The digests of the export are compared with the recorded ones. Up to the first 64 KiB that differ, the files are the
   same bytes. The common beginning ends with the last declaration that ends there.
2. The rest of the export is read into tables, on several threads. `ExportLines` accepts the exact layout that `lean4export`
   writes and no other. It is not a second reader: the kernel gets nothing from it.
3. Names are matched by their components, levels and terms by their kind and parts, down to the common
   beginning. A hash finds candidates for names. Nothing is taken to be equal because a hash is.
4. A declaration is *changed* if the record has none of its name, or if its line is different once every
   number is replaced by what it stands for.
5. In the order of the file, a declaration that is not changed is *affected* if a term of it names a constant whose
   declaration is changed, affected or not there yet. It is also affected if another set of the constants that the kernel finds
   by name is declared at that point than was in the record, or if one of them is changed or affected.
6. All others are *unchanged*.

Binder names and a let's `nondep` mark are not compared. The brackets of binders are compared for inductive
declarations only. This is what a fingerprint leaves out as well (section 9.3).

### 14.3 The check

The kernel gets a part of the export: the changed and affected declarations, the constants that it finds by name,
whatever these rest on, and every line that the record does not have, needed or not. The lines are copied from the file as they are, and the bytes
are compared once more with the digests of the comparison. The standard reader reads them and the standard driver checks them, on several
threads if asked. Unchanged definitions, theorems, opaque constants and axioms in the part are admitted without
a check. Inductive types, quotients and built-ins are always checked, since the kernel derives rules from them.

If more than half of all terms would be in the part, the whole export is checked instead. Copying and reading a larger part costs more than
is saved.

| The part ends with | Then |
|---|---|
| Every declaration accepted | The export is accepted and the record is replaced |
| A declaration rejected | The export is rejected. The record stays as it was |
| Anything else: a declined declaration, a line that the reader refuses | The whole export is checked |

The same happens whenever something is not covered: no record, a damaged one, one of another build,
another Lean version or other settings, a line in another layout, a gap in the numbers, a name stated
twice, a constant declared twice, or an export that changes while it is read. With a memory limit or a setting that stops, limits or traces
declarations, a record is neither used nor written. Nor is it for a pipe, which cannot be read twice and is checked on one thread.

### 14.4 Why it cannot accept a wrong proof

*Claim.* If the record is what an earlier run of this build wrote, `--changed` accepts an export only if
`--check-export` with this build and these settings does.

*Argument.* Take an unchanged declaration. Its line is that of the recorded one, and its terms are the same. Every
constant that they name belongs to an unchanged declaration that comes before it. By induction over the file its
whole cone is the recorded one. The constants that the kernel finds by name are the same at that
point, and unchanged too. So the kernel would be given exactly the input that it accepted, up to what section 9.6 shows that it
does not read, and the same deterministic program gives the same answer. Every other declaration is checked by the kernel, in an environment that has all of its cone and
all constants that are found by name. What the part leaves out are constants that no term in it names, and the kernel does not look for those.
Duplicate names, which it would look for, are found by the comparison of the whole file. No line escapes the reader, because every line that the record does not have is in the part. The new record then
describes an export of which every declaration was accepted, so the next run can start from it.

A difference that is not one costs a check, never a verdict: the same term stated twice, for example, is not
recognised the second time.

*What is trusted.*
- **The record.** Its digests protect it from accident only. Whoever can write the file can compute them. A manifest pinned by its SHA-256 is the form for a record from elsewhere.
- What section 9.6 trusts of the kernel, except the encoding of fingerprints: which constants it finds by name (the driver
  and the comparison take them from the same function, `CheckExport.NamesKnownToKernel`) and what it does not read.
- SHA-256, for the bytes of the common beginning and of the lines that are copied. `LeafDigests` computes it for eight blocks at a time on processors without
  instructions for it, and is tested against the library's.
- The code in `src/Diesis.Cli/Changed`, `VouchedDeclarations.cs` and `AdmitVouched`.

*The attacks considered, each with a test in `ChangedTests` or `ChangedPartsTests`:*
- **A broken proof.** Changed, so checked and rejected, in this run and the next one.
- **A statement that changed under a proof that did not.** The proof is affected and checked.
- **A proof or a definition under another's name.** The line differs, so it is checked.
- **A declaration moved before what it rests on, or whose basis is gone.** It names a constant that is not there yet,
  so it is affected, and the kernel does not find the constant.
- **A constant declared twice, or under two numbers of one name.** Found in the comparison, against the common beginning too. The
  whole export is checked, and the kernel rejects it.
- **Another `Nat`, or none.** Everything after it is affected, also what does not name it.
- **Flags, hints, parameters, field numbers, literals, levels.** All are compared. One test changes every
  reference and every number in every kind of line in turn.
- **Numbers or an order that make different things look alike.** Numbers are never compared across the files, only what they stand for.
- **A line that no declaration uses and that a full check would refuse.** It is in the part, so the reader refuses it.
- **JSON that two readers understand differently.** Only the exporter's own layout is covered. An export whose lines
  end in CR LF is checked in full every time and gets no record.
- **A damaged, shortened or foreign record.** Not used. A test flips bits all over a record next to an export with a
  broken proof, which is rejected every time.
- **A rejected or interrupted run.** It writes no record, and the one that was there stays.
- **An export that changes during the run.** The bytes that are copied, or read by the kernel, are compared with the digests.

### 14.5 Output

The report counts the declarations that are unchanged, changed, affected and removed, and names them (names as in section
12.4). It says how many declarations the kernel checked and how many it took over. Axioms among the changed ones have a list of their own. If the
record was not used, it says why. The JSON report has the schema `diesis-changed-report-1`. `recordUsed`, `recordWritten`
and `checkedWholeExport` say what happened, and `counts` is there when the record was used. A run that ended
without a verdict has only the verdict's fields.

| Exit | When |
|---|---|
| 0, 1, 2 and others | As for `--check-export`. That no record could be written does not change the exit status |

| Bound | Value | Override | What happens there | Basis |
|---|---|---|---|---|
| Declarations named in one list | 20 | `--list N`, `--list all` | The report says how many more there are; counts are complete | For reading. No effect on the verdict |
| Threads | those of the machine, at most 8 | `--jobs N`, `--jobs auto` | | What the measurements use. No effect on the verdict |
| Part that is checked by itself | half of all terms | none | The whole export is checked | Measured, section 14.6 |

### 14.6 Tests and cost

The main test makes random edits to an export: other proofs, wrong proofs, other definitions, statements
and constants, renamed, removed, moved and new declarations, new axioms, other flags and other numbering, up to three at a
time and one on top of the other. After each step the exit status must be the one of `--check-export`, and the new record must
be the one that a first run writes. It runs with both kernels, one thread and three, on exports with and without a common beginning.
The same was done outside the suite with the native and the .NET build: 606 exports from six sequences of such edits to the fixture, and 48 edits
to `Init`, one on top of the other in four sequences. Both builds gave the exit status of `--check-export` each time, and
rejected every wrong export twice in a row.

Each line that guards a verdict was made wrong in turn: 105 faults, in the comparison, the record, the
selection, the parser, the digests, the run and the hook in the kernel. The tests found every one.

The measurements are in [performance.md](performance.md#checking-again-after-an-edit). In short: a run in which nothing changed
costs the digests of the file, 72 billion instructions and 2.3 s for Mathlib. An edit costs the reading of what
is after it, the comparison, and a part of the export that grows fast with what rests on the change.
For some 14,600 affected declarations of Mathlib the part has 144,000, with 22% of all terms, and such a run is slower than a
full check. The bound of one half is about where a check of everything on top of the comparison becomes cheaper than the part.
A lower one would not make those runs faster than a full check, since most of the comparison is done by the time their size is known.

## 15. Which proofs need a definition to unfold?

`--seal D EXPORT` asks about the terms **already in the export**. Replace the declaration of
`D` by an opaque constant with the same name, universes, type and value. The kernel must still
check the value. Other terms can use the constant, but conversion can no longer unfold it.
This is a stronger test than asking the elaborator to treat a definition as irreducible.

### 15.1 One check, several independent trials

`QuietCheck` runs the ordinary full check. Only its acceptance callback can start a trial.
Rejection, decline or interruption of that check produces no trial results. Each subject
must be a definition whose name the kernel has not reserved. Subjects are tried separately,
in order of first occurrence. They share the original terms and a dependency index.

`SealIndex` visits declarations in file order. It records edges to earlier declarations
in the union of the subjects and their users. The walk is that of
`ExportSide.EverythingNamedBy` in section 12. It includes types, bodies, proofs, projections,
the dependencies of literals and whole inductive families with their recursor rules.
A family counts once. As in section 14, any name in `CheckExport.NamesKnownToKernel`
(including its prefixes) is conservatively a dependency of everything after it. One edge
to the latest such affected record suffices since that record has the preceding edge.
These are potential users. The kernel may never need to unfold the definition in them.

`SealTrial` runs the ordinary declaration loop on the accepting worker with a fresh
environment and checker. It follows those edges to find the users of this subject alone.
With all dependencies unchanged, the very same ordinary declaration already
passed in the full check. The trial can use `AdmitVouched` for it. The altered definition
and each affected ordinary declaration go to `AddDeclaration`. The driver still checks
built-ins, quotient constants and inductive families, including comparison of the
regenerated recursors. A trial cannot write a manifest or a record or call the acceptance
callback. It reads no second copy of the file. A `--changed` record alone supplies neither
the proof terms nor the environment that the trials need.

### 15.2 Continuing after a failure

If an ordinary value fails, the trial asks the kernel to check the type again as the
type of an axiom. Only if that succeeds does it keep the statement as an assumption.
It never installs the failed body. A theorem is already opaque to conversion. Its clients
can therefore be tried under exactly the statement they had before. Dropping a definition
body can itself change conversion. Failures downstream of such a loss go into **possible
fallout**, with one earlier missing body named. This conservative group can include
genuine uses of the subject. The same caution applies to lost opaque values.

A type that fails, a failed family or built-in, or a check that runs out of budget is
**unavailable**. Its users are **blocked** and no claim is made about them. If a reserved
name or a declaration outside the marked set becomes unavailable, the trial leaves the
rest of the file unexamined. Each trial starts again from the original export.

An assumption, unavailable declaration, blocked user or invalid subject always refuses
the request (exit 3), however many other checks succeeded. Exit 0 requires the original
kernel acceptance and success in every trial without any of these concessions. Thus no
trial can turn a bad input into an accepted proof. A report with failures is a repair
list conditional on the indicated assumptions. It gives no certificate for an edited file.

### 15.3 Reading a report

The JSON schema is `diesis-seal-report-1`. `reported` distinguishes a completed report
from an input failure. `failures` lists invalid subjects. `indexSeconds` is shared.
Each entry of `trials` gives the definition, `passed`, the number of dependent records
`examined`, wall time in `seconds`, and how many failed values became `assumptions`.
These arrays have corresponding counts such as `proofsCount`, even with `--list N`.

| Array | Entries in file order |
|---|---|
| `equations` | Failed proofs of an equality with the subject at the head of either side, after initial binders |
| `proofs` | Other failed proofs |
| `definitions` | Failed definitions and opaque values |
| `possibleFallout` | Failed values downstream of another lost body |
| `unavailable` | Declarations the trial could not retain |
| `blocked` | Declarations the trial left unexamined |

The equation test recognises a shape, including many unfolding lemmas. It can group a
handwritten algebraic identity there and miss a lemma behind an abbreviation. No source
provenance is inferred from the name. The report shows the type and, when the kernel
provides live references to a mismatch, both terms. Otherwise it shows the exported
value. These abbreviated renderings play no part in checking. An ellipsis marks a cut.

### 15.4 Comparing with a Lean build

In the [sorting example](../tests/fixtures/compare/before.lean), changing one
`def` to `opaque` at a time in Lean 4.36.0 gave exactly the same failing declarations
as the trials. Counts are by declaration, grouping several errors in the same proof.
The measurements were single runs on a busy machine. Lean took 0.53 s for
`sort` (3 failures), 0.58 s for `insert` (2) and 0.67 s for `twice` (1).
One .NET invocation on the existing export took 1.10 s for all three trials.
For a separate tiny file with a definition `price`, both found the same 3 failures.
Lean was faster there, 0.53 s against 0.99 s.

Here is a case where the lists disagree in both directions.

```lean
def ticket (n : Nat) : Nat := n + 1

theorem fallback (n : Nat) (h : ticket n = n + 1) : ticket n = n + 1 := by
  first | rfl | exact h

theorem looksInside (n : Nat) (h : ticket n = n + 1) : ticket n = n + 1 := by
  change n + 1 = n + 1
  exact h
```

`--seal ticket` flagged only `fallback`. Its stored proof uses reflexivity. When
`ticket` became opaque in the source, Lean chose `exact h` instead and accepted it.
Lean rejected only `looksInside`, at the `change` tactic. Its old proof, `fun n h => id h`,
still checks. Source locations and tactics are absent from the export.

For a separate test of the trial verdict, the exports of three small files (this sorting
example, `price` and `ticket`) were edited directly. For each definition that is not reserved,
just its declaration was made opaque, and `--check-export` ran from scratch, without any repairs. The individual `passed` flags in
the batched reports agreed in all 116 cases, 49 acceptances and 67 rejections.

### 15.5 What it finds in a library

These are measurements from the .NET Release build on exports for Lean 4.38.0-rc1.
Each row is one trial after the shared check and dependency search. “Other proofs”
excludes equations. Failures classified as possible fallout are separate from both
proof columns and the definitions column. The last column counts records left out.

| Library and subject | Examined | Equations | Other proofs | Definitions | Possible fallout | Unavailable | Blocked |
|---|---:|---:|---:|---:|---:|---:|---:|
| Init, `List.reverse` | 9,198 | 19 | 98 | 4 | 13 | 0 | 0 |
| Init, `List.map` | 68,248 | 24 | 3,793 | 16 | 5 | 0 | 0 |
| Std, `Array.map` | 10,885 | 2 | 0 | 0 | 0 | 0 | 0 |
| Mathlib, `Array.map` | 50,309 | 2 | 0 | 0 | 0 | 0 | 0 |
| Mathlib, `Real.log` | 20,794 | 3 | 0 | 0 | 0 | 0 | 0 |
| Mathlib, `Real.sqrt` | 40,373 | 1 | 4 | 0 | 0 | 0 | 0 |
| Mathlib, `Nat.choose` | 42,033 | 13 | 14 | 5 | 16 | 0 | 0 |
| Mathlib, `Complex.normSq` | 23,303 | 1 | 37 | 1 | 350 | 194 | 5,437 |

For `Real.log` the list was `Real.log_zero`, `Real.log_of_ne_zero` and `Real.log.eq_1`.
As a control, a separate edit made `Real.log` opaque and those statements axioms.
An ordinary full check of the resulting export succeeded.

Making `List.reverse` opaque in Init and running a plain check without repairs produced
9,003 failures, 8,923 of them reported as cascades. The trials let the checker
reach the clients of a broken lemma. A definition used throughout the library, such
as `List.map`, can still leave thousands of proofs to inspect.

On a busy host a batch of 10 Mathlib trials took 427.59 s including the full
check on 2 workers and 20.75 s of indexing. Replays ran on one thread each in
turn. `Real.log` took 10.74 s and `Array.map` 7.10 s after setup. A separate plain
check took 165.14 s. Peak resident memory was 8,665,924 KiB for the batch and
5,701,280 KiB for the plain check. These timings include variable contention.

The native build gave the same counts for `Real.log`, `Array.map`, `Real.sqrt` and `Nat.choose`.
These four trials took 57 s together after the full check and 24 s of indexing, on the same busy
host. With eight workers for the full check the peak was 12.7 GB. We take the reason to be that
what the workers used is not given back before the trials.

## 16. A project folder without an export

`diesis` without a file name, in the folder of a built Lean project, answers whether the project's theorems hold.
Nobody has to make an export. Diesis reads the compiled modules (`.olean`) itself, writes in memory the text that
`leanexport` would write for the project's declarations and all they rest on, and hands that text to
the reader and the kernel of section 5. There is still one way into the kernel.

### 16.1 What a PASS says

It says that the kernel accepted every theorem that the compiled modules of the project hold, with everything these rest on,
that the axioms are among `propext`, `Quot.sound` and `Classical.choice` with Lean's own statements, and
that the compiled modules belong to the source files as they are now. The kernel alone decides about the
declarations. The rest of `src/Diesis.Cli/Project` can only keep an answer from being PASS, or add to it.

A person takes a PASS for a statement about the source files, and the kernel sees compiled modules. These are the ways found in which the two can
differ. Each one has a test in `ProjectCheckTests`.

| What happened | Answer |
|---|---|
| A source file was edited after the build, also in a package beside the project | refused, with the file |
| The build failed, or nothing imports a new file of the library | refused, with the file |
| A module was built again and those that import it were not | refused, with the module |
| A compiled file is not the one Lake wrote down, in the project or in a package | refused, with the file |
| A compiled file has no record of Lake, or one of a form Diesis does not know | refused, with the file |
| A module lacks the part with its proofs | refused, with the part |
| One module name in two folders | refused, with both places |
| One name with two meanings in two modules | refused when a theorem rests on it, else named |
| Lean reported an error for a theorem, and something kept the build from failing | refused, with the theorem and its line |
| `sorry`, in a proof or in a definition | refused, with the declaration that has it and the theorems that rest on it |
| An axiom of the project or `native_decide` | refused in the same way |
| An axiom with the name of one of Lean's three and another statement | refused |
| No theorem at all | refused |
| A declaration that was stored without Lean's kernel and is wrong | rejected by this kernel, with name, line and reason |
| `unsafe`, `partial`, `implemented_by`, `extern`, `example`, source files outside of the libraries, compiled modules without a source | named beside the PASS |
| Another version of Lean | declined, with the tool for it, or by name when there is none |

What a PASS does not say:

- Whether a statement means what its author meant.
- Whether someone made the compiled modules and Lake's records by hand. Whoever can write these files can make them agree with each
  other. The records tell a build that is out of date, and they are no protection against forgery. A build
  on a machine of one's own is, as in the GitHub Action.
- Whether a theorem that a macro states is there. The search for left-out theorems reads the text without understanding it.
  It knows `theorem` and `lemma` with a name, outside of comments, strings and quotations. On the 59,340 theorems in the text of Lean's `Init`, `Std` and
  `Lean` and of the 782 modules of Mathlib, Batteries and Aesop tried, it had two false alarms, both by the word `lemma` or `theorem` in other text.
  Both are now left out or only named.

### 16.2 How the project is found

The project is the next folder upwards with a `lakefile`. Its `lean-toolchain` names the Lean, which is looked for
where elan installs it. The packages come from `lake-manifest.json`. Neither Lake nor the lakefile is run. What only Lake
can know, such as a computed folder, is taken from the variables that `lake env` sets, so `lake env diesis` is the way
out where the search fails.

Without an argument every compiled module of the project that has its source is asked about. An argument is a module, with all below it, or a `.lean` file.

Lake's record beside each compiled module (`.trace`) has the hash of the source text, of each compiled file and of what was imported.
`EditedModule` computes them again. The hash is Lake's, 64 bits of MurmurHash, which is made against accidents and not against people.

### 16.3 The reader of compiled modules

A compiled module is an image of Lean's memory: objects that point to each other by address. `src/Diesis.Load/Compiled` reads
the forms of Lean 4.33.1 to 4.38 and refuses any other by its number. It takes nothing in the file for granted:

- Every place, length and count is compared with the size of the file, or of the object it is in, before it is used.
- An object must stand before the one that points to it, which is how Lean writes them. So no walk along pointers can go round, and none needs
  a limit. Every walk keeps its own stack, so depth costs memory and no thread's stack.
- Every object must have the shape its use demands.
- Lean stores a hash in each name, universe level and term. All of them are computed again. So a changed byte
  in a term is noticed, also in Lean's own library, for which there is no record of Lake.
- A module's list of names and its declarations must agree, and an import must not lead back to the module.

A project on Mathlib has thousands of compiled files, more than many systems let a program open. So 200 stay open at most, and another one is opened
again when more of it is needed. It must then have the length and the time of its last change as before. What was compared with Lake's record is compared
once more when it is read later. So a build that runs at the same time leads to a refusal and not to a mixture.

What this leaves open, for Lean's own library alone: side information that the kernel derives itself or does not use
(the list of declarations made together, reduction hints, stated numbers of fields), the kind and name of a bound variable, a pointer
in a declaration's record that leads to another sound term, and up to Lean 4.36 the bits above the lowest 64 of a number, which Lean's hash leaves out.
The kernel checks what comes out of such a change like anything else, so the change can put another valid proof or another well-typed value
in the place of the original, and nothing ill-typed. In a project and its packages Lake's record covers these too.

Lean's rules for what an import means are followed where they matter. Modules are loaded in Lean's order, and of two proofs of one theorem the
last one loaded counts. Two declarations of one name that are not the same theorem are never chosen between.

`CompiledExportTests` compares the text with that of `leanexport` byte for byte, for a fixture compiled by each of the eight
Lean versions. Outside the suite the same was done for every declaration with a plain name in `Std` with the `Init` it imports: the same bytes in the five versions from 4.35.0 on, between 100,372 and 105,122 declarations and up to 598 MB of text.

### 16.4 The answer

One line when all is well, and a second one when something is new since the last PASS (16.5) or a theorem says nothing (16.6). Otherwise the finding comes first, with file and line, and the one thing to do next comes last. The text shows at most eight findings
and eight notes of at most 400 characters. `--all` shows everything, `--json FILE` or `--json -` writes the same facts for a program
(schema `diesis-project-v1`), and `--verbose` shows the kernel's own report.

The [second kernel](second.md) reads the same text in memory, with the time it gets for a file (`--second`). PASS says whether two kernels or one
checked the theorems. If the two do not agree, the answer is DECLINED and names the declaration. At a terminal a line tells the first
kernel's verdict before the second one begins.

| Exit | When |
|---|---|
| 0 | PASS |
| 1 | REJECTED: the kernel does not accept a declaration |
| 2 | DECLINED: no verdict, for example for another version of Lean |
| 3 | REFUSED: not everything is proved, or the compiled modules are not what the source says |
| 64 and above | As in section 5. 66 when the project is not built or Lean is not found |

| Bound | Value | Override | What happens there | Basis |
|---|---|---|---|---|
| Findings and notes shown | 8 each | `--all` | The answer says how many more there are | For reading. No effect on the verdict |
| Characters of one sentence | 400 | `--all` | It is cut, and shows that it was | For reading. No effect on the verdict |
| Compiled files open at the same time | 200 | none | The one open for the longest time is closed until more of it is needed | macOS gives a program 256 to begin with. No effect on the answer |

### 16.5 Since the last PASS

A theorem can keep its name and mean something else, because its statement or a definition under it was changed. An agent that cannot prove a theorem may do this. After
each PASS, `.lake/diesis/last-accepted.json` in the project keeps what every declaration of the source meant. The next answer says in one sentence what is
new, what is gone, which theorems state something else, and which definition is behind it.

The meaning of a theorem is the statement fingerprint of section 9.3, with one difference: a theorem under it counts by its statement and not by its proof. So
a new proof is no other meaning. The definitions named are those that changed themselves and do not only use another one that did.

The file is not evidence. Anyone who can write to the project can write it. It is read when the kernel is done, it can only add a sentence, and no
verdict, exit status or check depends on it. A file that is missing or cannot be read counts as none. A run that is no PASS leaves it as it is. After a
change of the Lean version only names are compared, because Lean's own library is then another one.

### 16.6 Theorems that say nothing

Two hypotheses that exclude each other make every statement provable. The theorem is true, the kernel accepts it, and it
says nothing. `HypothesisCheck` looks for such theorems among those of the project.

It takes the theorem's own proof apart. Where that proof gets to its conclusion through a contradiction, the same steps are put together
again with `False` as the conclusion: the argument of `False.elim`, the two of `absurd`, a case distinction in which every
case ends that way, or something derived under a binder without using it. What comes out is given to the kernel as
a theorem `∀ hypotheses, False`. Only when the kernel accepts it is anything said. So a wrong step in the search costs a warning
and never makes one.

Left out are

- theorems that conclude `False`, which are refutations. The kernel is asked whether the conclusion is `False` by definition
- theorems whose conclusion is a variable of their own, as in `x ∈ [] → P`. They are there to be used with a contradiction
- theorems that rest on `sorry` or on an axiom that is none of Lean's three. The contradiction could come from there

Silence means nothing: a contradiction that the proof does not use is not found. The verdict stays PASS and the exit status 0, because
the theorem holds. The first line says how many theorems say nothing.

| Bound | Value | Override | What happens there | Basis |
|---|---|---|---|---|
| Kernel steps for each question | 1,000,000 | none | Nothing is said about the theorem | As for a question of `--compare` (section 12) |

### 16.7 Tests and cost

`CompiledExportTests` compares with `leanexport`, `CompiledDamageTests` changes compiled files, `ProjectCheckTests` has the table of 16.1,
`LastAcceptedTests` and `HypothesisCheckTests` have 16.5 and 16.6, and `SourceScanTests` has the search in the text. They run on a small project
(`tests/fixtures/project`) that each of the five Lean versions compiled, so they need no Lean.

Outside the suite, 59,104 random changes of bytes, bits and pointers were made in that project's compiled modules, without Lake's record, in all five versions, and
each result was given to the kernel for that version. None ended in a crash. The reader refused 41,886. 17,053 left the export as it was or changed only names of bound
variables. The kernel rejected 108. It accepted 57: in 41 only side information was different, 14 lacked a constant, one had one more, and in one a theorem had another valid proof of the same
statement. None had another statement or definition.

A plain `--check-export` does the same work as before (the exact count of instructions for a sample from Mathlib went from 10,746.8 to 10,746.9 million, 0.001% more). With two processors the answer for a small project takes about two seconds of processor time and 130 MB
of memory, and for one that imports two parts of Mathlib and rests on 4,933 declarations eight seconds and 570 MB. With 64 processors the second one took up to 30 seconds of processor time and 800 MB, because
.NET then collects with 64 threads. Most of the memory is the files, of which the pages of 4 KB that are needed stay there.

## 17. One tool for all Lean versions

The rules of the kernel differ between Lean versions, so a kernel is compiled for one version (`docs/lean-versions.md`) and there are
four. The tool `Diesis` holds them unchanged, each in a folder `kernels/VERSION`. `src/Diesis.Tool` finds out which Lean a command is about, loads
that kernel's assemblies and calls its program in the same process. It has no part in the verdict.

The version comes from the first line of the export, or in a project from the header of Lean's own `Init.olean`. The
chosen kernel reads the same place again and declines what is not of its version, as it always did. So a wrong choice costs a verdict and
cannot make one. When nothing says a version, or one that has no kernel, the kernel of 4.36.0 answers, and says why it gives no
verdict.

An export names its version itself. Whoever checks an export from somebody else may not want that the file chooses the rules. `--lean VERSION` sets the kernel,
and an export of another version is then declined. The kernel of 4.36.0 also reads files of earlier versions, and has a rule more for some of them. So the tool
tells the kernel which version was asked for (`LeanProfile.AskedFor`), and the kernel takes no other. There are two exceptions. `--arena-export` is for the files of the
Lean Kernel Arena, some of which name an old version, and `--lean` then says by which rules they are checked. `--show` only prints and gives no verdict, so it reads every version.

Every kernel has assemblies of the same names, so each is loaded into an `AssemblyLoadContext` of its own, from its folder and from no
other place. A missing file is an error and not a reason to look elsewhere. The kernel's digest, which manifests and reports carry, is that of the files in this folder.
It is the same as in the tool `Diesis.Lean.VERSION`, because both are packed from one build. `scripts/pack-nuget.sh` compares them after installing both.
The package has 4.0 MB, and the one for a single version 1.0 MB. Starting through the tool costs too little to see in the time of a small check.

## 18. A server for agents

`diesis mcp [FOLDER]` serves three tools over standard input and output, by the Model Context Protocol. `ToolServer` has the protocol: one JSON message a
line, `initialize`, `ping`, `tools/list` and `tools/call`, and the notice that cancels a call. It is written with `System.Text.Json` and nothing else. `ProjectTools`
has the tools.

| Tool | What it does |
|---|---|
| `check` | Section 16, for the project or some modules of it |
| `try` | Checks the theorems of one compiled file that is not part of the project |
| `about` | Says what a constant states and rests on, and checks it. Below a theorem that is not proved, names the open proofs and axioms of the project it needs |

Every answer is a short text whose first word is the verdict. PASS is said of theorems alone, and only if each one named rests on nothing but
Lean's three axioms. A definition or an axiom gets the words NO THEOREM. What each theorem states is written out from the terms the kernel had. So an answer cannot be about
something else than it shows.

An agent waits for each answer, so the [second kernel](second.md) is asked only if a call of `check` has the argument `second`, a time as for `--second`. With it everything is read and checked anew, as by the command. Without it a PASS ends with a line
that says so. For `try` and `about` it is not asked. Their answers say that one kernel checked the theorem.

The server reads the folder it was started with, the packages of that project and its Lean. It refuses a path outside of the folder, starts no program and opens no connection.
Lean has to compile a file first: `lake env lean -o Try.olean Try.lean`. If the source is newer than the compiled file, the answer is REFUSED.

### 18.1 What is kept between two calls

`ProjectSession` keeps one session (section 5.2) whose base is what the project uses of its packages and of Lean. The project's own modules change all the time, so their constants
travel with each question and are checked with it. What comes from outside is left out of a question if the base has it from the same file. The file must be the one the base was read from: the same path, length and times,
asked of the open file, and the same record of Lake's beside it. If one is another by now, the whole base is given up.

The first question makes the base, from what this question needs. A later one can need more. Then the rest comes with the question and is checked there. Once more has been checked in this way than the base
holds, a new base is made with everything asked for so far. So no size has to be guessed, and at most about twice the work is done that a complete base would have needed from the start.

A rejection is never taken from the base alone. The base can hold a name from a module that the file in question does not import, and there the file may use the name for something of its own. So after a rejection the
question is checked once more as a whole export without the base, and that verdict counts.

`check` uses the same base, and what is kept can only help it to say PASS sooner. The project's own declarations are read from their files and checked at every call. So are the comparison of source and compiled file and
Lake's records, those of the packages by the hash of each file, before anything of the base is used. If the project is not accepted on the base, or the base itself is not, or a package is not as its record says,
or the project has more declarations of its own than the base, all of it is checked from nothing, and only that check says what is wrong.

| What is kept | Known by | Given up when |
|---|---|---|
| The constants of packages and of Lean that were asked for, checked by the first kernel | of each compiled file they were read from: path, length, time of the last change and, where the system tells it (Linux does not), time of making. Of each module: the content of Lake's record, which has the hashes of its files | one of these is another one for a file that a call loads |

Nothing else is kept from one call to the next: no verdict, no declaration of the project and no answer. Someone who changes a compiled file and sets its times back is not noticed by `try` and `about`, nor by `check` if there is no record of the file, as for Lean's own. A `check` with `second` or the
command `diesis` starts from nothing and keeps nothing.
