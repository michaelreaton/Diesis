# Diesis: design as built

This describes the code in this repository as it stands, for a reader who writes proof kernels. It
states what each part does and where it differs from Lean's own kernel as far as we know. Things
that were planned and not built are listed once, at the end. Measured results are in the README.

## 1. Projects and what each is trusted for

| Project | Lines | Role | Trust |
|---|---|---|---|
| `src/Diesis.Core` | 8,585 | Term and level storage, substitution, the type checker, inductive types, recursors, the environment | A bug here can accept a false theorem |
| `src/Diesis.Load` | 2,238 | Reader for `lean4export` NDJSON | Builds the terms the kernel checks. A reader bug can change what is checked, and the kernel re-checks everything it is handed |
| `src/Diesis.Cli` | 3,041 | The `diesis` executable: runs a file through the kernel, compares recursors, reports the verdict | Decides the exit code, so it is trusted for the verdict on a file |
| `src/Diesis.Ref` | 733 | A second, naive checker used to cross-check Core | Not trusted, and shares Core's inductive metadata |
| `tests/Diesis.Tests` | 8,183 | xUnit tests, 308 test methods | Not trusted |
| `bench/Diesis.Bench` | | BenchmarkDotNet microbenchmarks of the arena | Not trusted |

Line counts are physical lines of every `.cs` file outside `bin` and `obj`, comments and blank lines
included (`cat | wc -l`). About 750 lines of `Diesis.Load` (the nested recursor plan and container
certificate classes) and the method `AddTrustedFamily` in Core belong to an older way of handling
nested inductives. The checking path no longer calls them. Only the `--show-inductive-block`
diagnostic command and their own tests do.

All projects target `net11.0`, with the SDK pinned in `global.json`. Core, Load, Ref and Cli have no
package references. Tests reference xUnit and the .NET test SDK, and Bench references BenchmarkDotNet.
`AllowUnsafeBlocks` is false everywhere. Warnings are errors, with the `latest-recommended` analyzer
set. Core uses no LINQ, reflection or serialization, and nothing enforces that mechanically. The CLI
is marked AOT-compatible.

## 2. Terms and levels

**Terms.** An `ExprId` is a 32-bit index into an `ExprArena`. A node is a 20-byte struct with no
managed references: a kind tag, binder info, four trait flags (has free variable, has metavariable,
has level parameter, has level metavariable), the loose bound variable range (one past the largest
loose de Bruijn index, zero when closed) and three 32-bit operands. Nodes live in fixed-size blocks,
so the store grows without copying and the garbage collector never traces into it.

Terms are hash-consed through an open-addressed table of node ids with linear probing and a 70% load
factor. The key is the tag, the binder info and the three operands. Binder names are kept in a side
table and are not part of identity, so equal ids mean equal terms up to binder names. Binder info is
part of identity, and definitional equality does not look at it. Constant level lists, literals and
binder names live in side tables addressed by index. A parallel array holds, for every node, one
past the largest free variable id below it.

Flags, the loose range and the largest free variable are computed from the children when a node is
built, so none of them needs a traversal later.

**Levels.** `LevelArena` hash-conses `zero`, `succ`, `max`, `imax`, parameters and metavariables.
`Normalize` rewrites until the second argument of every remaining `imax` is a parameter. `Leq` then
decides `a ≤ b` by case-splitting each such parameter into zero and successor on both sides at once.
This is a complete decision procedure for level inequality. Lean's kernel uses an incomplete
normal-form comparison, so Diesis can accept a universe equation that Lean rejects. We have not
measured how often that happens in practice.

**Locals.** The checker is locally nameless. Entering a binder allocates a fresh free variable whose
type is stored in a per-declaration list. Free variable ids only grow within one declaration.

**Substitution.** `Subst` implements instantiation of one, two or many bound variables, lifting, and
abstraction of free variables as one generic traversal with explicit work and result stacks. It does
not recurse on the CLR stack. A subterm is skipped when its loose range (for instantiation) or its
largest free variable (for abstraction) shows there is nothing to do. After 4,096 node visits a
traversal starts memoising on (node, depth) so that shared subterms are visited once.

**Scratch.** `AddDeclaration` marks the arena before checking and rolls back to the mark afterwards,
on success and on failure. Every term created while checking a declaration is discarded, and the
caches keyed by term id are emptied at the same point. Inductive declarations are not rolled back,
because their recursor types must persist.

## 3. The checker

**Admission.** `AddDeclaration` rejects a name that already exists, a repeated universe parameter,
and a universe parameter used in the type or value that the declaration does not list. It requires
the type to be a type and, for a theorem, a proposition. When there is a value, it infers the
value's type in full and requires it to be definitionally equal to the declared type. Definitions
and theorems must have a value. Axioms have none. An `opaque` constant has its value checked and is
never unfolded afterwards.

**Inference.** Every application checks every argument against its binder domain; there is no
unchecked inference mode. Application spines and lambda and pi telescopes are processed with loops.
`let` is checked and then inferred by substituting the value. A literal has type `Nat` or `String`,
the constants of those names in the file.

**Weak head normal form.** `WhnfCore` applies every rule except delta, in this order: zeta; beta
with the whole argument list substituted at once; projection at the head of an application; iota;
projection of a constructor application; the quotient rule; `Nat` arithmetic. `Whnf` repeats
`WhnfCore` and then unfolds the head constant if it is a definition or theorem, until neither
applies. `Whnf` results are memoised for the current declaration.

Iota reduces the major premise with `Whnf`. A `Nat` literal major premise is rewritten one
constructor deep and a string literal is expanded. For a recursor with the K property, a major
premise that is not a constructor application is replaced by the constructor applied to the
parameters taken from its type, after checking that the types agree. For a structure that supports
eta, a major premise that is not a constructor application is replaced by the constructor applied to
its projections, unless its type is a proposition. The reduct is built from the minor premise and
the constructor's fields. The induction hypotheses are built at reduction time by inferring the type
of each recursive field. Lean instead instantiates a rule right-hand side stored with the recursor.

**Definitional equality.** `IsDefEq` first compares ids, then consults a memo that holds positive
and negative answers for the current declaration. Otherwise, in this order:

1. `WhnfCore` on both sides, without delta, then compare ids again.
2. A shortcut for `Nat.add` chains whose right-hand tails are numerals (below).
3. Two sorts: level equivalence.
4. Two pi types or two lambdas: domains, then bodies under one shared fresh variable.
5. Eta: a lambda against a term whose type reduces to a pi type.
6. Two literals by value. A `Nat` literal against a non-literal is rewritten one constructor deep.
   A string literal against a non-literal is expanded to `String.ofList` of its characters.
7. Two projections of the same field of the same structure: compare the projected terms.
8. Structure eta: a constructor application of a structure against another term of that structure
   type, which is replaced by the constructor applied to its projections. Not applied when the type
   is a proposition, and not to recursive structures.
9. Two terms of a structure type whose constructor has no fields are equal.
10. Proof irrelevance: both types are inferred, the first must be a proposition, and the two types
    must be definitionally equal.
11. Lazy delta on the two application spines. With the same constant at both heads and the same
    number of arguments, levels and arguments are compared first. Otherwise one side is unfolded
    and reduced with `WhnfCore`: the one whose head has the greater height, the left one on a tie.
    When neither head can be unfolded, the heads are compared as atoms and then the arguments.
12. Fallback: both sides are reduced with full `Whnf`, and if either changed the comparison starts
    again. This nests at most `MaxFallbackDepth` deep.

Differences from Lean's kernel that we know of: proof irrelevance is tried late where Lean tries it
early; the height that orders unfolding is computed by Diesis as one more than the greatest height
among the constants a declaration's type and value mention, and the reducibility hint in the export
is stored and not used; Lean unfolds both sides when heights are equal; step 2 has no counterpart
in Lean.

**Projections.** `InferProj` requires the value's type to reduce to the named structure applied to
its parameters, instantiates the constructor type with those parameters, and substitutes earlier
fields by projections of the same value. If the structure is a proposition, the projected field must
be a proof, and so must any earlier field that a later field's type depends on.

**Numerals.** Natural number literals are `BigInteger` values from the .NET base library; no GMP or
other native library is involved. `Nat.add`, `sub`, `mul`, `div`, `mod`, `pow`, `gcd`, `beq`,
`ble`, `land`, `lor`, `xor`, `shiftLeft` and `shiftRight` are computed directly when applied to two
arguments that both reduce to numerals. This is the list in Lean 4.36's kernel. A numeral is a
literal, `Nat.zero`, or `Nat.succ` applied to a numeral. As in Lean, the result of `add`, `mul`,
`pow` and `shiftLeft` may not exceed 128 MB, and the second argument of `pow` and of a `shiftLeft`
of a nonzero number must fit 32 bits. Lean reports a violation as an error. Diesis declines the
declaration, because the refusal says nothing about whether it is valid.

Lean applies this arithmetic in full normalisation, and inside definitional equality only to terms
without free variables. Diesis applies it inside `WhnfCore`, to open terms as well. That
difference in placement is one cause of the numeral limits in section 8.

The shortcut in step 2 treats `(x + a) + b` and `x + c` as equal when `a + b = c` for numeral tails
and the remaining terms are definitionally equal. It is only tried when a literal of at least 4,096
is involved, and it can only answer "equal".

These constants, and `Nat`, `String`, `Bool.true`, `Bool.false`, `Char`, `Char.ofNat`, `List.nil`,
`List.cons` and `String.ofList`, are identified by name. The kernel does not check that the file
defines them as Lean's core library does. A file that defines `Nat.add` differently would have the
built-in arithmetic applied to it all the same.

**Quotients.** `AddQuot` admits `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind` only under those
names, with the expected number of universe parameters, at types definitionally equal to the four
canonical ones, and in an order where each constant it is stated in terms of already exists.
`Quot.lift` also requires `Eq` to be an inductive type with one universe parameter, the canonical
type, and `Eq.refl` at its canonical type as its only constructor. The reduction rule fires for
`Quot.lift` and `Quot.ind` applied to a `Quot.mk`.

**Caches.** The `Whnf`, inference and definitional-equality memos are dictionaries keyed by term id.
All are emptied at the end of each declaration, and the first and last also when the environment
grows. A memo that reaches `DefaultCacheEntryLimit` entries is emptied and refilled. This is
deterministic and does not change any answer.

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
- strict positivity: a field's type is reduced, the family may not occur in the domain of any of
  its binders, and where the family occurs in its conclusion it must be a member applied to the
  parameters with indices that do not mention the family;
- all members of a mutual or nested family live in one universe.

**Nested occurrences.** When a constructor mentions the family inside the parameters of an existing
inductive `J`, the application `J As` becomes an extra member of the family whose constructors are
`J`'s at those parameters. Occurrences are collected by walking each constructor type outside in and
left to right. An occurrence is taken whole. When `J` was declared together with other types, all of
them are added in their declared order. The search continues into the new members' constructors.
This is intended to reproduce the order of Lean's auxiliary types. The parameters of a nested
occurrence may not mention the constructor's own fields. No auxiliary type enters the environment:
the member is `J As` itself.

**Elimination.** A family eliminates into every universe when its level is nonzero under every
assignment, judged structurally (`succ`; `max` with such a side; `imax` with such a right side). A
single inductive that may be a proposition also does so when it is a subsingleton: no constructor,
or one constructor whose every field is a proof or is itself one of the indices of the conclusion.
Mutual and nested families never get subsingleton elimination.

**Admission.** The type formers are admitted before the constructors are checked, because the
constructor types mention them. The constructors are admitted together after all are checked, so no
constructor type can mention a constructor (`declare_constructors`). A declaration is admitted all
or nothing: what the kernel admits while checking it is withdrawn, with everything recorded about
it, when a later check fails. `OpenAdmission` extends that to a caller's own checks; the driver uses
it. Withdrawal empties the memo tables. It is the only removal from the environment, and checking
is single-threaded.

**Recursors.** The kernel derives every recursor type: parameters, one motive per member, one minor
premise per constructor with an induction hypothesis for each recursive field, then indices and the
major premise. It is written as Lean writes it: every binder's type has `optParam`, `autoParam`,
`outParam` and `semiOutParam` stripped from its head and nothing unfolded
(`consume_type_annotations`, applied by `mk_local_decl_for`), and the binder annotations come from
`infer_implicit` with `strict` over the whole type. The caller supplies the four names
(`TypeAnnotations`), because the kernel carries no name table; without them nothing is stripped.
The derived type is itself type-checked. The kernel also derives each computation rule as
`mk_rec_rules` states it, `fun params motives minors fields => minor fields hypotheses`, only so
that a stated rule can be compared with it (`RuleMatches`); reduction builds the same reduct
directly. A recursor has the K property when the type is a single inductive in `Prop` with one
constructor and no fields. A type with one constructor and no indices is recorded as a structure,
which permits projections. It also supports eta when no constructor field mentions a type of the
family as written (Lean's syntactic `is_rec`), even where reduction would erase the mention.

**Known differences from Lean.** Lean refuses a declaration whose names use the reserved `_nested`
prefix of its auxiliary types (`check_no_nested_aux`); Diesis builds no auxiliary types and does
not check the prefix. Lean compares a field's universe with the family's by `is_geq`, which is
incomplete; Diesis decides the comparison exactly, so it can accept a field universe that Lean's
check would not confirm.

Recursors are named by the caller. The driver uses `<Type>.rec` for declared types and
`<FirstType>.rec_1`, `rec_2`, ... for nested occurrences.

## 5. The driver

`diesis --check-export <file>` reads the whole file into memory and then checks declarations in
file order. The reader accepts `lean4export` format `3.1.0` only. It parses each record with
`Utf8JsonReader`, rejects unknown properties and references to indices that are not yet defined,
and rejects declarations marked `unsafe` or `partial`. Table indices need not be consecutive.

For an inductive record the driver first checks that the record is consistent: who owns which
constructor, and that every member lists the same family. It hands the declared types to the kernel
and then compares what the record states with what the kernel derived: the number of nested
occurrences, the set of recursor names, and for each recursor its universe parameters, its counts
of parameters, indices, motives and minor premises, its K flag, the constructor and field count of
each rule, its type, and the right-hand side of each rule. Types are compared by identity first and
by definitional equality second. A rule's right-hand side must be the derived term, its binder
types allowed to differ up to definitional equality; its body is compared as a term, never by
definitional equality. A difference is a rejection, and the family is withdrawn: the driver
holds an admission open around the kernel's checks and its own. The kernel still reduces with its
own derived recursors in every case and never uses a stated rule.

The run ends with a line `VERDICT accepted|rejected|declined` and exit code:

- **0, accepted.** Every declaration was checked and accepted.
- **1, rejected.** A declaration was found invalid while everything before it had been checked, or
  the file is not a well-formed export.
- **2, declined.** No verdict. A declaration ran out of a budget, or it failed after a reduction
  guard had stopped short within it, or it failed after an earlier declaration was left undecided,
  or the format version is not one the reader knows.
- **70.** The optional memory ceiling was reached. No verdict.

Checking runs on one worker thread with a 512 MiB stack. No memory limit applies unless
`DIESIS_MEMORY_LIMIT_BYTES` is set. When it is set, the process samples its own memory and also
installs a Windows job object limit or a POSIX address-space limit.

## 6. The reference checker

`Diesis.Ref` re-implements reduction, inference and definitional equality in the plainest way: no
memoisation, no lazy delta (both sides are fully reduced and then compared), no built-in arithmetic
(a numeral is expanded to constructors), and no string literal expansion. It shares the arena, the
environment and the metadata Core derived from inductive declarations: constructor and recursor
tables, which types are structures, the quotient positions. It can therefore catch a wrong fast path
in Core. It cannot catch a wrong recursor, or a rule both checkers misread.

It is run in three places:

- Unit tests (`StructureEtaTests`, `MutualInductiveTests`, `CertifiedNestedIotaTests`) compare
  `Whnf` and `IsDefEq` answers from both checkers on small hand-built terms.
- With `DIESIS_CROSSCHECK` set, after the whole file is checked the driver re-checks every admitted
  constant with it (type is a type, value has the declared type) and prints how many agreed, differed
  or exceeded its budget. This is off by default and is not part of CI.
- With `DIESIS_TRACE` naming a failed declaration, the two terms Core failed to equate are put to it.

## 7. Recursion

`Whnf`, `IsDefEq` and inference recurse on the CLR stack, in both checkers. Each call asks the
runtime whether enough stack remains (`RuntimeHelpers.TryEnsureSufficientExecutionStack`) and
declines the declaration when it does not, so the bound is the stack the thread actually has and
not a count. Lean's kernel bounds its recursion by stack space in the same way. Substitution, the
positivity and occurrence walks, and the reader do not recurse. Level normalisation and comparison
recurse on the structure of a level and are not guarded.

## 8. Limits

"Declined" means the declaration gets no verdict and the file exits 2. "Counted" means the guard
increments a per-declaration counter, and a declaration that then fails is declined, not rejected.

| Limit | Value | Override | When it trips | Basis |
|---|---|---|---|---|
| Reduction and inference steps per declaration | 350,000,000 | `DIESIS_FUEL` | Declined | Guess: 1.14 times the largest need seen in a partial Mathlib run |
| Substitution node visits per declaration | 32,000,000,000 | `DIESIS_WORK` | Declined | Guess |
| Recursion depth of `Whnf`, `IsDefEq` and inference | the thread's stack | none | Declined | Real: the stack of the checking thread, as in Lean |
| Fallback nesting (step 12) | 4 | `DIESIS_FALLBACK` | Fallback skipped; counted | Guess |
| Numeral rewrites per declaration | 65,536 | `DIESIS_EXPAND` | Literal left as it is; counted | Guess: largest observed need is 57,371 |
| Successors folded in one run | 262,144 | `DIESIS_CHAIN` | Fold abandoned; counted | Guess |
| Size of a computed numeral | 128 MB | none | Declined | Lean's rule and Lean's default (`LEAN_NAT_MAX_SIZE`) |
| Second argument of `Nat.pow` and `Nat.shiftLeft` | 2^32 - 1 | none | Declined | Lean's rule |
| `Nat.add` tail shortcut | literal ≥ 4,096; 16 and 64 unfolding steps | none | Shortcut not taken | Heuristic. It can only add acceptances |
| Level comparison steps | 1,048,576 per comparison | none | Declined | Guess. The complete comparison is exponential in the worst case; Lean's incomplete one needs no bound |
| Memo entries per cache | 4,000,000 | `DIESIS_CACHE` | Cache emptied. No effect on answers | Memory |
| Live term nodes | about 751 million | none | Unhandled exception when the intern table must exceed 2^30 slots | Real: one .NET array, 32-bit ids. The failure mode is a defect |
| Bytes in one record | 2,147,483,590 | none | Exit 70, no verdict | Real: largest .NET byte array |
| Worker stack | 512 MiB | none | Sets the recursion depth above | Chosen |
| Process memory | unlimited | `DIESIS_MEMORY_LIMIT_BYTES` | Exit 70, no verdict | Operator's choice |
| Declarations processed | all | `DIESIS_LIMIT` | The rest are "not reached": declined | Diagnostic |
| Reference checker steps per declaration | 20,000,000 | none | Counted as "budget" in the cross-check | Guess |
| Reference checker numeral expansion | 4,096 | none | Same | Guess |

None of the values marked "guess" has a counterpart in Lean's kernel as far as we know. Lean
bounds recursion by stack space and numerals by size, and otherwise runs until it finishes or is
interrupted. The three numeral and fallback guards exist because Diesis's reduction strategy
starts some long computations that Lean's never starts; `Int32.instRxcHasSize_eq` in `Init` is
accepted only because the numeral rewrite limit stops a walk of 2^31 steps.

## 9. Not built

Earlier versions of this document described the following in the present tense. None exists: a
cross-kernel conformance harness and protocol; a binary arena format and memory-mapped loading;
selectable strategies that emulate other kernels; a parallel checking pass; an explicit-stack `Whnf`
and `IsDefEq`; property-based tests, mutation testing, fuzzing of the reader and a mechanised proof
of any component; per-commit benchmark tracking; an analyzer that enforces the API restrictions on
Core; a NuGet package. A JIT-against-NativeAOT comparison exists only as a Windows script and has
not been run on a full library.
