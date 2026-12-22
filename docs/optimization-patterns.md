# Where the checker saves work

The most promising next experiment is to **keep the existing identities of checked values and make the first visit to a group of arguments cheaper**. The checker can often carry the type, value and demand information straight into the next check. Rediscovering the same facts by walking open terms or building another key can cost more than the checks it replaces.

## What survived across rounds

| Repeated pattern | Evidence | Design rule |
|---|---|---|
| Carry a result straight to its consumer | [V5 demand propagation](experiment-log.md#which-parts-paid-for-themselves) cut repeated open evaluation misses from 196,278 to 89,510 on 10k. [Unfolding on the spine](experiment-log.md#unfold-definitions-on-the-application-spine) lets the evaluator consume arguments in place. | Ask what the next operation needs before allocating or revisiting a node. Include any later forced work in the comparison. |
| Keep a cheap identity across contexts | In [Round 23](experiment-log.md#which-inference-visits-can-a-cache-catch), 573,644 expression numbers repeated, yet only 5,604 of 4,300,451 inference calls repeated the more specific tuple after earlier caches. Even this key omitted some guards. | Count repeats after existing caches and with every context dependency. A frequent syntax node can still be a first visit for the checker. |
| Move invariant decisions out of repeated checks | [Compiled binders](experiment-log.md#what-combined-well), [open prefixes](experiment-log.md#open-prefixes) and [Round 21 specialization](experiment-log.md#what-transferred) all change what the inner loop has to rediscover. | Precompute the shape when building a plan. Keep checks depending on prior arguments, substitution, visibility or proof status at execution time. |
| Spend less per event | In [Round 23](experiment-log.md#confirmation), fixed and packed versions both saved 71,344 fuel. One increased instructions by 0.0206% and the other saved 0.0710%. Round 27's two strongest individual changes kept fuel flat. | Include code layout, bounds checks, table probes, cold growth and representation in the search. Measure instructions and check resource limits separately. |
| Follow work across helper boundaries | In [Round 22](experiment-log.md#where-the-work-moved), two reader methods lost 96.74M instructions while two other methods picked up 92.34M. All reader methods together saved 5.47M. | Compare exclusive work across the operation and confirm with the whole uninstrumented build. A disappearing helper may have been inlined. |

Two redesigns tested the limits of reuse against Round 25 on 25k. Typing source terms in place sent only about 8% of argument checks to the value engine. In the profiled closure variant, only 13% had the same type identity and paired structural walks cost 5.56B instructions. Open terms at different binder depths often had different identities. The final enabled build used 12.304B against 4.678B and failed 11 tests, including step accounting. Separately, abstracting arguments to reuse generalized conversions took 6.491B against a fresh 4.678B control. Only about 5,500 of roughly 26,000 successful generalizations were repeats. Both are negative screens. Neither had a 100k instruction replay. Preserve canonical identities and measure the price of constructing a reusable proof before extending either approach.

## How consistent is the evidence?

The [experiment log](experiment-log.md) records the individual decisions. The following cohorts answer different questions. They overlap and cannot be added to give a count of independent experiments.

* The [older ledger](experiment-log.csv) contains 2,228 screens, 136 invalid checkers and 34 calibration rows. Its timing data stays separate from guest instruction counts. The four-input ledgers for rounds [15](round-15.csv), [16](round-16.csv), [17](round-17.csv), [18](round-18.csv) and [19](round-19.csv) contain 126 trials after removing five controls and twelve invalid checkers. Of 88 that improved on all four inputs, 46 used at least as much fuel on the 4.38 input.
* [458 distinct traced sources](optimization-events.csv) survived matching and deduplication in the rounds 20–23 archive. The last round contributed no unique matched row. Among the 276 that saved over 0.25%, **147 created at least as many values** and **71 had identical recorded event histograms**. At a 1% cutoff the counts are 100 and 31 out of 212. Conversely, 16 of 65 regressions over 0.25% created fewer values. Trace equality covers edges, values, uses and shapes. It leaves out instruction selection, untraced branches and other work. These exploratory builds share ancestors and include variants without full correctness checks.
* [35 paired entries](optimization-pairs.csv) from rounds 21 and 23–27 had 33 wins on 25k and 30 on 100k. Of those 30, ten left fuel unchanged and five increased it. In rounds 24–27, 15 of 18 longer wins were smaller than the short screen suggested. The median among those 18 was 0.544% on 25k and 0.365% on 100k. Entries 195, 196 and 205 reversed direction. The prefixes overlap. Selection favors promising candidates, so these fractions cannot predict the success rate of an untried idea.

### What changes when related trials share one vote?

Group the 458 rows by round and exact event signature, then take the median percentage saving of each group. This gives **162 groups**, of which **92** saved over 0.25%. Of those 92, **76 expanded fewer comparisons** and **58 constructed fewer values**. The direction for comparisons held in each represented round, with 20 of 31, 51 of 55 and 5 of 6 respectively. Among the 78 groups saving over 1%, 67 expanded fewer comparisons.

Grouping weakens the apparent case for ignoring allocation. Only 34 of 92 winning groups made as many values or more, compared with 147 of 276 individual builds. In Round 20, many variants shared a large improvement and made slightly more values. In Round 21, 49 of 55 winning groups created fewer. The result depends on which family of changes was explored. Use expansion counts to choose what to inspect, then measure cost. Some winning groups avoided only a few dozen expansions, and 22 groups with fewer expansions still regressed by over 0.25%. Equal signatures can also merge unrelated changes that affect only untraced work. These groups approximate different observed behaviors, not independent trials.

### How to reproduce the counts

The two CSV files use the [frozen Lean 4.38.0-rc1 inputs](arena-progress.csv), one worker and warm Valgrind 3.26.0 guest instructions. Lower is better. For a saving use `100 * (1 - candidate / reference)`. Source and runner fields are digests. The annotated checker supplies the event counts. Separate binaries without the diagnostic counters supply the instructions.

For `optimization-events.csv`, match the same source, sample and fuel between a trace and a fresh measurement, with the same instrumentation as the round control. Omit changed settings, reused measurements, failed runs and sources found in multiple round comparisons. `short` and `ref` are median 25k instructions for variant and control. `same` compares the complete recorded histograms. `signature` hashes the ordered list of edge, value, use and shape histograms with keys sorted. The remaining columns give candidate minus control for created values, fuel, recorded application uses, calls, traversals and expanded comparisons.

For `optimization-pairs.csv`, `short` and `long` are the entrant's 25k and 100k counts. `base25` and `base100` are that round's references. `fuel100` is the difference from the latter's fuel. Require matching runner, source and probe between sizes for each build, use the median of fresh short runs and a fresh long replay, and keep the final selection for superseded entries 184 and 187. Round 22 used different runners and 185 had no comparable finalist. The sample includes losing reader probes. These are comparisons within rounds, even when the starting point changed between rounds.

### Combining changes is part of the experiment

Savings in millions of 100k guest instructions, rounded. The integrated source can include additional work by the lead, repairs and different subsets. The difference between columns cannot identify a causal interaction.

| Round | Best individual | Sum of positive individuals | Measured integrated saving | Integrated total |
|---|---:|---:|---:|---:|
| 21 | 1,483 | 8,377 | 2,941 | 30,496,249,362 |
| 23 | 589 | 1,205 | 1,343 | 27,116,500,186 |
| 24 | 501 | 1,894 | 1,472 | 25,644,134,095 |
| 25 | 59 | 150 | 120 | 25,520,041,033 |
| 26 | 168 | 349 | 380 | 25,140,436,098 |
| 27 | 118 | 212 | 265 | 24,875,231,518 |

Round 27 isolated a useful case. Entries 207 and 208 moved uncommon growth out of fixed-arity insertion and used a vector mask to predict field widths while retaining exact validation. Together they took 24,903,192,330 instructions. Reusing a consumed argument slot (205) and reusing an unfolded value before reduction (206) cost 1,880,772 extra instructions when their standalone deltas are added. Adding both to the pair **saved 27,960,812**. The four-way result gives no separate attribution to 205 or 206. For each promising group, test the whole group and versions with one change removed, retaining the same control. Treat small differences as candidates for repeat builds and alternate layouts.

## What the 100k profiles say

Round 26 was the frozen starting point for Round 27. In a separate one-worker census I counted direct value writes, batched traversal charges and the specialized evaluator paths. The additional argument probes reproduced the original aggregate counts and fuel. The recorded runs include only checked iterations after any prefix the kernel already reused. The profiles describe these exact builds and inputs.

| Measurement | Diesis 1.2.0 | Round 26 |
|---|---:|---:|
| Warm instructions | 27,115,936,629 | 25,140,436,098 |
| Values created | 8,523,634 | 8,517,862 |
| Neutral applications created | 6,071,127 | 6,068,021 |
| Calls from `EvalNeutral` to `Eval` | 13,456,854 | 71,397 |
| Traversal units charged individually | 59,563,183 | 30,205,295 |
| Traversal units charged in batches | 14,168,368 | 36,100,225 |
| `TypeOf` memo hits | 6,171,988 | 5,903,194 |
| `TypeOf` memo misses | 249,901 | 249,598 |

**7.285% fewer instructions accompanied only 0.068% fewer values.** Much of the evaluator work moved to direct argument handling. Single and batched traversal counts cover the instrumented charging sites only. They exclude other transfers and cannot be read as total fuel. The `TypeOf` lookup already hits 95.94% of the time. A new cache would need a measured saving after its key, lookup and invalidation costs.

## Price the next experiment without rebuilding

Run [argument-runs.py](../scripts/argument-runs.py) on the [recorded window counts](argument-runs.csv). It counts opportunities and computes the gross saving each covered step would need to deliver a specified net gain. The successful route is known **after** the original check. Coverage is an optimistic bound for this design and says nothing by itself about how many instructions can be removed.

```sh
python3 -B scripts/argument-runs.py --scope prefix
python3 -B scripts/argument-runs.py --scope later
python3 -B scripts/argument-runs.py --sample 25k --sweep
python3 -B scripts/argument-runs.py --guard 5 --setup 10 --goal 1
python3 -B scripts/test_argument_runs.py
```

Of 13,992,151 steps in 3,962,164 nonempty groups, 12,829,019 passed the outer matcher, 630,636 used the open-lambda route, 125,181 needed conversion against a register and 407,315 missed the binder matcher. A matcher success can include recursive conversion. Of the missed binders, 96,386 had equal type ids after expected-type evaluation, 253,038 went to conversion and 57,891 took other shortcuts.

A through C mean a bound variable checked against a register, flat application or sort. D through F mean an application against those same three domains. Of 10,792,544 shape-eligible steps, 10,509,824 passed the matcher with the demanded value in hand or unnecessary. Each other step breaks a run. Of 5,993,863 adjacent qualifying pairs, 54.28% change shape. Requiring identical neighbors excludes much of the opportunity.

| Policy on the 100k census | Covered steps | Share of all checked steps | Gross instructions per covered step for 1% before overhead |
|---|---:|---:|---:|
| Mixed runs of at least two anywhere | 9,059,427 | 64.75% | 27.75 |
| Only runs starting at the first remaining argument | 7,447,050 | 53.22% | 33.76 |
| Extra runs available by restarting | 1,612,377 | 11.52% | 155.92 |
| Require the entire remaining group | 5,284,657 | 37.77% | 47.57 |
| Require a single shape within each run | 5,042,425 | 36.04% | 49.86 |
| Mixed runs of four or more | 3,911,775 | 27.96% | 64.27 |
| Mixed runs of eight or more | 488,125 | 3.49% | 515.04 |

The CSV holds counts by sample, window width and distinct shapes in the window. The width-zero row stores the total number of checked steps. For minimum width `k`, a maximal run of length `L >= k` contains `L-k+1` qualifying windows and `L-k` windows one wider. Subtract their counts to recover the number of runs, then add `k-1` steps per run to the first window count. Prefix and whole-group counts use their own columns. `later` subtracts whole leading runs from unrestricted runs. No run crosses a group boundary. A separate direct scan of the recorded sequences checked both samples, all 63 nonempty subsets, both shape policies, all four scopes and widths 1–33. All 33,264 results matched.

The cost model uses `(goal% × baseline + guard × all checked steps + setup × qualifying runs) / covered steps`. The illustrative five-instruction guard and ten-instruction setup raise 27.75 to 38.86. Failed attempts can cost more. Even with free guards, 10% needs 278 instructions per covered step and the historical first-place model needs about 731 from this R26 baseline. A run can contain very little removable work. Measure actual exclusive costs before budgeting a large rewrite.

## Experiments in order

1. **Specialize the leading run inside the existing checked loop.** It reaches 82.2% of the unrestricted opportunity. Try the three shapes `CDE`, then `CDEF` and all six. In the unrestricted sweep the first two sets cover 4.69M and 6.37M steps. Keep dependent checks in order and preserve the exact progress on a miss. Never execute a successful check twice, charge twice, skip a guard, or carry a stale reference across allocation or recursion. Test invalid first, middle and final arguments, changed scope, absent reads, proof arguments and resource limits. Add restarts only if the measured incremental saving pays for them.
2. **Share the cheap path for producing neutral applications.** `ExecTelePlanUnified`, `EvalNeutral` and `InferAppSpecialized` produced 2,126,535, 1,817,334 and 1,283,060 of 6,068,021, respectively. Target direct transfer of already available operands into the existing interned representation. Test arities one through four and six separately. They cover 4,249,503 and 862,400 creations. Keep hashing, collision checks and growth safe. Price effects on all three producers together.
3. **Profile the residual conversion paths by actual exit.** Of 1,819,684 expanded comparisons with a left application, 1,420,188 shared a head and arity and 475,098 differed only in the last raw argument. The actual `CompareVisibleSpines` population was different. Of 1,081,608 calls, 507,003 already took the last-slot path. Only 268,696 of the remaining 574,605 had one visible differing id. Attribute cost after the proof mask and existing shortcuts. Measure slow conversion and cold reduction separately from successful matcher dispatch.

Use 25k for screening, replay the same runner on 100k, and check the combined winner against the pinned verdicts and both test profiles. Confirm the resource tradeoff on the whole file. Full-file acceptance establishes a verdict. Only a comparable full-process hardware measurement can establish the Arena score. The [previous calibration miss](experiment-log.md#how-much-of-the-miss-comes-from-the-measurement-setup) is large enough to change a projected rank.
