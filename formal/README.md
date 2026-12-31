# LinkStones proofs in Lean

Start with [the theorem statements](LinkStones.lean). They use one-based coordinates and a common definition of the occupied set. The two preprints are [Four-row rectangles](../paper/linkstones.pdf) and [Squares and five-row rectangles](../general/note.pdf).

## Reproduce the check

Use the Lean 4.33.0 toolchain specified in [lean-toolchain](lean-toolchain). Run these commands in this directory.

~~~sh
lake build
lake env lean Audit.lean
lake env leanchecker -v LinkStones
~~~

The package relies only on the Lean distribution. Once that toolchain is available, the commands run offline. The proofs include all finite witnesses. Python, C++ and the preprint files are unnecessary for the build.

[Audit.lean](Audit.lean) prints the main statements, inspects every declaration in the imported proof modules and rejects locally introduced axioms. It allows only `propext`, `Classical.choice` and `Quot.sound` as dependencies. It checks the number of imported proof modules and tests that a missing reply or an empty reply invalidates a certificate. The last command replays the declarations in Lean's kernel. A successful replay establishes the formal statements under these definitions. Mathematical review of the model, interpretations and manuscripts remains open.

## Rules and notation

[Geometry/Core.lean](LinkStones/Geometry/Core.lean) defines `Inside`, `Adj`, `Playable`, `Move` and `Opening`. The second state in a move is the whole successor position. It contains the old position and at least one new cell. Each new cell touches an old stone along an edge. This permits arbitrary simultaneous choices and rules out chaining into an extra cell during the same turn.

`Opening m n p` means that the first stone is on the board and the next player loses. `losing_iff` gives the normal-play recursion. `last_stone` proves that a nonempty valid position has no legal move precisely when the board is full.

## Results

Names below are relative to the `LinkStones` namespace.

| Claim | Lean declarations |
| --- | --- |
| The second player wins on 4 × 1 and 4 × 2. All larger widths have the stated winning opening. | `four_rows`, `Four.second`, `four_opening` |
| Four is the least column bound. Five is the least positive period for a rule starting at width three. | `Four.column_bound`, `Four.period_five`, `Four.least_period` |
| Complete opening lists for 4 × 1 through 4 × 7, with counts 0, 0, 2, 16, 6, 8 and 4 | `Four.Atlas.exact_list`, `Four.Atlas.nodup`, `Four.Atlas.lengths` |
| Classification for 1 ≤ m ≤ n with m ≤ 4 | `narrow`, `Geometry.one_row`, `Geometry.two_rows`, `three_rows` |
| Every opening on either main diagonal of a square wins. | `squares`, `Geometry.square_main`, `Geometry.square_other` |
| The root pair wins on the Cartesian square of a finite rooted tree. | `Geometry.Tree.root_opening` |
| The openings in the five congruence families win. | `Geometry.family_A` through `Geometry.family_E` |
| The first player wins on every 5 × n. The printed six-residue rule holds from width five. | `five_rows`, `five_opening` |
| The 16 distinct diagonal openings win on 8 × 8. Every winning reply after a corner attack includes (2,2), measured from that corner. | `sixteen`, `Eight.mustInclude`, `Eight.cornerReplies8` |

The four-row period lower bound even holds if only the column must repeat. It does not settle the least eventual period when an arbitrary initial interval may be omitted.

## How the finite parts are verified

**Four rows.** [Four/Grid.lean](LinkStones/Four/Grid.lean) proves both directions of the correspondence between grid moves and white and playable masks. A fifth, unused bit separates columns. [Four/Compare.lean](LinkStones/Four/Compare.lean) proves that two local pieces can be interchanged when their moves match in both directions for all admissible exterior exposures. A separate case handles moves made entirely outside. [Four/Verifier.lean](LinkStones/Four/Verifier.lean) checks the local witnesses for this comparison. This gives a direct proof of the substitutions needed here and avoids having to assume the manuscript's general record theorem.

[Four/Program.lean](LinkStones/Four/Program.lean) checks attacks, replies, interface contacts, unused columns and the decrease needed for induction. Each of the 56 families has a reflected copy. [Four/Plays.lean](LinkStones/Four/Plays.lean) encodes the 1,944 responses, and [Four/PlaysFlip.lean](LinkStones/Four/PlaysFlip.lean) handles the reflected orientation. The checker quantifies over every nonempty subset of the playable mask. An exhausted enumeration bound fails the check. [Four/Induction.lean](LinkStones/Four/Induction.lean) extends the proof to arbitrary lengths, using first the tail length and then the family rank. [Four/Results.lean](LinkStones/Four/Results.lean) returns to actual grid coordinates.

[Short/Check.lean](LinkStones/Short/Check.lean) partitions finite attacks by testing individual bits. It checks the 32 short family instances and their reflections through the proof terms in [Short/Results.lean](LinkStones/Short/Results.lean) and its imports. The three-row case has its own [six families and 34 responses](LinkStones/Four/Three.lean) for even widths. The classification for heights one through three is also proved here, although the paper cites earlier work for those heights.

**Squares and five rows.** [Geometry/Reflect.lean](LinkStones/Geometry/Reflect.lean) tracks the foremost occupied column and the allowed rows in that column. A horizontal skip restores a strictly leading stone. [Geometry/Exceptional.lean](LinkStones/Geometry/Exceptional.lean) treats the branch where an earlier stone can reach the first row in time to interfere.

The seven-column proof uses local conditions on white, playable and occupied-or-exposed cells. [Seven/Virtual.lean](LinkStones/Seven/Virtual.lean) proves the step for any compatible exterior. [Seven/Check.lean](LinkStones/Seven/Check.lean) checks complete partitions of the possible attacks. [Seven/Result.lean](LinkStones/Seven/Result.lean) discharges the finite premises of the five-row theorem. The proof uses the combining-moves lemma, so a virtual reply need not itself be an optimal move. The original [38-input computation](../five/check.py) is a separate way to prove the terminal claim.

## Supplementary checks

The original commands above cover the 45 modules of the main proof. The optional target below adds the calculations reported in the two manuscripts, including results previously checked only by the standalone programs. It requires considerably more time and memory. Run one build at a time. A POSIX shell can set the number of Lean worker threads with `export LEAN_NUM_THREADS=1`. In PowerShell use `$env:LEAN_NUM_THREADS="1"`.

~~~sh
lake build Supplement
lake env lean AuditSupplement.lean
lake env leanchecker -v JoinRecords SupportGame Reductions Isolated Choices InterfaceTest Cut4Data Cut4Part0 Cut4Part1 Cut4Part2
lake env leanchecker -v Cut4Part3 Cut4Part4 Cut4Part5 Cut4Part6 Cut4Results Cut5Data Cut5Part0 Cut5Part1 Cut5Part2 Cut5Part3
lake env leanchecker -v Cut5Part4 Cut5Part5 Cut5Part6 Cut5Part7 Cut5Part8 Cut5Part9 Cut5Part10 Cut5Part11 Cut5Part12 Cut5Part13
lake env leanchecker -v Cut5Part14 Cut5Part15 Cut5Part16 Cut5Part17 Cut5Part18 Cut5Results TailCuts RightIndex Terminal0 Terminal1
lake env leanchecker -v Terminal2 Terminal3 Terminal4 Terminal5 Terminal6 Terminal7 CutCensus StripSearch StripIndex StripRun0
lake env leanchecker -v StripRun48 StripRun96 StripRun144 StripRun192 StripRun240 StripRun288 StripRun336 StripAtlas ReplayProof StripFamilies
lake env leanchecker -v CheckFamily8 CheckFamily18 CheckFamily28 CheckFamily33 CheckFamily38 CheckFamily40 CheckFamily42 CheckFamily44 CheckFamily47 CheckFamily49
lake env leanchecker -v CheckFamily51 CheckFamily53 CheckFamily54 CheckFamily55 CheckFamily56 ReplayTotals VirtualPath PrintedTables Illustrations EightSearch
lake env leanchecker -v AtlasData AtlasRanges AtlasRoots OpeningRows0 OpeningRows1 OpeningRows2 OpeningRows3 OpeningRows4 OpeningRows5 OpeningRows6
lake env leanchecker -v OpeningRows7 OpeningRows8 OpeningRows9 OpeningRows10 OpeningRows11 OpeningRows12 OpeningRows13 OpeningRows14 AllOpenings
~~~

[AuditSupplement.lean](AuditSupplement.lean) visits 264 additional modules, checks the transitive axioms of their declarations and rejects three deliberately altered inputs. The replay commands include the submodules under each opening group.

### Shared arguments

[SupportGame](SupportGame.lean) defines finite minimax on an arbitrary finite graph. [Reductions](Reductions.lean) proves that a winning move must take every playable vertex with an effect contained in the exposed set. It proves the more general union condition and its singleton corollary. [Isolated](Isolated.lean) allows any fixed subset of isolated white vertices. [Choices](Choices.lean) proves the selective sum rule, the virtual move principle and activation of a zero record. [VirtualPath](VirtualPath.lean) derives the path criterion from distances expressed by bounded walks.

[JoinRecords](JoinRecords.lean) uses finite trees of private moves. It treats a move on either side or both, containment, deletion, gluing and equality up to repeated or reordered children. [InterfaceTest](InterfaceTest.lean) checks the finite records as a table of references to earlier entries. A zero reference requires a private vertex with empty support. A discarded record needs a witness, while a retained one checks every required move. The bit sets encode membership in the three option fields. The order of the child lists has no mathematical significance.

### Four rows

- [PrintedTables](PrintedTables.lean) matches the 56 prefixes with the five-bit packing used by the inductive proof, applies it to the 56 shortest representatives and gives the general reply in family 14. [StripFamilies](StripFamilies.lean) checks the 32 short bases by their indices, the population table, the opening representatives and the two boards in Figure 1.
- [Cut4Results](Cut4Results.lean) checks the 18 exchanges. The 294,912 comparison count comes from the number of substitutions, edges and external colors. The argument for agreement uses gluing for arbitrary external records. The finite C++ run is a separate cross-check.
- [ReplayProof](ReplayProof.lean) enumerates attacks and validates the reply, normalization, boundary contacts, reductions and destination for each witness. [ReplayTotals](ReplayTotals.lean) sums the two distributions and both application counts. The third path for each attack comes from a search restricted to the printed tables.
- [StripAtlas](StripAtlas.lean) checks all 220 openings through width ten and the ten detached positions used by the replay. Its board packs four bits per column. A full column to the right of a local contact remains available under extension, as in the main proof.

### Squares and five rows

- [Illustrations](Illustrations.lean) checks the path drawn on the 5 by 11 board, the skip, the tail and the distance lists. [TailCuts](TailCuts.lean) checks each virtual move and the separation of the shaded sides. [CutCensus](CutCensus.lean) totals the eight initial subsets and matches the right inputs to [Cut5Results](Cut5Results.lean). All 38 right inputs force a win for the mover against a compatible exterior.
- [EightSearch](EightSearch.lean) packs every simultaneous attack on one position into bit planes. The all-zero attack is excluded. If an empty support remains, the attack cannot win. Otherwise the witness isolates a component, gives a nonempty exposure and tiles its successor with previously checked losing components. Unused white vertices may be disconnected. Every omitted black support must be generated by singleton effects. Translation and reflection preserve adjacency, and no interacting edge may run between the pieces.
- [AllOpenings](AllOpenings.lean) covers indices 0 through 6792 without gaps. [AtlasRoots](AtlasRoots.lean) checks the ten symmetry representatives and all 21 replies after a corner attack. The diagram has 32 winning cells. Each of the three attacks has one winning reply.

### Interpretation

The finite checks evaluate explicit recurrences and certificate predicates in the kernel. Matching the packed board conventions, the interpretation of the records and the printed figures to these predicates still requires mathematical review. The large encoded strings supply data to elaborators. Their output is checked by the kernel. The C++ and Python implementations are separate experiments. Neither paper resolves all rectangles with both sides at least three.

The formalization proves the stated game results. It takes different routes through some intermediate lemmas and does not certify the implementation of the search programs. A human proposed the research exercise. AI tools developed the proofs and the accompanying code. The manuscripts and the formalization await human review.
