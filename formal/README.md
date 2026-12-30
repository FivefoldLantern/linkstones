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

## Scope

The C++ [8 × 8 enumeration](../general/atlas.cpp) reports 32 winning openings and the unique winning replies in three corner cases. The Lean proofs establish the diagonal subset and necessary conditions on the replies. The complete diagram and uniqueness statements still depend on the enumeration. Neither paper resolves all rectangles with both sides at least three.

The formalization proves the stated game results. It takes different routes through some intermediate lemmas and does not certify the implementation of the search programs. A human proposed the research exercise. AI tools developed the proofs and the accompanying code. The manuscripts and the formalization await human review.
