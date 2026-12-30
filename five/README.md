# A common seven-column end region for widths 6k and 6k + 4

The [five-row proof](../general/note.pdf) brings both width classes to the same last seven columns. This note proves the terminal lemma for either class and checks the separate 5 × 6 base case. The local verification uses only Python 3.10 or later. From the repository root run

    python -I -B five/check.py

Coordinates start at 1. In the text, 32 means (3,2). Columns with two digits are written in full. Letters P and N refer to the player to move. A legal move after the opening is any nonempty subset of the current frontier B. The remaining unoccupied vertices are W. Adjacent B vertices need no edge between them.

## Why a virtual move suffices

Let a legal move D expose the new frontier F. Suppose every subsequent move meeting F leads to an N position. If the position just after D is P, D wins. Otherwise some move T from it leads to P. By hypothesis T avoids F. Hence D and T can be played together in the original position. This proves N there. The argument does not prescribe D as the whole actual move.

Along a path of virtual markers, the opponent must therefore be considered only when meeting the new frontier. Two consecutive diagonal markers have two common neighbors. The previous marker already exposed both. The next diagonal marker covers the remaining two possible new neighbors. On reaching a horizontal side, a two-column step on the side covers the only possible new neighbor. The next diagonal step covers the two possible new neighbors after this step. A corner reached diagonally has no new neighbor.

For availability, each opposing turn advances the occupied set by at most one edge from any earlier marker. On a rightward path, the column increases by one at each diagonal step and by two at each horizontal step. On an interval without a horizontal step the row direction is constant. Thus the distance between markers exceeds their index difference. For any fixed occupied set at the starting marker the same strict inequality must hold from each older vertex to each future marker. This suffices to prevent any prior occupation of a proposed marker, even when many cells are played on an opposing turn.

The checker separately settles width 6 by direct recursion after opening at 12. The [initial paths](../general/note.pdf) cover the other cases.

## Terminal lemma

Suppose the latest virtual marker is 51 in the last seven columns. No other stone lies in these columns. Its only possible new neighbors are 41 and 52. **Every opposing move meeting this new frontier leaves an N position**, regardless of earlier stones to the left.

If the move contains 52, use the path 53, 44, 35, 26, 17. At 53 only 43 and 54 can be new. Each later step is diagonal, so the preceding path argument applies. Otherwise the move must contain 41. At this point every stone inside the seven columns lies in column 1 and both 41 and 51 are occupied. Use virtual 42. Its possible new neighbors are 32 and 43.

Write S for any opposing move meeting this latest new frontier. The following cases exhaust S.

* If S includes 12, take 22 as a shared vertex. It is B or occupied. The right piece consists of columns 3 through 7 together with 32 and 52 and the shared vertex when present. No edge crosses the cut except through 22 after edges between B vertices are discarded. In particular 31 is occupied or B because 41 is occupied.
* Otherwise, if 32 was not chosen then 43 was. If 52 is still empty it is an isolated B because 51 and 42 are occupied and 53 is B. Such a position is N.
* In the remaining cases use all still empty cells among 33, 43 and 52 as one virtual move. The move includes 33, now available from 32 or 43. The other cells are available from 42. Its new neighbors are contained in {23,34,44,53}. When 32 was not chosen, both 43 and 52 are already occupied and the new neighbors are contained in {23,34}.

For every reply T meeting this last new frontier, use 13 as the shared vertex. It could not have been occupied because 12 was absent before T. Normally the right piece consists of columns 3 through 7. If 32 was chosen, the left neighbor 22 of 23 is B or occupied, and 23 is also B or occupied. If T contains 23, this crossing disappears as well. In the one remaining case T must contain 34. Now 24 is B or occupied, 33 is occupied, and 23 is B. Put 23 and its edge to 13 in the left piece. This leaves only the shared vertex 13 between the pieces.

The checker enumerates all subsets of the other three cells of column 1 after the first attack containing 41. For each subsequent opposing turn it even allows any empty cell of column 1 as an extra choice, to cover all exposures from outside. This does not change the virtual moves or their new frontiers. The checker verifies each cut, ignoring only B–B edges, and tests that the right piece by itself forces N for every compatible left piece. There are 64 early cases, 36 isolated cases, 12,480 direct tests and 1,408 tests with 23 moved to the left. They use 38 distinct right inputs. If the early shared vertex is occupied, the two pieces are disjoint and direct finite recursion gives N for the right piece. Thus the local assertions suffice by repeated use of the virtual move argument.

## What the local test proves

For independent pieces the game is P exactly when all pieces are P. Play to P in every N piece simultaneously. Conversely every move from a collection of P pieces leaves an N piece. These statements follow together by induction on the number of remaining cells. In particular an isolated B forces N.

For a shared B vertex x the record is (a,C). The bit a says whether some local move including x leaves P locally after x disappears. The set C contains the records after nonempty local moves retaining x. For a shared W vertex x the record is (G,H,C). G contains the B records obtained when the other side activates x, allowing a local pass. H contains those obtained by activating x locally. C contains records of nonempty local moves retaining x as W. An activation by either side pairs H on that side with G on the other. When neither side changes the shared vertex, either or both sides may move. For a shared B, using x wins exactly when both bits are true. Induction therefore shows that equal records are interchangeable. A record certified N against every opposite piece is represented by None and omitted from all option sets.

Two tests certify such a record. First, if a move retaining x has a record componentwise contained in the current one, the piece forces N. Compare bits by 0 ≤ 1. Play that move locally. If the result is P, this suffices. Otherwise a winning reply that changes x or moves locally can be reproduced from the original position by containment. A reply moving only on the opposite side can be merged with the original local move. This proof applies to both sorts of record.

Second, write Z = (0,∅). A B piece of record Z is equivalent to deleting x and that entire piece. Using x or moving locally cannot win, and the remaining options correspond exactly to the opposite piece with x deleted. This follows by induction on the size of the opposite piece. Consequently **Z in H forces N** for a W piece. Make the local activation producing Z. The resulting position has the outcome of the opposite piece with x deleted. If the latter is N, merge any move to P there with the activation. The opposite piece had the same playable cells before the activation, and x is ignored by Z even if the opposite move also exposes it.

All recursive records and finite minimax calls in the checker decrease the number of remaining cells or change the shared vertex from W to B. The unbounded part of the proof is the path and distance argument, independent of finite numerical extrapolation.
