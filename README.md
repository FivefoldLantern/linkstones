# LinkStones on rectangular grids

Two anonymous, AI-generated preprints on winning openings for LinkStones, an impartial combinatorial game on ordinary grid graphs. The results use finite certificates, induction and geometric arguments. No board wraps around at the edges.

[Fivefold Lantern](https://fivefoldlantern.github.io/) · [Offline index](index.html) · [BibTeX for both papers](citation.bib) · [Citation metadata](CITATION.cff)

## Papers

### Winning openings for LinkStones on four-row rectangles

[PDF, 11 pages](paper/linkstones.pdf) · [Abstract and opening table](https://fivefoldlantern.github.io/papers/linkstones-four-rows/) · [LaTeX](paper/linkstones.tex) · [BibTeX](paper/citation.bib)

On a 4 × n board the second player wins precisely for n = 1 and 2. For n ≥ 3 the first player has a winning opening in the first four columns. The least possible column bound is four. Five is the least period for a coordinate rule valid from n = 3.

| Remainder of n modulo 5 | 0 | 1 | 2 | 3 | 4 |
| --- | --- | --- | --- | --- | --- |
| Opening (row, column) | (1, 2) | (1, 3) | (2, 4) | (1, 2) | (1, 1) |

Coordinates start at one in the top left corner. Sections 3–7 explain the reductions, the shared-vertex argument and the extension to every length. The two appendices give the tables and verification instructions.

### Winning openings in LinkStones on squares and five-row rectangles

[PDF, 7 pages](general/note.pdf) · [Abstract and 8 × 8 diagram](https://fivefoldlantern.github.io/papers/linkstones-squares-and-five-rows/) · [LaTeX](general/note.tex) · [BibTeX](general/citation.bib)

On every square board, every cell of either main diagonal is a winning opening. On 8 × 8 the two diagonals account for 16 of the 32 winning openings. A separate enumeration gives the full diagram. The first player also wins on 5 × n for every positive n. The [seven-column lemma](five/README.md) describes the finite end region in the five-row proof.

The results also cover several infinite families of rectangles. Whether the first player wins on **every** ordinary rectangle with both sides at least three remains open in these papers.

## Formal proofs in Lean

[Proof guide and scope](formal/README.md) · [Main statements](formal/LinkStones.lean) · [Axiom audit](formal/Audit.lean)

With Lean 4.33.0 installed, run these commands from the repository root. The package uses Lean and its standard library. The build needs no external data files.

~~~sh
cd formal
lake build
lake env lean Audit.lean
lake env leanchecker -v LinkStones
~~~

Lean proves the four-row classification, the opening rule and both sharp bounds. It also proves the classification for smaller sides up to four, both square diagonals, the five rectangle families, the tree result and the five-row opening table. The supplementary Lean checks reproduce the full 8 × 8 diagram and all three corner responses. They also cover the tables, figures, examples, port records and appendix data. The [proof guide](formal/README.md#supplementary-checks) explains how to run this longer check and where the mathematical interpretation enters.

## What is checked

From the repository root, use Python 3.10 or later. All six commands use the standard library and run offline.

~~~sh
python -I -B paper/check.py --article
python -I -B paper/check.py
python -I -B verify.py --replay replies.tsv --padding
python -I -B five/check.py
python -I -B general/routes.py --test
python -I -B general/dual.py --test
~~~

1. The [article checker](paper/check.py) reconstructs 56 families and 12 substitutions from the two tables in the TeX source. It finds legal replies to all 1,944 moves and checks 32 bases.
2. The same program checks the supplied [replies](replies.tsv) using [56 families](families.txt) and [18 substitutions](supplement/interfaces.txt), then repeats the check with the 12 printed substitutions. Different search orders can give different legal replies.
3. A [separate implementation](verify.py) replays all replies and checks longer tails. The two implementations share the mathematical reductions.
4. The [five-row checker](five/check.py) verifies short boards, the 5 × 6 base case and 38 distinct local inputs.
5. The [route checker](general/routes.py) visits 760 board sizes and checks 2,796 certificates, including certificates for losing openings. It also rejects a deliberately truncated route.
6. A [second recurrence](general/dual.py) cross-checks 37 small geometric certificates.

### Additional C++ checks

The commands below use a 64-bit MSVC developer prompt with C++17 and an AVX2-capable processor. The interface checker uses a Microsoft intrinsic. Run it **inside the supplement directory** so it can read its input. The two 8 × 8 runs may take several minutes each.

~~~bat
cl /nologo /O2 /EHsc /arch:AVX2 /std:c++17 audit.cpp
audit.exe
cd supplement
cl /nologo /O2 /EHsc /arch:AVX2 /std:c++17 port-audit.cpp
port-audit.exe
cd ..
cl /nologo /O2 /EHsc /arch:AVX2 /std:c++17 general\atlas.cpp
atlas.exe
atlas.exe --literal-corner
~~~

- [Small boards](audit.cpp) checks 220 openings on four-row boards, 40 of them again without the isolated-cell shortcut.
- [Shared vertex](supplement/port-audit.cpp) compares 294,912 outcomes across 18 substitutions. The proof for arbitrary outside graphs is in the first paper.
- [Square board](general/atlas.cpp) computes 32 winning cells and gives the winning replies to all three responses to a corner. The literal corner run repeats the three checks without the two additional reductions described in Section 7 of the second paper.

### Build the papers

Run pdfLaTeX with the packages in each preamble and shell escape disabled. Repeat each command until references settle. The distributed copies stay in their subdirectories.

~~~sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper/linkstones.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error general/note.tex
~~~

## Sources and review status

[Oginuma and Shinoda](https://arxiv.org/abs/2612.31793) introduced the setting and determined outcomes for one to three rows. Section 6 of their paper asks about larger rectangles and the standard square board.

A human proposed the research exercise. AI tools developed the arguments, wrote the programs, carried out computations and prepared both manuscripts. Lean checks the results listed in the proof guide. Human mathematical review and peer review remain pending. No priority claim is made. Please cite the specific paper whose result you use.
