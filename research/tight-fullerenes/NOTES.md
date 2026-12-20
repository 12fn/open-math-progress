# Research log (UTC, 2026-12-20)

## 11:26

Read Deza–Dutour arXiv math/0212352v2, in particular §§1, 3 and 7. Target is the existence sentence on p. 29, allowing zigzags of all kinds but excluding even self-intersecting railroads. Only the three Markdown files are present in scout. The proposed "cannot" statement about continuing along the seam fails locally at 4+4-2 = 6 (three face sectors on each side). Reconstructed a cap independently using an inner hexagon with one ear and a wheel on five vertices. A simpler route is to use a consecutive interval of vertices with differences 1,5,6 in the dual. Extremal indices forbid straight circuits. Investigating how far the ends can overlap to reduce small cases.

## 11:27

Candidate uniform construction at n=2m even including m=10. Dual vertices 0..m-1 and two poles. Left fan on 0..4 closed by chord 0-4 and ear 0,4,5. Extend boundary 0..5 by replacing 0 by 6 using two triangles along 5,0,1. Iterate, shifting by 1, close by reversed cap. For m=10 the caps share edge 4-5. For m>=12 the hexagons are 4, [6,m-7], m-5. At 4 the only possible hexagonal neighbours are 9,10 consecutive, and symmetrically at m-5. The middle ones see opposite pairs with offsets ±1,±5,±6. This avoids the seam issue and appears to need no exceptional finite list. m=11 makes degree 4 at index 5. Next, certify the full family.

## 11:38

Switched to labels 1..m with poles 0, m+1. Wrote construct.py and independent check.py. All requested local and global tests for the 92 built-in examples passed, including the smallest and the orders with overlap. Lean model in progress (rotation systems with triangular corners, total degree, Euler, connectedness and a periodic walk obstruction). The first direct simplification of nested ifs was too slow. Added separate formula lemmas and a two-pass simplifier. The individual end test now succeeds. For completeness also found a short necessity proof for 22 via a putative sole degree-six link. Planning an independent negative certificate by disc recursion.

## 11:43

Lean all-orders statement Fullerene.tight_fullerene compiled, reporting propext, Classical.choice, Quot.sound. The theorem uses a combinatorial sphere and leaves the classical topology and realizability bridge to paper. Wrote exclude.py and check22.py with a proof-order list of impossible boundaries for the exceptional size. The mutation tests passed, including the valid equatorial belt example. On the priority rerun the main lead is Buchstaber–Erokhovets (2017), Construction 2.12.3 on p. 936: their (5,1) family has exactly this one-face increment and they point out one opposite direction. No claim of a new family is warranted. Checked the arXiv version history, citation lists, OEIS results, MathOverflow and several AI indexes. No proof of absence of all railroads found yet. OpenAlex reverse endpoint was rate-limited.

## 11:50

Final regeneration matched both SHA-256s. The sphere and disc checkers, all Python mutations, the sample pipeline at 2026, and a fresh scoped Lean 4.33.1 build including the transposed-pole negative control passed. In the write-up I checked the oriented corner contributions step by step, including the special reflected ear when m=10. The priority search also covered the (5,1) and barrel descriptions, OpenCitations, Semantic Scholar, DataCite, Zenodo, public math project indexes and the related disc and subdivision papers. Details and limits are in PRIOR_WORK.md. The existence proof is complete in the combinatorial model and on paper, with necessity on paper plus the independent obstruction at 22. No outstanding order. Outcome DONE.
