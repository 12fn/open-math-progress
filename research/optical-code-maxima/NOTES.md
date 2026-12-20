# Work log (UTC)

## 2026-12-20 00:58–01:00
Read item 3 to identify source, downloaded and read the published PDF (Definition 1,
Sections 2–4, Tables 3–6), and read the relevant part of arXiv:2411.06955.
The source of the open question is the MDPI paper, the arXiv reference is a
survey. Confirmed the scope in NOVELTY item 3. The probe code and certificates
referenced in the shortlist are absent from this copy. Will reconstruct all
witnesses independently. Plan to prove upper bounds independently via
difference multiplicities, including composite lengths.

## 01:00
Reflected triple-of-pairs DFS (plus fixed point for weight 7) found witnesses
for all twelve in seconds, using no external certs. First upper computation
(search/cheap.cpp) found zero admissible words with folded supports <= 8 or
<= 11, normalizing a pair of minimum gcd. Planning independent enumeration
with no unit normalization and a Lean proof. Naively enumerating all
partitions of K_7 minus one edge into 2-edge paths and parallelograms has
too many leaves for convenient kernel checking without further reductions.

## 01:06
All direct Definition 1 checks passed (check/lower.py). The independent
ordered-difference shortest-gap enumeration (check/upper.cpp) passed in
21 seconds. Thus all 12 are settled computationally subject to audit.
For Lean, a more compact proof is possible. One folded singleton edge
is forced if the folded support is too small. Other edges are covered
by equalities of directed differences, in blocks of two or four edges.
Switching from naive edge partitions to a memoized proof under relabeling
and early integer linear consequences reduced the test to a few thousand
nodes. A few leaves cannot be closed via just a forced equality of two
points. All differences then lie in a subgroup too small for the weight.

## 01:15
Implemented Lean Model, Branch and Linear, using independent checking of
each proof node by decide +kernel. Weight six DAG compiled. Weight seven
is running. The general bridge from Definition 1 through the singleton
edge to Good, and disjointness and capacity, compiled in Code, Singleton
and Upper. Working on direct list verification of the witnesses. No need
to assume a formula for B1 or the completeness of the published searches.

## 01:24
First complete Lean build succeeded and printed exactly the requested three
axioms for OOC.twelve. The standalone Python graph checker accepted the
two DAGs and the mutation tests for both Python checkers and Lean passed.
Replayed the generators into a fresh directory, checked the graph files
byte-for-byte and checked the regenerated codes by shifts. Re-ran the
standalone C++ exclusion. The clean Lean build from the packaged script
is in progress. Rechecked the article supplement, arXiv survey versions,
citation indexes and public problem registries. No prior attainment
located so far. OpenAlex's citing list was throttled and the MDPI version
notes page was unavailable, so I also used the publisher PDF, Crossref,
Semantic Scholar, OpenCitations and search results.

## 01:27
Finished RESULT, proof, prior-work and faithfulness writeups. No
unproved conjecture retained. The optional affine enumeration uses the
minimum gcd g of a nonzero difference with v. If that difference is
g·d with gcd(d,v/g)=1, take a multiplier inverse to d modulo v/g and
congruent to 1 modulo each prime dividing v but not v/g. The Chinese
remainder theorem gives a unit modulo v. After translation this puts
0,g in the word. Multiplying by a unit preserves all gcd values, and
every positive gap has size at least its gcd with v, hence at least g.
So no valid case is lost by making g the first gap and trying just
divisors. Tidied this optional program and replayed the search.

## 01:28
Clean build from no local oleans completed in about 6.5 minutes. All
certificate transcriptions matched. Final axiom check and all four Lean
rejection tests passed. Both standalone and Lean console outputs are in
verification/. On this system the final fresh replay matched all twelve
word files as well as the two upper certificates. Removed intermediate
binaries, downloaded reading copies and exploratory scratch files. The
settled scope is precisely the twelve requested cells.
