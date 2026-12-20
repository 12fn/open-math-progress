# Work log

Times UTC on 20 December 2026 (started about 01:59, 19 December in Denver).

## 01:59

Read item 5 to locate the original, then the seven-page journal PDF, especially §§3–5,7. The item cites the journal, with no arXiv identifier. The forward conjecture uses a minimum over all maximum independent sets. The local scout directory has only three markdown files, so its linked scripts and output are not inputs. The proposed bridge between two octahedra in the complement works on paper because no triangle uses the bridge and all old edges have two completions. I am aiming to sharpen this to a smallest witness. For independence number three, a maximal pair forces two disjoint sets of at least four other vertices. Try two four-cycles joined like a square antiprism with one cone over each and an extra edge between the two apices (all in the complement).

## 02:01

Simpler 10-vertex candidate found. Replace consecutive vertices of a six-vertex path by cliques of orders 2,1,2,2,1,2 with consecutive cliques completely joined. The two singletons form a maximal pair. Every occupied doubleton allows a swap and an occupied singleton can move to the nearer endpoint. Extra disjoint edges should give the corresponding bound at every larger independence number.

Lower bound plan: a minimum independent set S lying in no maximum has size t ≥ 2. For each x in S, among maxima extending S minus x, minimize the number of neighbors of x. At least two are needed. Replacing each one must give another neighbor of x by minimality, hence at least four private neighbors. Count those for t−1 vertices, then twice the number of free positions in a maximum through those t−1 fixed vertices. This should give n ≥ 2α+3t−2. The original two-apex neighborhood argument by itself only treated a maximal pair at α=3, since larger links may intersect. The new argument avoids that issue. Work next on Lean and independent certification.

## 02:06

Independent power-set verifier and seven black-box corruptions pass. The complete ten-vertex refutation and general obstruction lower bound now compile in Lean, with the three allowed dependencies. Initial Lean kernel checking exhausted the virtual-memory ceiling via thread stack reservations, resolved by setting the stack option to 32768 KiB. The finite proof only needs small kernel tables for covering triples, a clique partition, alternatives and domination. Plan to formalize sufficiency for every pair (order n, independence number k) with k ≥ 3 and n ≥ 2k+4 by blowing up a vertex and adding disjoint edges.

## 02:11

The Lean proof of the full (n,k) existence criterion compiled. The projection argument for a clique expansion uses a section chosen through a given independent set, which preserves the fixed vertices when exchanging one of them. The disjoint-sum step uses a two-vertex complete graph. Checked the theorem types and their axiom reports. Prior-work audit underway. The title query on arXiv found only two unrelated results, the author-pair query found three different papers. The OpenAlex incoming-list endpoint was rate limited, but I verified the source ID in five separate reference lists and checked the reported citation count of five. Springer abstracts and references were readable. ScienceDirect blocked the cubic-planar paper.

## 02:15

Added the sharp degree threshold (the conjecture holds in maximum degree ≤3), plus Lean proofs of connectedness and maximum degree 4 of the ten-vertex graph. Both deliberately broken Lean tables fail in the kernel checks. Added the scout's separate 12-vertex example as a control, reconstructing it from the description and checking the per-vertex and per-pair assertions as well. The standalone test now exercises ten corruptions in total. The prior-work screening includes arXiv, citation records, author pages, OEIS, MathOverflow, Zenodo/DataCite, registry and AI project checks. Left to Solve's query URL did not apply the search in the delivered HTML. I used the public solved feed, sitemap IDs and relevant pull titles instead. No earlier settlement found. Preparing final documents and a clean replay.

## 02:19

Final clean replay succeeded with the old compiled modules moved aside. Both regenerated certificates matched byte for byte. The checker first confirmed the originals, then rejected eight path mutations and two scout mutations. The graph mutation now updates the degree as well as all triples and reaches the forcing test. Lean compiled with warnings treated as errors and the audit matched the allowlist. The two false Lean tables were rejected. Final phrase searches excluding the original paper and author copies surfaced no other resolution. The deliverables link to the source PDF and record its digest. Temporary downloads, text extractions and build products were removed after verification. The original scout files are unchanged.
