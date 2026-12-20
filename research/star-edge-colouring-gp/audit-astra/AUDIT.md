# Adversarial audit of star edge colourings of GP(n,k)

**Verdict — SOUND WITH GAPS**

**The mathematical claim survives.** For each integer k from 16 through 30 and every n ≥ 2k+1, the supplied data and the argument in [REPORT §3](../REPORT.md#3-the-proof-human-readable) give a proper edge colouring with at most five colours. No four-edge path or 4-cycle is bicoloured. This covers all orders in the range, including any previously unresolved ones. The construction reaches the first length beyond each table, all residues occur, and the seam proof works even when a window crosses both joins. I found no counterexample to this bound.

The gaps concern the description of prior work, the scope of the supplied Lean proofs and reproducibility. In particular, [README](../README.md) line 6 includes a **false case**, GP(3,1). This lies outside the target range. The proof for k = 16–30 is computer-assisted. It establishes an upper bound, leaves n = 2k outside its domain and makes no deduction for arbitrary larger k.

## Findings

Line numbers refer to the supplied files. All findings below leave the target bound intact.

| Severity | Location | Finding, reason and correction |
|---|---|---|
| Major factual error outside target | README 3, 6, 18 and REPORT 1, 56, 161–168 | “Every 1 ≤ k ≤ 15 and every n ≥ 2k + 1” includes the excluded triangular prism. With the rim triangle fixed to colours 0,1,2 by symmetry, all 15,625 remaining assignments fail. Of these, 361 are proper and each violates the star condition. State n ≥ max(4, 2k+1). The actual `CertK1.lean:46` has the correct bound. |
| Medium, formal scope | README 17 and REPORT 13–15, 60–64, 211–212, 219–221 | `lean/StarGP.lean:442–445,513–552` gives a theorem for a single word and a gluing theorem for one arithmetic progression at a time. The original general file ends there. The selection of a residue for every n is instantiated in `CertK1` through `CertK12` only. For k ≥ 13 the finite checks and their connection to the Lean hypotheses need to be distinguished from the generic lemmas. The mathematical step is valid. See the supplemental Lean check below. |
| Medium, false success possible | `run_all.sh:5,10–31` | The script discovers available certificates, so an absent k can disappear from the run. It lacks failure propagation through the loops and pipelines. A failed checker can be masked by `tee`, and “StarGP.lean compiled” is printed unconditionally. The forbidden-token scan only prints a warning. Require the expected inventory, propagate failures from every command and report success only after the checks pass. |
| Medium, replay claim | README 24, REPORT 205–209, 230–241 and `run_all.sh:7,17–31` | “Re-runs every check” overstates the runner. It requires `FC` before doing anything, omits `audit/refcheck.py` and the Lean mutation experiment, and regenerates Lean inputs in place. The supplied `logs/checkers.log` and `audit/runall.out` do report successes for all k. A successful shell exit alone cannot certify this. |
| Low, missing evidence | REPORT 21–22, 63–64, 183, 187, 265–266 and `audit/AUDIT.md:119–127` | This snapshot lacks `logs/lean.log`, the cited older Lean logs, the certificate `.txt` copies and `paper/p.pdf` and `paper/p.txt`. The JSON suffices. Ship the logs and relevant sources or adjust the inventory and replay instructions. |
| Low, superseded priority statements | REPORT 9–11, 37–47, 89–92 and `audit/AUDIT.md:153–168` | These older passages still describe some GP(n,2) and other k ≤ 15 cases as open or potentially new. REPORT line 1 and README 6 supersede them. Mark the old passages as historical where they occur. Restrict “every GP(n,2)” to n ≥ 5 in this cubic range. |
| Low, domain wording | README 1, 11 and REPORT 91–92, 224–225 | The heading's “every n” needs the lower bound in line 11. Replacing k by n−k preserves the equality case n=2k. Its treatment relies on separate reasoning or prior work. |
| Low, checker robustness | `comp/check1.py:23–26,49–56`, `audit/refcheck.py:27–33,45–50,84–107`, `comp/export_txt.py:4–7` | These readers do not strictly validate the original JSON. Duplicate keys can be lost and numerical keys merged. In the third checker a fractional colour in [0,4] passes the range test, and its main two-colour loop considers only integer colours. Several conditions use removable Python assertions. All supplied JSON passes strict validation here. |
| Low, search provenance | REPORT 188–190, `comp/find_blocks.py:61–68`, `comp/make_cert.py:17–18` | The search can report UNSAT when the solver exits without a SAT success string, even on some solver errors. The failed parameter choices should be described as search outcomes unless backed by stronger evidence. None is needed for a positive certificate. |

## REPORT §3, in order

### Definitions and descent

| Lines | Referee check |
|---|---|
| 96–101 | Each undirected rim or inner edge has one forward label modulo n. Two possible origins would give `2 ≡ 0` or `2k ≡ 0` modulo n, impossible for `n>2k≥2`. Spokes join different layers. The periodic colouring therefore respects both traversals of an edge. |
| 103–107 | In a simple graph immediate reversal is exactly repetition of an edge in consecutive steps. The two-edge obstruction gives properness. In a proper colouring a four-edge sequence with at most two colours must alternate. No induced-path assumption is permissible or used. |
| 109–113 | The two rim neighbours differ by 2, the inner neighbours by 2k, and the third neighbour is in the other layer. Reduction gives a bijection on each neighbourhood even at `n=2k+1`. Lifting step by step preserves colours, including on backward steps. Distinct projected vertices force distinct lifts. |
| 114–117 | A violating pair, path or cycle lifts to a forbidden walk. The lift of a 4-cycle can end in another period. The lifted obstruction imposes no closure requirement, so that case is covered. |
| 119–123 | The converse used by finite checkers is valid. Local injectivity prevents a projected immediate reversal. In an alternating proper walk, a return `v_0=v_3` makes edges 1 and 3 meet with equal colours. They are different since `v_1≠v_2`. Likewise `v_1=v_4` contradicts properness of edges 2 and 4. Only `v_0=v_4` remains possible. This handles triangles, including inner triangles at `n=3k`. |

### Locality and gluing

| Lines | Referee check |
|---|---|
| 125–130 | The estimate applies on the integer lift. Each step changes the index by at most k. The label is the index of an endpoint even when traversing a chord backwards. In particular a fourth backward inner step can attain the lower endpoint `j−4k`, which must be included. |
| 132–135 | Translation preserves the layer, move and label offset. Both starting layers and all phases are necessary. For each phase there are 12 non-reversing walks of length two and 48 of length four. The report's `2·3^4` move strings suffice if the shorter prefixes are tested too. |
| 137–142 | Set `L=8k`, `n=b+ax`. A window has `L+1` letters. One letter belongs to the block containing its left endpoint, so at most L more letters are needed. The assumption `b≥L` ensures `n≥L`. No divisibility of b by a is needed. |
| 143–145 | For `b≤z<n` the phase in A is `z−b`. For `n≤z<n+L`, exactly one subtraction gives `0≤z−n<L≤b`. The prefix supplies that A-letter, since `(z−b) − (z−n) = ax`. This proves the match through wrap-around even when `ax<L`. |
| 146–148 | For `b≤z<b+L`, `z−b<L≤b` gives `z mod b=z−b`. Line 143's identity and the prefix give the periodic B-letter. This includes positions past n. At `b=L` the largest offset needed is `b−1`. |
| 150–154 | Use left endpoint `s = (j−4k) mod n` in `[0,n)`, so `J=s+4k`. If `s<b`, the last letter is at most `b+L−1` and the whole window equals a B-window. If `s≥b`, the last letter is at most `n+L−1` and the whole window equals an A-window with phase `s−b`. The adjacent choices `s=b−1` and `s=b` leave no gap. |
| 156–159 | For `x=0` only the B case occurs. For `x>0` a window crossing both joins has `s<b` and `s+L≥n`, hence `ax<L`, and is already matched to B. A window starting inside the A run can cross the last A into B using the prefix. Internal A joins preserve phase. The matched letters cover all chord labels, so they rule out both types of bad walk. |

The broader intuition in README 20 also holds for cyclic concatenations of A and these long B words. After any block boundary the next L letters equal the start of periodic A. Indeed, intervening whole A copies preserve phase and the next B supplies all remaining letters. A window starting inside a B therefore agrees with that B read cyclically, and one starting inside A agrees with periodic A. The theorem only requires one B per period.

### Reachability and worked example

**Lines 161–163.** The stated interval contains the base length a since a is at least the lower endpoint and N₀ is positive. Every long length is at least 8k. The actual data for k = 16–30 have `a=2k+1`, `N₀=5a`, and exactly one word of each length a through 6a−1. The 705 long words have all 134,200 required prefix triples correct. The checker verifies the length keys, their actual sizes and the complete residue set for each k.

**Lines 165–166.** Below N₀, use the stored word. Otherwise divide `n−N₀ = ax+r` with `x≥0` and `0≤r<a`. Then `b=N₀+r` is in the stored interval, `b≤n`, and `n=b+ax`. Each residue has its own starting length. The overlap in the report's two ranges is harmless, since `x=0` there. In particular `n=6a−1` uses the last long word alone and `n=6a` uses the first long word followed by A. No Frobenius bound or coprimality assumption is needed.

| k | a | Direct lengths below N₀ | Long lengths b | First n requiring a join |
|---|---|---|---|---|
| 16 | 33 | 33–164 | 165–197 | 198 |
| 17 | 35 | 35–174 | 175–209 | 210 |
| 18 | 37 | 37–184 | 185–221 | 222 |
| 19 | 39 | 39–194 | 195–233 | 234 |
| 20 | 41 | 41–204 | 205–245 | 246 |
| 21 | 43 | 43–214 | 215–257 | 258 |
| 22 | 45 | 45–224 | 225–269 | 270 |
| 23 | 47 | 47–234 | 235–281 | 282 |
| 24 | 49 | 49–244 | 245–293 | 294 |
| 25 | 51 | 51–254 | 255–305 | 306 |
| 26 | 53 | 53–264 | 265–317 | 318 |
| 27 | 55 | 55–274 | 275–329 | 330 |
| 28 | 57 | 57–284 | 285–341 | 342 |
| 29 | 59 | 59–294 | 295–353 | 354 |
| 30 | 61 | 61–304 | 305–365 | 366 |

**Lines 168–183.** Apply the k=1 amendment to the lower endpoint for the data, the base length and the conclusion. Without it the conditional theorem would ask for an impossible W₃. For k=2 the printed A, the 16-letter prefix and all five suffixes agree exactly with `cert/cert_k2.json`. The intervening lengths 6–19 all pass.

## Independent computation

I wrote [graph.cpp](graph.cpp) and [referee.py](referee.py) from the graph and certificate definitions. They import no project checker, generator or solver. The parser rejects duplicate keys, missing or surplus entries, invalid bounds, wrong lengths, malformed letters and non-integer or out-of-range colours. It checks every prefix from letter 0 through 8k−1 inclusive.

The finite checker inserts each of the 3n undirected edges in both directions into a graph on vertices `2i=u_i` and `2i+1=v_i`. It checks simplicity, degree three and distinct incident colours. For each of the **6n unordered incident edge pairs**, let the middle of a possible witness be `l–m–r` with colours a,b. The only possible bicoloured extension needs a b-edge at l and an a-edge at r. Properness makes each extension unique. Both exist exactly when we have a prohibited path or cycle, distinguished by whether the outer endpoints coincide. This exhausts all possible witnesses, including those with chords.

Independently, the Python code generates the 12 and 48 non-reversing walk shapes on integer indices and tests their labels at every cyclic phase of every stored word. This tests the infinite-graph hypothesis directly. The finite graph test and this walk test both passed for **all 4,748 words** in k = 1–30. No supplied checker was used to certify those results.

| Test for k = 16–30 | Result |
|---|---|
| Stored data | 3,525 words, 597,700 letters, 1,793,100 edge colours. All passed both tests. |
| Constructed GP(n,k) | 74,490 distinct pairs, 654,967,347 edges, 1,309,934,694 middle pairs. All passed. Includes each n from 2k+1 to 5,000 for each k, plus 180 larger samples. |
| Random sampling | Seed `0xA57A2026`. Stratified by k, including small n, points within two of the cutoffs, and 12 larger draws per k. Maximum n was 1,949,398 at k=29. The small and boundary samples overlap the complete interval. |
| Exact window comparisons | For every b and x=0,…,5, all 1,642,125 cyclic windows matched the predicted source and phase. 197,070 crossed both joins for positive x. Here `3a<8k<4a`, so x=1,2,3 stress both joins. |
| Broader README construction | All 137,020 cyclic words `B A^x D` for ordered long blocks B,D of the same k and x in {0,1,3,4} passed. This count includes rotations and repeated lengths. |

The all-n conclusion follows from checking the entire finite premise and proving the reduction. The sampled large graphs are an additional attempt to falsify it.

### Mutation results

[mutations.py](mutations.py) tests malformed JSON structures, missing boundary lengths, altered colours, a valid simultaneous palette permutation and cases designed to isolate each failure mode. Here are four k=16 controls. Indices are zero-based.

* Change `R_30` of W₁₆₇ from 2 to 0. The changed B alone remains star. The prefix check rejects it. Bypassing that check, BA is proper at n=200 but `v198–v14–v30–u30–u31` has colours 1,0,1,0 across the wrap.
* Change `S_1` of W₁₇₁ from 0 to 4. B alone remains star. BA at n=204 gives equal colours on `u1–v1–v189` across the wrap. Rotating both examples to AB reproduces the defects across an internal join.
* Set the inner edges at indices 4,20,36,52 of W₆₄ to 4,0,4,0. The result is proper and fails only the cycle test, on `v36–v20–v4–v52–v36`.
* Change `R_127` of W₁₇₈ from 4 to 1. This fails the last required prefix comparison even though BA at n=211 still works. The prefix is a sufficient hypothesis.

I also tried **all 7,172,400 single-edge substitutions** in the target certificates. Each trial rechecks the changed word and, if it passes, every affected prefix constraint. The unaffected words and structural conditions have already passed. Independently, for each lifted four-step shape with distinct projected edges, a change to just one edge can make the colours alternate only if the other opposite pair already agrees. This predicts the forbidden replacements from the original word. Endpoint displacement modulo n distinguishes cycles from paths. Two-step shapes predict conflicts first. The predictions and finite checker agreed on every graph classification.

| Outcome in order of testing | Count |
|---|---:|
| Improper | 5,948,665 |
| Proper, alternating path only | 1,211,175 |
| Proper, alternating cycle only | 36 |
| Proper, both | 312 |
| Star on the changed graph, prefix fails | 1,350 |
| Still a valid certificate | 10,862 |

The surviving changes obey every certificate condition. Rejecting them simply because an edge changed would be a checker error.

## README scope and attribution

**Credit is explicit.** README 5–11 names Kang, Lee, Lee and Oh (HTPeo), cites Theorem 3.1 and a Lean file, calls the k ≤ 15 work later confirmation, and expressly includes GP(n,2). REPORT line 1 agrees. I would use the following wording.

> For every fixed 16 ≤ k ≤ 30 and every n ≥ 2k+1, the star chromatic index of GP(n,k) is at most five. Only orders outside earlier results and their consequences are candidates for novelty. We credit Kang, Lee, Lee and Oh for the earlier range 1 ≤ k ≤ 15, n ≥ max(4,2k+1), including all GP(n,2) with n ≥ 5.

I verified the attribution **as written**. The cited HTPeo paper and proof are external and absent from this snapshot. With the no-network restriction I could not check their original wording, chronology, independence, the paywalled article, or priority against the entire literature. The scope of the construction is independent of those questions.

**Arithmetic behind README 7–11.** The two examples work. Swapping layers and multiplying indices by 7 gives the first isomorphism since `16·7≡1 mod 37`. Reducing indices modulo 13 gives the second cover since `16≡3 mod 13` and each neighbourhood maps bijectively.

The prime example also survives the **listed criteria**. For prime `p>15k+1`, p is odd and coprime to k and cannot equal 3k. A cover onto a smaller simple cubic GP(m,j) would have constant fibre size by connectedness, hence m divides p, impossible for `3≤m<p`. To check even non-obvious isomorphisms, in a connected cubic graph on 2p vertices a p-subgroup fixing one vertex fixes its neighbours (p>3), then the whole graph. Thus p-subgroups act freely and have order at most p. The rotation groups of order p are Sylow subgroups. After composing any isomorphism with a target automorphism, Sylow conjugacy aligns the rotations. The two layers are then preserved or exchanged, indices transform by the same nonzero multiplier on both, and spokes force identical translations. Comparing cycle steps gives `k≡±j` or `kj≡±1` modulo p. Neither is possible for `1≤j≤15` because `k>15`, `k+j<p` and `1<kj≤15k<p−1`. This explains the example relative to the cited families and GP covers. It cannot establish historical novelty.

## Lean scope and reproduction

`lean/StarGP.lean:23–39` encodes an undirected graph and allows the first and last vertices of a prohibited walk to coincide. The lifting direction at lines 262–392 suffices for descent. The executable checks at 414–438 are over periodic words. There is no general Lean proof here converting a successful external finite graph run into those checks. README 17 correctly discloses that the certificates for k ≥ 13 were checked outside Lean.

[Assembly.lean](Assembly.lean) is my additional conditional proof of REPORT 161–168. It uses the supplied generic lemmas to derive **every n** directly from the length, `checkWord` and `checkPrefix` hypotheses for arbitrary k. It leaves those hypotheses explicit. [sources.py](sources.py) compares all 788 word literals and the theorem headers in `CertK1` through `CertK12` against the data and checks the printed k=2 example.

Under a 7,800,000 KiB virtual-memory cap the full `import Mathlib` replay stopped while reading the existing `ErdosKaplansky.olean.private` file. [replay.sh](replay.sh) substitutes [eight specific imports](minimal-imports) in a temporary copy of `StarGP.lean`, leaving all definitions and proofs unchanged. With Lean 4.33.1 it checked the generic proofs, the supplement, `Sanity.lean`, `CertK1.lean` and `CertK2.lean`. The printed dependencies are subsets of `propext`, `Classical.choice` and `Quot.sound`. I did not rerun Lean on `CertK3` through `CertK12` or execute the project runner, which writes to the source tree. The source comparison for those k is a narrower check.

From `star-edge-colouring-gp/audit-astra/` run the following commands separately.

```
./run.sh
./replay.sh
```

The first command needs Bash, Python 3.10+ and a C++17 g++. The second uses a local Lean binary and an already built Mathlib project. `LEAN_BIN` and `FC` override its local defaults. The scripts work offline, with temporary files confined to this directory. [results.log](results.log) contains certificate hashes, all random draws, totals and control witnesses. [lean-replay.log](lean-replay.log) records the reduced-import checks. The [graph tests](time.log) and [supplemental replay](lean-timing.txt) peaked at about 183 and 1,630 MiB RSS respectively.
