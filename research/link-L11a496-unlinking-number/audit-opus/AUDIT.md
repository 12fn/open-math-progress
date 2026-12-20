# Adversarial audit: L11a496{0,0}, u = c_4 = 4

**Auditor:** Opus (adversarial referee), 2026-12-20. Offline except `pip install` into `audit-opus/venv`.
Network was not used to re-read the cited papers.

## Verdict: **SOUND WITH GAPS**

The claim u(L) = 4 holds up. I checked the upper bound and the lower bound
independently, using my own tools and a self-contained argument that needs only
classical facts. The claim c_4(L) = 4 is also correct as argued, but it rests on
cited 4-dimensional theorems that I could not re-read offline. Those are the
signed signature bound for immersed disks, Nagel–Owens Cor. 3 / McCoy–Park
Thm 6(ii), and Krushkal Lemma 3.3. All of them are standard and plausible, and I
found no error. I could not break either result.

## What I checked independently

All scripts are in this folder. Run them with `venv/bin/python <script>` under
`systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3`. The tools are
SnapPy/spherogram 3.3.2 and the `database_knotinfo` package, which is an offline
copy of the LinkInfo tables. None of this reuses the sweep's own code.

1. **Link identification** (`upper_check.py`, `ident_check.py`, outputs in `*.out`).
   - The certificate PD is **identical** to `pd_notation_vector` of `L11a496{0,0}` in
     `database_knotinfo`.
   - The PD exterior is isometric to SnapPy's built-in table link `L11a496`.
     8 isometries, all extending to link maps (meridians to meridians). Volume 13.2944.
   - The LinkInfo table gives these values for **all four** orientation classes
     {0,0},{1,0},{0,1},{1,1}: σ = −4, nullity 0, det 80, linking matrix 0,
     Conway ∇ = z⁴ + 3z⁶ + z⁸, unlinking_number [3,4]. The sweep's values
     σ = −4, η = 0, det = 80 and lk = 0 match. det G = 80 also matches.
   - My crossing signs from the PD match the certificate's positive rows {2,3,4,5,7,8,11}.
     That gives 7 positive and 4 negative crossings, and spherogram agrees.
2. **Upper bound u ≤ 4** (`upper_check.py`).
   - I switched PD rows 1,2,3,4 and ran spherogram `simplify('global')`. The result is
     **0 crossings, 3 unknotted unlinked components**, and the exterior π₁ is free on
     3 generators. The witness is genuine.
   - Sanity search: **none** of the C(11,3) = 165 three-crossing subsets of this diagram
     simplifies to the unlink. 24 four-subsets do. This doesn't prove anything over all
     diagrams, but it agrees with the theorem.
3. **Lower bound u ≥ 4, re-derived by me** using only classical facts:
   - (a) Signature step. On a fixed Seifert surface, a crossing change alters V + Vᵀ by a
     semidefinite form of rank ≤ 1. So a +→− change lowers the negative index n₋ by at
     most 1, and a −→+ change never lowers it. With n₋ = (size − σ − η)/2, changing p
     positive and n negative crossings to reach the unlink (σ = 0, η = k − 1) forces
     p ≥ (−σ − η + k − 1)/2 = (4 − 0 + 2)/2 = 3. This matches the sweep's inequality.
   - (b) Three changes would therefore all be +→−. An inter-component +→− change lowers
     that pair's lk by 1, and nothing can raise it again. Every lk is 0 at the start and
     at the end, so all three changes are self-crossing changes, i.e. a link homotopy.
   - (c) Milnor's μ̄(123) is a link-homotopy invariant and is 0 for the unlink. Here
     |μ̄(123)| = 1, checked two independent ways:
     - by hand from the PD: B passes under A, C, A, C at rows 1, 8, 2, 9 with signs
       −, +, +, −. The word is a⁻¹ c a c⁻¹ and the Magnus XY coefficient is −1;
     - from the table Conway polynomial: for an algebraically split 3-component link
       the z⁴ coefficient is μ̄(123)². Here it is 1.

     This is a contradiction, so u ≥ 4. If the sign convention is mirrored, the same
     argument runs with "all negative" in place of "all positive". The step is robust
     to which convention LinkInfo uses.
4. **Lattice argument (§2): arithmetic checked** (`ident_check.py`).
   - In Z⁴ with weights (2,2,2,1) there are 14 vectors of square 4 and 16 of square 7.
     There are 16 admissible (x,z) pairs and **0** admissible triples. G has leading
     minors 4, 16, 80 and is positive definite.
   - I checked the hand proof line by line: z has the form (±1,±1,±1,±1), x = (0,0,0,±2),
     and B(x,y) = ±4 ≠ 0. The reduction from a primitive root sublattice to disjoint
     coordinate pairs is correct.
5. **Original checkers re-run**: `python3 -B check.py certificate.json` gives 3× PASS.
   I did not re-run Lean.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | proof.md §2 first display; RESULT "Reason" | **Minor (gap, c_4 only)** | The 4-dimensional signed bound p ≥ (−σ−η+k−1)/2 for *immersed disks* is cited as Nagel–Owens Lemma 2.2 and not proved. For crossing changes (so for **u**) I re-derived it. For c_4 it needs the blow-up / branched-cover version. That version is standard in spirit (Cochran–Lickorish, Owens–Strle), but I could not confirm offline that Lemma 2.2 is stated for immersed disks with η included. The c_4 claim depends on this. |
| 2 | proof.md §2, the Nagel–Owens Cor. 3 / McCoy–Park Thm 6(ii) transfer | Minor | Whether these theorems apply is taken on citation: ambient rank 3 + 2n − σ = 7, three roots in the complement, primitivity, and the coloring/sign of the Goeritz lattice. Only the arithmetic after the transfer is verified, by me and by Lean. This route is redundant because §3 suffices, so a mis-citation here would not sink the result. |
| 3 | proof.md §3, "pairwise disjoint immersed disks force all nonrepeating Milnor invariants to vanish" | Minor | This is correct: disjoint immersed disks imply a link-homotopically trivial link (Giffen/Goldsmith), and nonrepeating μ̄ are link-homotopy invariants (Milnor). It is cited, not proved. The step "all double points positive and lk = 0 ⇒ disks disjoint" is right, *provided* the double-point sign convention in the signed bound agrees with the intersection sign that computes lk. The proof asserts this but doesn't justify it. For u the issue disappears, see item 3(b) above. |
| 4 | proof.md §2, "Consequently p=3, n=0, and c_4=3" | Cosmetic | This should read "so, assuming c_4 ≤ 3, we get p = 3, n = 0 and equality". The case c_4 ≤ 2 is excluded by p ≥ 3 but isn't said explicitly. |
| 5 | proof.md §4 / RESULT | Cosmetic | The witness switches rows 1–4: one negative crossing (row 1) and three positive. That is consistent with p ≥ 3 and worth stating. Two of the switches (rows 1 and 2) are inter-component A–B changes whose lk effects cancel. |
| 6 | RESULT "Priority" | Note | Novelty is not independently checkable offline. The u ≥ 4 argument (signature plus μ̄₁₂₃) is elementary enough that someone may well have done it before. The LinkInfo [3,4] entry suggests it isn't recorded in the tables. |

No WRONG-level issues found. Identification, orientation handling (u and c_4 are
orientation-free, and σ = −4 for every orientation anyway), the upper witness and the
u lower bound are all confirmed.
