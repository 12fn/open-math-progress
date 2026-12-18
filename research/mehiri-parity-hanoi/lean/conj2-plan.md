# Conjecture 2 (Theorem J): what a verified Lean checker for the gate3 certificate would need

Not attempted, as instructed. This is a plan only. The sources are `../gate3/derivation.md`, `../gate3/gen.py`,
`../gate3/cert.py` and `../gate3/h3walk.py`.

## What is already in Lean (reusable)

- The puzzle, the true optima `A..D`, all upper bounds `A n ≤ a n` ... `D n ≤ d n` (Upper.lean).
- Theorem H, `A (m+1) = 2 B m + 1`, and the equivalence `A (m+1) = a (m+1) ↔ B m = b m` (Main.lean, ThmI.lean).
- Theorem G.1/G.2 lower-bound halves (ThmI `detC_even`, `detD_odd`), Conjecture 1 for all n (ThmI `conjecture1`).
- Proposition 3.2 in Lean form: `reach_norm`, `Norm`, `Norm.cases_ne`, `Norm.two_inv` (Puzzle.lean).
- The class projection (2.1): `reach_split` / `splitm` (Parity.lean, Main.lean), the mirror `swP` (Parity.lean).
- Three-peg facts: `d3`, triangle inequality, symmetry, tower distance, F4, `tat_tat_lb` (ThreePeg.lean).
- A worked example of a fully proved anchor system: Proposition 10.1 (`anchor`, AnchorStep.lean).

Because of Theorem H and Theorems G.1/G.2 the whole of Conjecture 2 reduces to three statements:
`B n ≥ b n` for all n, `C n ≥ c n` for n odd, and `D n ≥ d n` for n even. That is derivation.md, Section 5.3.

## What the checker would need

1. **Constrained three-peg walks (derivation.md Section 1).** Define `cost x ev y` (a shortest three-peg walk
   through configurations satisfying the events in order) as an `sInf` over `Reach al3`. Prove W1-W7, and Lemma G3.1
   (the recursion on the largest disc) as a theorem. Lemma G3.1 is the analogue of `Itin.normalize`
   for three pegs with events. It is the largest new piece of paper-level proof, about 600-1000 lines in the style of
   Puzzle.lean.

2. **A computable cost function with a correctness proof.** `h3walk.py` computes `cost` by the Lemma G3.1
   recursion. A Lean `def costRec` implementing the same recursion (structural on the number of discs), plus
   `costRec_eq : costRec x ev y = cost x ev y`, built from Lemma G3.1 and the tower-cost lemmas.

3. **The step function as a Lean definition.** Port `gen.step` (about 150 lines of Python over the backend `B`)
   to a Lean function `step : Level → Level` on profiles (lists of anchors `(κ, a, po)` indexed by the
   conditioning digits). Proviso 1 of proof.md Section 11 (the step is defined by code, not by text) disappears here,
   because the Lean `step` *is* the definition.

4. **Soundness of the step (Proposition G3.2) as a Lean theorem.** Prove that if the profiles of level m − 1 are valid lower
   bounds then so are those of `step` at level m. This needs Proposition 3.2 expanded three levels deep (iterating
   `Norm.cases_ne` on the three largest discs), the class projection on each second leg, and the event bookkeeping.
   This is the generalisation of `anchor_step` (about 140 lines for 5 anchors) to at most 24 anchors with
   conditioning and events. A naive case split will not scale. The proof must be generic over the anchor list:
   one lemma per kind of term of the step, quantified over anchors.

5. **Finite levels by evaluation.** With 1-4, `B m ≥ β_m = b_m` for each fixed m ≤ 140 follows by evaluating
   `step` in the kernel (`decide`, or `Nat.decEq` on the computed numbers). `native_decide` is forbidden by
   the working rules, so this is kernel reduction over `Nat` with GMP acceleration. The concern is the
   three-peg cost evaluations inside the step, which are exponential if done by BFS. They must use the closed-form
   tower costs (item 6) or the Lemma G3.1 recursion with memoisation, made structural so the kernel can reduce
   it. A realistic target is levels up to about 40 by `decide`, which with item 6 is enough (the symbolic part covers m ≥ 30).

6. **The symbolic certificate (cert.py) for all m ≥ 30.** `cert.py` reruns `step` over the backend `SymB`, in which every
   number is `α·2^k + β·k + γ` and every comparison is "certified for all k ≥ 15". A Lean version needs:
   - a type `Form := ℚ × ℚ × ℚ` with an interpretation `⟦f⟧ k`, and `add`/`min`/comparison operations whose
     correctness (`⟦min f g⟧ k = min (⟦f⟧ k) (⟦g⟧ k)` for all k ≥ 15, given a certified comparison) is proved
     once. Comparisons of `α·2^k + β·k + γ` for all k ≥ k0 reduce to a sign check on α and one evaluation at k0,
     because 2^k dominates k (a short lemma);
   - the 22 tower costs `cost_n(T_a, events, T_b) = A·2^n + C`, each proved by induction on n (cert.py's "T" block);
   - for each residue of m mod 6, a proof that `step` applied to the closed forms of residue r − 1 returns the
     closed forms of residue r. This is proviso 2 of proof.md Section 11 (one symbolic run covers a residue class).
     In Lean it must become a real theorem: `step` is defined generically over a backend, and a commuting lemma
     `⟦step_Sym F⟧ m = step_Nat ⟦F⟧ m` is proved by structural induction on the step's code. This is the main
     engineering risk;
   - the base levels 30-36 (from item 5), and the check that the closed forms of β and obj satisfy the recursions
     of b, c (odd), d (even). This is pure arithmetic in the style of AnchorArith.lean.

7. **Assembly.** `B n = b n` from (5) for n ≤ 36 and (6) for n ≥ 30, then `C`/`D` likewise, then `A` from Theorem H.

## Size estimate and risk

Items 1-2 are standard but long. Item 3 is mechanical. Item 4 is the mathematical core. Item 6's commuting lemma
is the hardest engineering. Rough size: 4-8k lines of Lean, several weeks of focused work. The cheapest
de-risking step is to formalise items 1-2 and the "T" block of item 6 first, because they are independent of `gen.step`.
