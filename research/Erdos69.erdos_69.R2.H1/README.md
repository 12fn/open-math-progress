# Erdos69.erdos_69.R2.H1: Erdős Problem 69: hypothesis H1 of reduction R2 (small-prime model approximating omega-tails)

**Status: dead end.** The trivial choice S = empty is excluded by the second/fourth moment constraints (Hölder forces mean |W - c| >~ 0.018); the genuine CRT approximation of omega-tails is the analytic core of the approach.

## Source

- Left to Solve step: [`Erdos69.erdos_69.R2.H1`](https://lefttosolve.com/p/Erdos69.erdos_69.R2.H1), hypothesis H1 of reduction `Erdos69.erdos_69.R2` of [`Erdos69.erdos_69`](https://lefttosolve.com/p/Erdos69.erdos_69).
- Underlying problem: <https://www.erdosproblems.com/69>
- Reduction (not ours): https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/6106 (by steveDOTdigital), Lean module `OMAReductions.R_Erdos69_erdos_69_R2`.
- Statement to prove (as listed on the site, 2026-11-27):

```lean
∀ q : ℕ, 0<q →
  ∃ (P J : Finset ℕ) (D b M : ℕ) (w : ℕ → ℝ),
    (∀ p ∈ P, Nat.Prime p ∧ p.Coprime D ∧ Set.InjOn (fun r : ℕ => r%p) (J : Set ℕ)) ∧
    (∑ r ∈ J,w r) = 0 ∧
    (1/1000:ℝ) ≤ (∑ r ∈ J,(w r)^2)*(∑ p ∈ P,1/(p:ℝ)) ∧
    (∑ r ∈ J,(w r)^2)*(∑ p ∈ P,1/(p:ℝ)) ≤ 11/10000 ∧
    (∑ r ∈ J,(w r)^4)*(∑ p ∈ P,1/(p:ℝ)) ≤ 1/1000000 ∧
    10000000*(1+(P.card:ℝ)*(∑ r ∈ J,|w r|))^4 ≤ (M:ℝ) ∧
    let W (i : ℕ) := ∑ r ∈ J, w r * (∑ p ∈ P, if p ∣ D*i+b+r then (1:ℝ) else 0)
    ∃ (c : ℝ) (S : Finset ℕ) (a : ℕ → ℤ) (slope shift : ℕ → ℕ),
      (∑ i ∈ range M, |W i-c-(q:ℝ)*∑ m ∈ S,(a m:ℝ)*
        ∑' j : ℕ, (ArithmeticFunction.cardDistinctFactors (slope m*i+shift m+j+1):ℝ)/2^(j+1)|) ≤ (M:ℝ)/100000
```

## What was found

The step asks for a finite small-prime model W(i) whose L1 distance to q * (integer combination of binary omega-tails) is < M/100000; S = empty cannot work (second/fourth moment constraints force mean |W - c| >~ 0.018 by Hoelder), so the genuine CRT approximation of omega-tails by a small-prime model is needed - the analytic core of the Erdos 69 approach, far beyond a sweep.

## Verification

Paper argument only (hand calculations; no Lean, no code). Nothing here was filed or kernel-checked. The analysis is one agent's reasoning from a single automated pass over Left to Solve steps (December 2026) and has not been reviewed; treat it as a map of the obstruction, not as a theorem.

## What would unblock it

A proof of the obstruction named above, or a different reduction of `Erdos69.erdos_69` that avoids it.

## Files

- `README.md` (this file)
