import ChainLengths
open Finset OMA.S_oeis_a268298
namespace A268298

theorem chain_length {k L r A B s : ℕ} {c : ℤ} (ho : Odd L) (h3 : ¬3 ∣ L*2^r)
    (hr : 1 ≤ r) (hB : 0 < B) (hc : |c|=1)
    (h : ∀ q : ℕ, q.Prime → q ∣ L → A ≤ q ∧ q ≤ B)
    (hn : L.primeFactorsList.length=2*(s+1))
    (hgap : 2*(2^r*(3^(k+1)*B^s))+2 ≤ A^(s+1))
    (hh : ∀ f g : ℕ, Odd f → Odd g → A^(s+1) ≤ f → f ≤ B^(s+1) →
      A^(s+1) ≤ g → g ≤ B^(s+1) →
      tailMass (f*(3^(k+1)*g)*2^r) (2^r*(3^(k+1)*B^s)) < c*chain r f (3^(k+1)*g)) :
    a (3^k*(L*2^r)) ≠ 1 := by
  let t := 3^(k+1)
  let b := 2^r*(t*B^s)
  change 2*b+2 ≤ A^(s+1) at hgap
  have ht : 3 ≤ t := by unfold t;rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have ht0 : 0 < t := by omega
  obtain ⟨f,g,hfg,hf,hg⟩ := half_split ho.pos h hn
  have hbe (x y : ℕ) (hx : A^(s+1) ≤ x) (hy : A^(s+1) ≤ y) : b < min (t*y) x := by
    have := Nat.le_mul_of_pos_left y ht0
    omega
  have hb : 9*b^2 ≤ t*(L*2^r) := by
    have hr' : 2 ≤ 2^r := show 2^1 ≤ 2^r from Nat.pow_le_pow_right (by decide) hr
    have hq := Nat.mul_le_mul (Nat.mul_le_mul (by omega : 2*b ≤ f)
      (by omega : 2*b ≤ g)) (Nat.mul_le_mul ht hr')
    rw [hfg] at hq
    nlinarith
  refine chain_exclude ho h3 hb hc ⟨f,g,hfg,hbe _ _ hf hg⟩ ?_
  intro x y hxy
  rcases length_blocks (r:=r) ho.pos ht0 hB h hn hxy with h0|⟨h1,h2,h3,h4⟩
  · exact .inl h0
  have he := Nat.odd_mul.mp (hxy.symm ▸ ho : Odd (x*y))
  right
  refine ⟨hbe _ _ h1 h3,?_⟩
  rw [show 3^(k+1)*(L*2^r) = x*(3^(k+1)*y)*2^r by rw [← hxy];ring]
  exact hh x y he.1 he.2 h1 h2 h3 h4
