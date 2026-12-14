import MiddleTriple
open Finset OMA.S_oeis_a268298
namespace A268298

lemma central_wide {p q k : ℕ} (ho : Odd (p*q)) (h3 : ¬3 ∣ p*q) (hp : 1 < p)
    (hadj : ∀ x : ℕ, x ∣ p*q → x < q → x ≤ p)
    (he : a (3^k*(p*q))=1) :
    (k=0 ∧ q < 8*p) ∨ (1 ≤ k ∧ 2*q < 3*(3^(k+1)*p)) := by
  let t := 3^(k+1)
  have ht : 3 ≤ t := by dsimp [t];rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have htp : 3*p ≤ t*p := Nat.mul_le_mul_right _ ht
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  by_contra! h
  obtain ⟨hq,hco⟩ : 3*(t*p) ≤ 2*q ∧ p ≤ cutoff (t*p) q := by
    by_cases hk : k=0
    · have hq := h.1 hk
      have ht' : t=3 := by simp [t,hk]
      rw [ht',cutoff]
      split_ifs <;> omega
    have hq := h.2 (by omega : 1 ≤ k)
    have h9 : 9 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ k+1)
    have h9' := Nat.mul_le_mul_right p h9
    change 3*(t*p) ≤ 2*q at hq
    unfold cutoff;split_ifs <;> omega
  obtain ⟨x,y,hx,hy,hxy,hn,hb⟩ := opposition h3 he (by omega : 1 < q) (by omega : 0 < p)
    (mul_comm q p) (min_eq_left (by omega : t*p ≤ q)) (show t*(p*q)=t*p*q by ring)
    (by change 3 ≤ t*p;omega) hq
  have hs := cross_sign ho ((show Odd 3 by decide).pow) ht3 h3 hx (by omega : 1 < q) hxy
    (mul_comm q p) hn
  change (x < t*y ∧ t*p < q) ∨ (q < t*p ∧ t*y < x) at hs
  have hlt : x < q := by
    by_contra! hh
    have hlt' : t*p < t*y := by omega
    have hy' := (Nat.mul_lt_mul_left (by omega : 0 < t)).mp hlt'
    exact (Nat.mul_lt_mul_of_le_of_lt hh hy' (by omega : 0 < x)).ne ((mul_comm q p).trans hxy.symm)
  exact (hadj x ⟨y,hxy.symm⟩ hlt).not_gt (hco.trans_lt (hb.trans_le (min_le_right _ _)))
#print axioms central_wide

theorem central_near {p q k : ℕ} (ho : Odd (p*q)) (h3 : ¬3 ∣ p*q) (hp : 1 < p)
    (hpq : p ≤ q) (hk : 1 ≤ k) (hadj : ∀ x : ℕ, x ∣ p*q → x < q → x ≤ p)
    (he : a (3^k*(p*q))=1) :
    2*q < 3*(3^(k+1)*p) ∧
    (3^(k+1)*p < q ∨ ∃ x : ℕ, x ∣ p*q ∧ x<p ∧ p ≤ 3^(k+1)*x) := by
  have h := central_wide ho h3 hp hadj he
  refine ⟨(h.resolve_left (by omega)).2,?_⟩
  rcases lt_trichotomy (3^(k+1)*p) q with h|h|h
  · exact Or.inl h
  · have hq3 : 3 ∣ q := by rw [← h];exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : k+1 ≠ 0)) _
    exact (h3 (dvd_mul_of_dvd_right hq3 _)).elim
  have hp3 : 3 ≤ p := by obtain ⟨v,hv⟩ := (Nat.odd_mul.mp ho).1;omega
  exact Or.inr (middle_odd_gap hk ho h3 rfl hp3 hpq h he)
#print axioms central_near
