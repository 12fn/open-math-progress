import UniversalWindow
open Finset OMA.S_oeis_a268298
namespace A268298

lemma large_factor_rest {p L t x y : ℕ} (hp : p.Prime) (hL : 1 < L)
    (ht : t < L.minFac) (hxy : x*y=L*p) (hx : x ≠ p) (hx' : x ≠ L) :
    min (t*y) x < L := by
  have hL0 : 0 < L := by omega
  rcases prime_cofactor_pair hp hxy with ⟨hpx,hy⟩|⟨_,hxl⟩
  · apply lt_of_le_of_lt (min_le_left _ _)
    obtain ⟨v,rfl⟩ := hpx
    have heq : y*v=L := by apply Nat.mul_right_cancel hp.pos;rw [← hxy];ring
    have hv : 1 < v := by
      by_contra! h
      interval_cases v <;> simp_all
    have h := ht.trans_le (proper_divisor heq hv).2
    have hy0 := Nat.pos_of_dvd_of_pos hy hL0
    exact (Nat.mul_lt_mul_of_pos_right h hy0).trans_eq ((mul_comm v y).trans heq)
  exact lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_ne (Nat.le_of_dvd hL0 hxl) hx')

theorem large_factor_window {k p L : ℕ} (hp : p.Prime) (hL : 1 < L)
    (ho : Odd L) (h3 : ¬3 ∣ L) (ht : 256 ≤ 3^(k+1)) (hu : 3^(k+1)*L < p)
    (he : a (3^k*(L*p))=1) :
    2*L < p+1-3^(k+1)*L ∧ 2*(p+1-3^(k+1)*L)<5*L := by
  have ht' := larger_minFac hp hL ho h3 hu he
  have hL0 : 0 < L := by omega
  have hl := ht'.trans_le (Nat.minFac_le hL0)
  have hlp := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega : 0 < 3^(k+1))) hu
  have h := large_odd_coprime hp hL ho h3 hlp 1
  rw [pow_one] at h
  have h1 := separated_window h.1 h.2 (mul_comm p L) (rfl : L*p=L*p)
    (Or.inr (by exact ⟨rfl,rfl⟩)) (min_eq_right
      (show L ≤ 3^(k+1)*p by nlinarith)) (by omega) (Nat.mul_le_mul_right _ (by omega : 9 ≤ 3^(k+1))) ((Nat.mul_le_mul_right L ht).trans hu.le)
    hu (fun _ _ => large_factor_rest hp hL ht') he
  exact ⟨h1.2.2 (by nlinarith [h1.1,Nat.mul_le_mul_right L hl.le]),h1.2.1⟩
#print axioms large_factor_window
