import MiddleSize
open Finset OMA.S_oeis_a268298
namespace A268298

lemma swapped_sign_parity {x y u v : ℕ} (hy : 1 < y) (hv : 1 < v)
    (hx : y+1 < x) (hu : v+1 < u) (h : G y x * G v u < 0) :
    ¬(Even y ↔ Even v) := by
  rw [G_swap y x,G_swap v u,neg_mul_neg,G_F hy hx,G_F hv hu] at h
  intro hh
  rcases Nat.even_or_odd y with he|ho
  · obtain ⟨i,hi⟩ := hh.mp he
    obtain ⟨j,hj⟩ := he
    rw [hi,hj,← two_mul,← two_mul,F_two _ (by omega : 0 < j),F_two _ (by omega : 0 < i)] at h
    exact (mul_nonneg_of_nonpos_of_nonpos (by simp) (by simp)).not_gt h
  have hv' : Odd v := Nat.not_even_iff_odd.mp (fun he => Nat.not_even_iff_odd.mpr ho (hh.mpr he))
  rw [F_odd _ ho,F_odd _ hv'] at h
  exact (mul_nonneg (by positivity) (by positivity)).not_gt h

lemma central_upper {p q k : ℕ} (h3 : ¬3 ∣ p*q) (hp : 0 < p)
    (hadj : ∀ x : ℕ, x ∣ p*q → x < q → x ≤ p)
    (hq : 5*(3^(k+1)*p) ≤ 2*q) (he : a (3^k*(p*q))=1) :
    ∃ y : ℕ, y ∣ p*q ∧ y < p ∧ p < 2*y ∧ ¬(Even y ↔ Even p) := by
  let t := 3^(k+1)
  have ht : 3 ≤ t := by dsimp [t];rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have htp : 3*p ≤ t*p := Nat.mul_le_mul_right _ ht
  change 5*(t*p) ≤ 2*q at hq
  obtain ⟨x,y,hx,hy,hxy,hn,hb⟩ := opposition h3 he (by omega : 1 < q) hp (mul_comm q p)
    (min_eq_left (by omega : t*p ≤ q)) (show t*(p*q)=t*p*q by ring)
    (by change 3 ≤ t*p;omega) (by change 3*(t*p) ≤ 2*q;omega)
  change cutoff (t*p) q < min (t*y) x at hb
  have h1 : t*p < 2*min (t*y) x := by unfold cutoff at hb;split_ifs at hb <;> omega
  have hxq : q ≤ x := le_of_not_gt fun h => by have := hadj x ⟨y,hxy.symm⟩ h;omega
  have hyp : y ≤ p := (Nat.mul_le_mul_left_iff (by omega : 0 < q)).mp
    ((Nat.mul_le_mul_right y hxq).trans_eq (hxy.trans (mul_comm _ _)))
  have hty := Nat.mul_le_mul_left t hyp
  have hto := Nat.le_mul_of_pos_right t hy
  have hn' := swapped_sign_parity (by omega : 1 < t*y) (by omega : 1 < t*p)
    (by omega : t*y+1 < x) (by omega : t*p+1 < q) hn
  have ht' : ¬Even t := Nat.not_even_iff_odd.mpr ((by decide : Odd 3).pow)
  rw [Nat.even_mul,Nat.even_mul,or_iff_right ht',or_iff_right ht'] at hn'
  refine ⟨y,⟨x,hxy.symm.trans (mul_comm _ _)⟩,lt_of_le_of_ne hyp (fun h => hn' (by rw [h])),?_,hn'⟩
  apply (Nat.mul_lt_mul_left (by omega : 0 < t)).mp
  rw [mul_left_comm]
  omega
#print axioms central_upper
