import OddAny
open Finset OMA.S_oeis_a268298
namespace A268298

def chainPart (P w r : ℕ) : ℤ :=
  (subtotal P w r : ℤ) - 2 * mag P w + if w = 1 then 1 else 0

def adjusted (P w : ℕ) : ℤ := signedMag P w - if w = 1 then 1 else 0

lemma adjusted_sum {w P r : ℕ} (hw : Odd w) (hr : 0 < r) :
    ∑ j ∈ range (r+1), adjusted P (w*2^j) = -chainPart P w r := by
  cases r with
  | zero => omega
  | succ r =>
    have h : ∀ i : ℕ, w*2^i = 1 ↔ i = 0 ∧ w = 1 := by
      intro i
      cases i with
      | zero => simp
      | succ i =>
        rw [pow_succ,← mul_assoc]
        simp
    simp only [adjusted,sum_sub_distrib,h]
    rw [signed_total hw,chainPart,subtotal_tail]
    simp only [ite_and, sum_ite_eq', mem_range, Nat.succ_pos, if_true, Nat.cast_add]
    ring

lemma chain_value {u v r P : ℕ} (hu : Odd u) (hv : Odd v) (hr : 0 < r)
    (he : P = u*v*2^r) : chain r u v = chainPart P v r - chainPart P u r := by
  have hu0 := hu.pos
  have hv0 := hv.pos
  rw [← neg_sub_neg,← adjusted_sum hu hr,← adjusted_sum hv hr,
    ← sum_range_reflect (fun j => adjusted P (v*2^j)),← sum_sub_distrib,chain]
  refine sum_congr rfl fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have h : P = u*2^j*(v*2^(r-j)) := by
    rw [mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le hj',he]
  rw [Nat.add_sub_cancel,adjusted,adjusted,signedMag,signedMag,h,
    Nat.mul_div_cancel_left _ (by positivity),Nat.mul_div_cancel _ (by positivity),G,B]
  ring

lemma chainPart_bounds (P w r : ℕ) :
    -(subtotal P w r : ℤ) ≤ chainPart P w r ∧ chainPart P w r ≤ subtotal P w r := by
  have h := subtotal_base (P:=P) (v:=w) (r:=r)
  unfold chainPart
  split
  · subst w
    have hh : mag P 1 = 1 := by simp [mag]
    omega
  omega

lemma strong_grow {P s : ℕ} (hs : 41 ≤ s) (hd : 2*s ∣ P) (hl : 4*(2*s)^2 ≤ P) :
    400*mag P s ≤ mag P (2*s) := by
  obtain ⟨l,he⟩ := hd
  rw [mag_prod (by omega : 0 < 2*s) he,mag_prod (by omega : 0 < s)
    (show P = s*(2*l) by rw [he];ring)]
  apply grow (by omega)
  · apply (Nat.mul_le_mul_left_iff (by omega : 0 < 2*s)).mp
    rw [← he]
    convert hl using 1
    ring
  rw [← Nat.add_sub_of_le (show 40 ≤ s-1 by omega),pow_add,pow_add,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)

lemma chainPart_lower {P v a b i r : ℕ} (hv : 0 < v) (hi : i+1 ≤ r)
    (he : v*2^(i+1) = a) (ha : 256 ≤ a) (hab : a < b) (hP : P = 4*a*b) :
    199*(mag P a : ℤ) ≤ 200*chainPart P v r := by
  have hs : mag P a ≤ subtotal P v r := he ▸ subtotal_ge (P := P) (v := v) hi
  rw [show v*2^(i+1)=2*(v*2^i) by ring] at he
  have hd : 2*(v*2^i) ∣ P := ⟨4*b, by rw [he,hP];ring⟩
  have hl : 4*(2*(v*2^i))^2 ≤ P := by rw [he,hP];nlinarith
  have h1 := strong_grow (by omega) hd hl
  have h2 := mag_base_le hv (dvd_trans (dvd_mul_left _ 2) hd) (by nlinarith)
  rw [he] at h1
  unfold chainPart
  split <;> omega

lemma mag_twice_bound {P a b : ℕ} (ha : 256 ≤ a) (hab : a < b) (hb : b < 2*a)
    (hP : P = 4*a*b) : 2*mag P (2*a) ≤ mag P a := by
  have h := twice_peak (D:=a) (p:=2*b) (by omega) (by omega) (by omega)
  rw [G_swap, G_F (by omega) (by omega), F_two _ (by omega),neg_neg,
    abs_of_nonneg (by positivity)] at h
  rw [mag_prod (by omega : 0 < 2*a) (show P = 2*a*(2*b) by rw [hP];ring),
    mag_prod (by omega : 0 < a) (show P = a*(2*(2*b)) by rw [hP];ring)]
  exact_mod_cast h

lemma chainPart_upper {P v a b i r : ℕ} (hv : 0 < v) (hi : i+1 ≤ r)
    (he : v*2^i = a) (ha : 256 ≤ a) (hab : a < b) (hb : b < 2*a)
    (hP : P = 4*a*b) : chainPart P v r ≤ 3*(mag P a : ℤ) := by
  apply (chainPart_bounds P v r).2.trans
  have h1 : v*2^(i+1)=2*a := by rw [← he];ring
  have hx : P < (2*(v*2^(i+1)))*(2*(v*2^(i+1))-1) := by
    rw [h1,hP,show 2*(2*a)=4*a by ring]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hh := subtotal_le (P:=P) (r:=i) hv
    (by rw [he,hP];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    (by rw [he,hP];nlinarith)
  rw [he] at hh
  rw [subtotal_cut hi hx,subtotal,sum_range_succ,h1]
  have h2 := mag_twice_bound ha hab hb hP
  unfold subtotal at hh
  omega

lemma chainPart_gap {P u v a b i j r : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hi : i+1+1 ≤ r) (hj : j+1 ≤ r) (he : u*2^(i+1)=a) (hf : v*2^(j+1)=b)
    (ha : 256 ≤ a) (hab : a < b) (hb : b < 2*a) (hP : P = 4*a*b) :
    (mag P a : ℤ) < 200*(chainPart P u r - chainPart P v r) ∧
    chainPart P u r - chainPart P v r ≤ 4*mag P a := by
  have h1 := chainPart_lower hu (by omega : i+1 ≤ r) he ha hab hP
  have h2 := chainPart_upper hu hi he ha hab hb hP
  rw [show v*2^(j+1) = 2*(v*2^j) by ring] at hf
  have h3 := opposite hv hj (show v*2^(j+1) = 2*(v*2^j) by ring)
    ha (by omega) (by omega) (show P=4*a*(2*(v*2^j)) by rwa [hf])
  have h4 := chainPart_bounds P v r
  omega
#print axioms chainPart_gap
