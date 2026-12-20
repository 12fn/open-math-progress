import Polynomial
open Finset
namespace Quipu

def delta (x p q r s : ℤ) : ℕ → ℤ
| 0 => x
| 1 => -x
| 2 => p
| 3 => -p
| 4 => q
| 5 => -q
| 6 => r
| 7 => -r
| 8 => s
| 9 => -s
| _ => 0

lemma tail0 (x p q r s : ℤ) (j : ℕ) (hj : 10 ≤ j) : delta x p q r s j = 0 := by
  unfold delta; split <;> omega

lemma sumTen (m : ℕ) (hm : 10 ≤ m) (f : ℕ → ℤ) (h : ∀ j ≥ 10, f j = 0) :
    (∑ j ∈ range m, f j) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [← sum_subset (range_mono hm) (by
     intro j _ hn; apply h; simp at hn; omega)]
  norm_num [sum_range_succ]

set_option maxHeartbeats 800000 in
theorem expand (m : ℕ) (hm : 10 ≤ m) (R a c H : ℤ) (w : ℕ → ℤ)
    (hw : w 0 - w 1 = R-2) (he : ∀ j, 2 ≤ j → j < 10 → w j = w 2)
    (x p q r s : ℤ) :
    poly m R a c w (fun j => H + delta x p q r s j) =
      2 * (c-a^2 + (R-2)*x + R*x^2) +
      (2*(∑ j ∈ range m, w j) + R*m - 4*a*m) * H +
      (R*m - 2*(m:ℤ)^2) * H^2 +
      2*R*(p^2+q^2+r^2+s^2) := by
  let d := delta x p q r s
  have hz : (∑ j ∈ range m, d j) = 0 := by
    rw [sumTen m hm d (tail0 _ _ _ _ _)]
    norm_num [d,delta]
  have heq : (∑ j ∈ range m, (2 * w j * d j + R * d j ^ 2)) =
      2 * ((R-2)*x + R*x^2) + 2*R*(p^2+q^2+r^2+s^2) := by
    rw [sumTen m hm _ (by intro j hj; simp [d,tail0 _ _ _ _ _ j hj])]
    norm_num [d,delta,he 3 (by decide) (by decide),he 4 (by decide) (by decide),
      he 5 (by decide) (by decide),he 6 (by decide) (by decide),he 7 (by decide) (by decide),
      he 8 (by decide) (by decide),he 9 (by decide) (by decide)]
    linear_combination 2*x*hw
  let g := fun j => (2 * w j * (H+d j) + R*((H+d j)^2+(H+d j)))
  have eg (j) : g j =
      2*w j*H + R*(H^2+H) + (2*R*H+R)*d j + (2*w j*d j + R*d j^2) := by
    unfold g; ring
  change 2*c + (∑ j ∈ range m, g j) - 2*(a+∑ j ∈ range m, (H + d j))^2 = _
  rw [sum_congr rfl (fun j _ => eg j), sum_add_distrib, heq]
  simp only [sum_add_distrib,← sum_mul,← mul_sum,hz,sum_const,nsmul_eq_mul,card_range]
  ring

lemma upper (b c h : ℤ) (hh : |b|+|c| < h) : b*h+c < h^2 := by
  have hh1 := abs_nonneg b
  have hh2 := abs_nonneg c
  have u : 1 ≤ h := by omega
  have t := le_abs_self b
  have v := le_abs_self c
  nlinarith [mul_nonneg (sub_nonneg.mpr u) hh2, mul_pos (show 0 < h by omega)
    (show 0 < h - (|b|+|c|) by omega)]

lemma chooseH (m R b v x minL : ℤ) (hm : 10 ≤ m) (hR : R = 2*m-1) :
    ∃ h K : ℤ, K = 2*R*m*h^2 - b*h - v ∧
      |x| + |minL| < 2*R*h ∧ 0 ≤ K ∧ K < (2*R*h - |minL|)^2 := by
  let B := -4*R*|minL| + b
  let C := |minL|^2 + v
  let h := |b|+|v|+|B|+|C|+|x|+|minL|+1
  have a := abs_nonneg b; have a' := abs_nonneg v
  have e := abs_nonneg B; have e' := abs_nonneg C
  have f := abs_nonneg x; have f' := abs_nonneg minL
  have hx : |x|+|minL| < h := by unfold h; omega
  have hb : |b|+|v| < h := by unfold h; omega
  have hB : |-B|+|-C| < h := by rw [abs_neg,abs_neg]; unfold h; omega
  have h1 : 1 ≤ 2*R*m := by nlinarith
  have h2 : 1 ≤ 4*R^2 - 2*R*m := by rw [hR]; nlinarith
  have h3 : 1 ≤ 2*R := by omega
  refine ⟨h,_,rfl,?_,?_,?_⟩
  · nlinarith
  · nlinarith [upper _ _ _ hb, mul_le_mul_of_nonneg_right h1 (sq_nonneg h)]
  · have k := upper _ _ _ hB
    unfold B C at k
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg h)]

lemma splitFour (H M K : ℤ) (h : M < H) (hk : 0 ≤ K) (hu : K < (H-M)^2) :
    ∃ p q r s : ℤ, p^2+q^2+r^2+s^2 = K ∧
      |p| < H-M ∧ |q| < H-M ∧ |r| < H-M ∧ |s| < H-M := by
  obtain ⟨p,q,r,s,e⟩ := Nat.sum_four_squares K.toNat
  have eq : (p:ℤ)^2+(q:ℤ)^2+(r:ℤ)^2+(s:ℤ)^2 = K := by
    rw [← Int.toNat_of_nonneg hk]
    exact_mod_cast e
  have b (t : ℤ) (ht : t^2 ≤ K) : |t| < H-M := by
    by_contra! n; nlinarith [sq_abs t, abs_nonneg t]
  refine ⟨_,_,_,_,eq, b _ ?_, b _ ?_, b _ ?_, b _ ?_⟩ <;>
    nlinarith [sq_nonneg (p:ℤ),sq_nonneg (q:ℤ),sq_nonneg (r:ℤ),sq_nonneg (s:ℤ)]

theorem balance (m : ℕ) (hm : 10 ≤ m) (R a c : ℤ) (w : ℕ → ℤ)
    (hr : R = 2*m-1) (hw : w 0 - w 1 = R-2)
    (he : ∀ j, 2 ≤ j → j < 10 → w j = w 2) (minL : ℕ) :
    ∃ L : ℕ → ℕ, (∀ j, minL < L j) ∧ poly m R a c w (fun j => L j) = 0 := by
  let x : ℤ := (c - a^2)*m
  let v := -(c-a^2) + x + x^2
  have ev : c-a^2+(R-2)*x+R*x^2 = R*v := by unfold v x; rw [hr]; ring
  let b := 2*(∑ j ∈ range m, w j) + R*m - 4*a*m
  obtain ⟨h,K,ek,hx,hk,hu⟩ := chooseH m R b v x minL (by omega) hr
  let H := 2*R*h
  obtain ⟨p,q,r,s,eq,hp,hq,hr',hs⟩ := splitFour H |(minL:ℤ)| K
    (by unfold H; have := abs_nonneg x; omega) hk hu
  let d := delta x p q r s
  have ub (j) : (minL:ℤ) < H + d j := by
    have ex : |x| < H - |(minL:ℤ)| := by unfold H; omega
    simp only [abs_lt] at hp hq hr' hs ex
    have := le_abs_self (minL:ℤ)
    unfold d delta; split <;> omega
  refine ⟨fun j => (H + d j).toNat,fun j => by change minL < (H + d j).toNat; have := ub j; omega, ?_⟩
  have ec (j) : ((H + d j).toNat:ℤ) = H + d j := Int.toNat_of_nonneg (by have := ub j; omega)
  simp only [ec,d]
  rw [expand m hm R a c H w hw he, ev, eq,ek]
  have em : R*m - 2*(m:ℤ)^2 = -(m:ℤ) := by rw [hr]; ring
  rw [em]; unfold H b; ring
end Quipu
