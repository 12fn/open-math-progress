import BoxAggregate4
namespace FourSquareRefinement.Boxes
open Finset QuarticEdge
variable {p q K R D N : ℕ} {v : ZMod p} {x y a b u w : ℤ}

open Real
lemma log_ratio : log ((1000:ℝ)/607) ≤ 4999/10000 := by
  have hh : ((16487:ℝ)/10000)^2≤Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have ht := Real.log_le_log (by norm_num) hh
  rw [Real.log_pow,Real.log_exp] at ht
  norm_num at ht
  have he : log ((1000:ℝ)/607)=log (16487/10000)+log (10000000/(607*16487)) := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [he]
  linarith only [ht,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10000000/(607*16487))]

lemma slope {A B : ℝ} (hA : 0<A) (hB : 0<B) :
    A*log (B/A)≤(4999/10000-1)*A+607*B/1000 := by
  have he : log (B/A)=log ((1000:ℝ)/607)+log (607*B/(1000*A)) := by
    rw [← log_mul (by norm_num) (by positivity)]
    congr 1;field_simp
  rw [he]
  have h := log_le_sub_one_of_pos (by positivity : 0<607*B/(1000*A))
  have hh := mul_le_mul_of_nonneg_left (add_le_add log_ratio h) hA.le
  apply hh.trans
  apply le_of_eq
  field_simp
  ring

lemma side_pos (p : ℕ) : 0< side p := by unfold side; positivity

lemma side_limit (hp : 0<p) : 2*(side p)^2≤2^63*p := by
  have ht : (p.sqrt+1)^2 ≤ 4*p := by
    have hh : 1≤p.sqrt := Nat.le_sqrt'.mpr (by omega)
    nlinarith [Nat.pow_le_pow_left (show p.sqrt+1≤2*p.sqrt by omega) 2,
      show p.sqrt^2≤p from Nat.le_sqrt'.mp le_rfl]
  unfold side
  rw [mul_pow]
  linarith

lemma side_log (hp : 0<p) : log ((↑(2*(side p)^2:ℕ)):ℝ) ≤ log p+44 := by
  have he : ((2*(side p)^2:ℕ):ℝ)≤2^63*p := by exact_mod_cast side_limit hp
  have hs := side_pos p
  have hh := log_le_log (by positivity) he
  rw [log_mul (by positivity) (by positivity),log_pow] at hh
  norm_num at hh
  push_cast
  linarith [Real.log_two_lt_d9]


end FourSquareRefinement.Boxes
