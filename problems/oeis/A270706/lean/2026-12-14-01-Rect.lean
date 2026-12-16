import Exact
namespace A270706.Smooth
open Finset
noncomputable section

def window (n X D : ℕ) := 0 < D ∧ 3*D^2 + G (X+1) ≤ 8*n+1 ∧ 8*n+1 ≤ 6*D^2
def remN (n i : ℕ) := (shift n ((i:ℤ)+1)).toNat
def stepG (i : ℕ) : ℝ := (G (i+2):ℝ) - G (i+1)

lemma rem_cast (n i : ℕ) : shift n ((i:ℤ)+1) = (8*(n:ℤ)+1) - G (i+1) := by
  simp only [shift,G]; push_cast; ring

lemma window.spec {n X D : ℕ} (h : window n X D) {i : ℕ} (hi : i ≤ X) :
    scaleOK D (remN n i) ∧ remN n i % 8 = 1 ∧ 0 < shift n ((i:ℤ)+1) ∧
    remN n i + G (i+1) = 8*n+1 := by
  have h' : G (i+1) ≤ G (X+1) := G_mono (by omega)
  obtain ⟨hd,hl,hu⟩ := h
  have hf := shift_mod n ((i:ℤ)+1)
  rw [rem_cast] at hf
  unfold scaleOK remN
  rw [rem_cast]
  have : 0 < D^2 := by positivity
  omega

lemma step_pos (i : ℕ) : 0 ≤ stepG i :=
  sub_nonneg.mpr (by exact_mod_cast G_mono (show i+1 ≤ i+2 by omega))

lemma step_mass {n X D : ℕ} (h : window n X D) :
    ∑ i ∈ range X, stepG i ≤ 3*(D:ℝ)^2 := by
  have he := sum_range_sub (fun i => (G (i+1):ℝ)) X
  change ∑ i ∈ range X, stepG i = _ at he
  rw [he]
  have hh : G (X+1) ≤ 3*D^2 := by have := h.2; omega
  exact (sub_le_self _ (by positivity)).trans (by exact_mod_cast hh)

lemma window.delta {n X D d i : ℕ} (h : window n X D) (hd : d ∈ mid D)
    (hi : i < X) :
    |wt D d (remN n i) - wt D d (remN n (i+1))| ≤ 18*(1/(D:ℝ)^3)*stepG i := by
  obtain ⟨hs,_,_,he⟩ := h.spec hi.le
  have he' : remN n (i+1) + G (i+2) = 8*n+1 := (h.spec hi).2.2.2
  have hm := G_mono (show i+1 ≤ i+2 by omega)
  have ht : (remN n i:ℝ) - remN n (i+1) = stepG i := by
    rw [stepG,sub_eq_sub_iff_add_eq_add]; exact_mod_cast (show
      remN n i + G (i+1) = G (i+2) + remN n (i+1) by omega)
  rw [←ht]
  exact wt_diff (by exact_mod_cast h.1) (by exact_mod_cast (mem_Ico.mp hd).1)
    (by positivity) (by exact_mod_cast (show remN n (i+1) ≤ remN n i by omega))
    (by exact_mod_cast hs.2)

lemma abel (f g : ℕ → ℝ) (X : ℕ) :
    ∑ i ∈ range X, g i * f i =
    g X * (∑ i ∈ range X, f i) +
      ∑ i ∈ range X, (g i - g (i+1)) * ∑ j ∈ range (i+1), f j := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [sum_range_succ,ih, sum_range_succ (fun i => (g i - g (i+1)) * ∑ j ∈ range (i+1), f j),
      sum_range_succ f]
    ring

def rect (n d j : ℕ) := ∑ q ∈ Icc 1 d, row n d j 0 q

lemma rect_sum {n X D d j : ℕ} (h : window n X D) (hd : d ∈ mid D) (hj : j ≤ X) :
    rect n d j = ∑ i ∈ range j, (truncSum d (remN n i):ℝ) := by
  have hd0 := h.1.trans_le (mem_Ico.mp hd).1
  simp only [rect,row,segment,rwave,zero_mul,zero_add,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [←full_transform hd0, wave_trunc_one (h.spec ((mem_range.mp hi).le.trans hj)).2.2.1.le]
  rfl

def half (n X : ℕ) : ℝ := (∑ i ∈ range X, (total (remN n i):ℝ))/2

lemma smooth_rect {n X D : ℕ} (h : window n X D) (M : ℝ) :
    half n X - X*M =
      ∑ d ∈ mid D, (wt D d (remN n X)*(rect n d X - X*M) +
        ∑ i ∈ range X, (wt D d (remN n i)-wt D d (remN n (i+1))) *
          (rect n d (i+1) - ((i+1:ℕ):ℝ)*M)) := by
  let f (d i : ℕ) := (truncSum d (remN n i):ℝ)-M
  let g (d i : ℕ) := wt D d (remN n i)
  have he (i : ℕ) (hi : i ∈ range X) :
      (total (remN n i):ℝ)/2-M = ∑ d ∈ mid D, g d i * f d i := by
    obtain ⟨hs,h8,_⟩ := h.spec (mem_range.mp hi).le
    simp only [f,g,mul_sub,sum_sub_distrib,←sum_mul,wt_all h.1 hs,one_mul]
    linarith [smooth_exact h.1 hs h8]
  have hj (d : ℕ) (hd : d ∈ mid D) (j : ℕ) (hj : j ≤ X) :
      ∑ i ∈ range j, f d i = rect n d j - j*M := by
    rw [rect_sum h hd hj]
    simp only [f,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range]
  conv_lhs => rw [half,sum_div,show (X:ℝ)*M = ∑ _i ∈ range X, M by simp,←sum_sub_distrib,
    sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [abel (f d) (g d),hj d hd X le_rfl]
  congr 1
  exact sum_congr rfl fun i hi => congrArg (_ * ·) (hj d hd (i+1) (mem_range.mp hi))

end
end A270706.Smooth
