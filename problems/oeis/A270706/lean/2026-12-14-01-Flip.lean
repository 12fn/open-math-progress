import TwoRare
namespace A270706.Interval
open Finset Real Filter
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

def taper (L : ℝ) (d : ℕ) := exp (-log d / L)
def w (L : ℝ) (d : ℕ) := taper L d / d
def S (L : ℝ) (P D : ℕ) := ∑ d ∈ denoms P D, (chi d:ℝ)*w L d
def T (L : ℝ) (P D : ℕ) := ∑ d ∈ denoms P D, |(chi d:ℝ)| *w L d

lemma w_nn (L : ℝ) (d : ℕ) : 0 ≤ w L d := by unfold w taper;positivity
lemma w_one (L : ℝ) : w L 1 = 1 := by simp [w,taper]

lemma taper_mono {L : ℝ} (hL : 0 < L) {a b : ℕ} (ha : 0 < a) (h : a ≤ b) :
    taper L b ≤ taper L a := by
  unfold taper
  exact exp_le_exp.mpr (div_le_div_of_nonneg_right
    (neg_le_neg (Real.log_le_log (by positivity) (by exact_mod_cast h))) hL.le)

lemma w_le {L : ℝ} (hL : 0 < L) {d : ℕ} (hd : 0 < d) : w L d ≤ 1/(d:ℝ) := by
  have h := taper_mono hL (a := 1) (by decide) hd
  exact div_le_div_of_nonneg_right (by simpa [taper] using h : taper L d ≤ 1) (by positivity)

lemma w_mono {L : ℝ} (hL : 0 < L) {a b : ℕ} (ha : 0 < a) (h : a ≤ b) :
    w L b ≤ w L a :=
  (div_le_div_of_nonneg_right (taper_mono hL ha h) (by positivity : 0 ≤ (b:ℝ))).trans
    (div_le_div_of_nonneg_left (by unfold taper;positivity) (by positivity) (by exact_mod_cast h))

lemma w_mul (L : ℝ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    w L (a*b) = w L a * w L b := by
  unfold w taper
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),neg_add,add_div,
    Real.exp_add,div_mul_div_comm]

lemma add_last (f : ℕ → ℝ) (d : ℕ) :
    ∑ i ∈ denoms 1 (d+1), f i = ∑ i ∈ denoms 1 d, f i + f (d+1) := by
  have h (x : ℕ) : denoms 1 x = Icc 1 x := by ext;simp [denoms]
  rw [h,h,sum_Icc_succ_top (by omega)]

lemma rise {L : ℝ} (hL : 0 < L) (d : ℕ) :
    0 ≤ S L 1 (d+1) - (charSum (d+1):ℝ) * w L (d+2) -
      (S L 1 d - (charSum d:ℝ) * w L (d+1)) ∧
    S L 1 (d+1) + (2-(charSum (d+1):ℝ)) * w L (d+2) ≤
      S L 1 d + (2-(charSum d:ℝ)) * w L (d+1) := by
  have hv := w_mono hL (Nat.succ_pos d) (Nat.le_succ _)
  obtain ⟨ha,hb⟩ := charSum_bds (d+1)
  have h1 := mul_le_mul_of_nonneg_left hv ha
  have h2 := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hb)
  unfold S
  rw [add_last]
  rw [charSum_step,Int.cast_add] at h1 h2 ⊢
  constructor <;> linarith


lemma S_small {L : ℝ} (hL : 0 < L) (d : ℕ) (hd : 0 < d) (hd' : d ≤ 7) :
    99/100 ≤ S L 1 d ∧ S L 1 d ≤ 4/3 := by
  have h3 : w L 3 ≤ 1/3 := by simpa using w_le hL (by decide : 0 < 3)
  have h5 : w L 5 * 5 ≤ w L 3 * 3 := by
    simpa [w] using taper_mono hL (by decide : 0 < 3) (by decide : 3 ≤ 5)
  have h7 : w L 7 * 7 ≤ w L 3 * 3 := by
    simpa [w] using taper_mono hL (by decide : 0 < 3) (by decide : 3 ≤ 7)
  have hs (j : ℕ) : S L 1 (j+1) = S L 1 j + (chi (j+1):ℝ)*w L (j+1) := add_last _ _
  have h0 : S L 1 0 = 0 := by simp [S,denoms]
  have h1 : S L 1 1 = 1 := by simpa [h0,chi,w_one] using hs 0
  have h2 : S L 1 2 = S L 1 1 := by have := hs 1;norm_num [chi] at this;assumption
  have e3 : S L 1 3 = S L 1 2 + w L 3 := by have := hs 2;norm_num [chi] at this;assumption
  have e4 : S L 1 4 = S L 1 3 := by have := hs 3;norm_num [chi] at this;assumption
  have e5 : S L 1 5 = S L 1 4 - w L 5 := by have := hs 4;norm_num [chi] at this;linarith
  have e6 : S L 1 6 = S L 1 5 := by have := hs 5;norm_num [chi] at this;assumption
  have e7 : S L 1 7 = S L 1 6 - w L 7 := by have := hs 6;norm_num [chi] at this;linarith
  interval_cases d <;> constructor <;> linarith [w_nn L 3,w_nn L 5,w_nn L 7]

lemma S_bounds {L : ℝ} (hL : 0 < L) {d : ℕ} (hd : 0 < d) :
    99/100 ≤ S L 1 d ∧ S L 1 d ≤ 4/3 := by
  by_cases h : d ≤ 7
  · exact S_small hL d hd h
  have hm : Monotone (fun d => S L 1 d - (charSum d:ℝ)*w L (d+1)) :=
    monotone_nat_of_le_succ fun i => sub_nonneg.mp (rise hL i).1
  have ha : Antitone (fun d => S L 1 d + (2-(charSum d:ℝ))*w L (d+1)) :=
    antitone_nat_of_succ_le fun i => (rise hL i).2
  have h1 := hm (show 7 ≤ d by omega)
  have h2 := ha (show 3 ≤ d by omega)
  simp only [show charSum 7 = 0 by decide, show charSum 3 = 2 by decide,Int.cast_zero,
    Int.cast_ofNat] at h1 h2
  constructor
  · linarith [(S_small hL 7 (by decide) le_rfl).1,
      mul_nonneg (charSum_bds d).1 (w_nn L (d+1))]
  · linarith [(S_small hL 3 (by decide) (by decide)).2,
      mul_nonneg (sub_nonneg.mpr (charSum_bds d).2) (w_nn L (d+1))]

end
end A270706.Interval
