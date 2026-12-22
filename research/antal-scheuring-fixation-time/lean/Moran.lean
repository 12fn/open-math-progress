import Time
open Finset
namespace Fast
noncomputable section

def Q (f g : ℕ → ℝ) (k : ℕ) := ∏ i ∈ range k, g (i+1)/f (i+1)
def up (n : ℕ) (f g : ℕ → ℝ) (i : ℕ) : ℝ :=
    (i : ℝ)*f i/((i : ℝ)*f i + ((n-i : ℕ) : ℝ)*g i) * (((n-i : ℕ) : ℝ)/n)
def tfix (n : ℕ) (f g : ℕ → ℝ) :=
    ∑ l ∈ range (n-1), D (Q f g) (l+1) * R (Q f g) n (l+1) /
      (up n f g (l+1) * Q f g (l+1) * D (Q f g) n)

def Positive (n : ℕ) (f : ℕ → ℝ) := ∀ i, 1 ≤ i → i < n → 0 < f i

theorem moran {n : ℕ} (hn : 2 ≤ n) {f g : ℕ → ℝ}
    (hf : Positive n f) (hg : Positive n g)
    (rat : ∀ i j, 1 ≤ i → i ≤ j → j < n → g j/f j ≤ g i/f i) :
    tfix n f g ≤ (n : ℝ) * (n-1 : ℝ) := by
  have hq : ∀ i < n, 0 < Q f g i := by
    intro i hi
    induction i with
    | zero => simp [Q]
    | succ i ih =>
      unfold Q
      rw [prod_range_succ]
      exact mul_pos (ih (by omega)) (div_pos (hg _ (by omega) hi) (hf _ (by omega) hi))
  have hstep : ∀ i, Q f g (i+1) = Q f g i * (g (i+1)/f (i+1)) :=
    fun i => prod_range_succ _ _
  have s : Shape (Q f g) n := by
    refine ⟨hq, ?_⟩
    intro i j hij hj
    rw [hstep, hstep i, mul_div_cancel_left₀ _ (hq j (by omega)).ne',
      mul_div_cancel_left₀ _ (hq i (by omega)).ne']
    exact rat _ _ (by omega) (by omega) hj
  have hd : 0 < D (Q f g) n := sum_pos (fun i hi => hq i (mem_range.mp hi))
    ⟨0,mem_range.mpr (by omega)⟩
  apply le_trans (le_of_eq _) (time_bound hn s)
  apply sum_congr rfl
  intro l hl
  simp at hl
  have h1 := hf (l+1) (by omega) (by omega)
  have h2 := hg (l+1) (by omega) (by omega)
  have h3 := hq l (by omega)
  have h4 : 0 < n-(l+1) := by omega
  have h5 : 0 < n := by omega
  have h6 : 0 < ((l+1 : ℕ) : ℝ)*f (l+1) + ((n-(l+1) : ℕ) : ℝ)*g (l+1) := by positivity
  simp only [up,holding,Nat.add_sub_cancel,hstep]
  field_simp

def Affine (f : ℕ → ℝ) := ∃ a b : ℝ, ∀ i : ℕ, f i = a * i + b

theorem third {n : ℕ} (hn : 2 ≤ n) {f g : ℕ → ℝ}
    (hf : Positive n f) (hg : Positive n g)
    (af : Affine f) (ag : Affine g)
    (left : f 1 - g 1 < 0) (right : 0 < f (n-1) - g (n-1)) :
    tfix n f g ≤ (n : ℝ) * (n-1 : ℝ) := by
  apply moran hn hf hg
  intro i j hi hij hj
  obtain ⟨a,b,F⟩ := af
  obtain ⟨c,d,G⟩ := ag
  have hp : 0 < g 1 * f (n-1) - f 1 * g (n-1) := by
    have h := mul_pos (neg_pos.mpr left) (hf (n-1) (by omega) (by omega))
    have h' := mul_pos right (hf 1 le_rfl (by omega))
    nlinarith only [h,h']
  simp only [F,G,Nat.cast_one] at hp
  have det : 0 ≤ a*d-b*c := by
    have h : (1 : ℝ) ≤ ((n-1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n-1 by omega)
    by_contra! bad
    nlinarith only [hp,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) bad.le]
  rw [div_le_div_iff₀ (hf j (by omega) hj) (hf i hi (by omega)), F, F, G, G]
  have h : (i : ℝ) ≤ j := by exact_mod_cast hij
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) det]

#print axioms moran
#print axioms third
