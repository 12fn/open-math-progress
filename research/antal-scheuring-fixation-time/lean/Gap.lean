import Pair
open Finset
namespace Fast
noncomputable section

def wt (n k : ℕ) : ℝ := if k = 0 then 0 else 1 / ((n-k : ℕ) : ℝ)

lemma lagSum {q : ℕ → ℝ} {n : ℕ} (s : Shape q n) (d : ℕ) (hd : d < n) :
    0 ≤ ∑ p ∈ tri (n-1-d),
      (wt n p.2 * X q d p + wt n (n-1-d-p.1) * Y q d p) := by
  apply weighted _ _ (by simp [wt])
  · intro k hk
    simp only [wt, Nat.succ_ne_zero, ↓reduceIte]
    have h : 0 < n-(k+1) := by omega
    split
    · positivity
    · exact one_div_le_one_div_of_le (by exact_mod_cast h) (by exact_mod_cast
        (show n-(k+1) ≤ n-k by omega))
  · intro a i b j _ hi _ ba aj ji
    exact s.pair (by omega) ba aj ji

def rows (n : ℕ) := (range (n-1)).sigma fun l =>
  (range (l+1)) ×ˢ (range (n-(l+1)))
def cols (n : ℕ) := (range n).sigma fun d => tri (n-1-d)

@[simp] lemma mem_rows {n l a b : ℕ} :
    (⟨l,(a,b)⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ rows n ↔ a ≤ l ∧ l+1+b < n := by
  simp [rows]; omega

@[simp] lemma mem_cols {n d a i : ℕ} :
    (⟨d,(a,i)⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ cols n ↔ a < i ∧ i+d < n := by
  simp [cols]; omega

def A (q : ℕ → ℝ) (n l a b : ℕ) :=
    1/((n-(l+1) : ℕ) : ℝ) * (q a * (1-q (l+1+b)/q (l+1)))
def B (q : ℕ → ℝ) (l a b : ℕ) :=
    1/((l+1 : ℕ) : ℝ) * (q (l+1+b) * (1-q a/q l))

lemma regroupA (q : ℕ → ℝ) (n : ℕ) :
    ∑ p ∈ rows n, A q n p.1 p.2.1 p.2.2 =
    ∑ p ∈ cols n, wt n p.2.2 * X q p.1 p.2 := by
  apply sum_nbij' (fun ⟨l,(a,b)⟩ => ⟨b,(a,l+1)⟩) (fun ⟨d,(a,i)⟩ => ⟨i-1,(a,d)⟩)
  · rintro ⟨l,a,b⟩ h; simp at *; omega
  · rintro ⟨d,a,i⟩ h; simp at *; omega
  · rintro ⟨l,a,b⟩ h; simp
  · rintro ⟨d,a,i⟩ h; simp at *; omega
  · rintro ⟨l,a,b⟩ h; simp [wt,X,A]

lemma regroupB (q : ℕ → ℝ) (n : ℕ) :
    ∑ p ∈ rows n, B q p.1 p.2.1 p.2.2 =
    ∑ p ∈ cols n, wt n (n-1-p.1-p.2.1) * Y q p.1 p.2 := by
  apply sum_nbij' (fun ⟨l,(a,b)⟩ => ⟨l-a,(a,a+1+b)⟩) (fun ⟨d,(a,i)⟩ => ⟨a+d,(a,i-(a+1))⟩)
  · rintro ⟨l,a,b⟩ h; simp at *; omega
  · rintro ⟨d,a,i⟩ h; simp at *; omega
  · rintro ⟨l,a,b⟩ h; simp at *; omega
  · rintro ⟨d,a,i⟩ h; simp at *; omega
  · rintro ⟨l,a,b⟩ h
    simp at h
    simp only [B,wt,Y,if_neg (show n-1-(l-a)-a ≠ 0 by omega),
      show n-(n-1-(l-a)-a) = l+1 by omega,
      show a+1+b+(l-a) = l+1+b by omega, show a+(l-a) = l by omega]

lemma gap {q : ℕ → ℝ} {n : ℕ} (s : Shape q n) :
    0 ≤ ∑ l ∈ range (n-1), ∑ a ∈ range (l+1), ∑ b ∈ range (n-(l+1)),
      (A q n l a b + B q l a b) := by
  have h := sum_nonneg (s := range n) (fun d hd => lagSum s d (mem_range.mp hd))
  rw [sum_sigma'] at h
  change 0 ≤ ∑ p ∈ cols n, _ at h
  rw [sum_add_distrib, ← regroupA, ← regroupB, ← sum_add_distrib] at h
  unfold rows at h
  rw [sum_sigma] at h
  simp only [sum_product] at h
  exact h
