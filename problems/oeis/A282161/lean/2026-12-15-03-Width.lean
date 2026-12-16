import Numerous
namespace A282161.Sum
open Finset
def gap (n : ℕ) := 5*n-5*n.sqrt^2
def clearLine (n t : ℕ) := gap n ≤ 6*t^4 ∨ 10*t^4 ≤ gap n
def line (t : ℕ) : Mark := (t,t^2)

lemma wide {n t : ℕ} (hw : 10*t^4+5 ≤ 10*n.sqrt)
    (hc : clearLine n t) (w : ℕ)
    (h₁ : 5*w^2 < 5*n-6*t^4) (h₂ : 5*n-6*t^4 < 5*w^2+4*(t^2)^2) : False := by
  have h₃ : w ≤ n.sqrt := Nat.le_sqrt.mpr (by rw [← sq];omega)
  rw [show (t^2)^2=t^4 by ring] at h₂
  have hw' : w=n.sqrt := by
    by_contra! h
    have h₆ : n.sqrt^2 ≤ n := by rw [sq]; exact Nat.sqrt_le _
    have h₇ := Nat.pow_le_pow_left (show w ≤ n.sqrt-1 by omega) 2
    zify [show 1≤n.sqrt by omega] at h₇
    have h₈ : w^2+2*n.sqrt≤n+1 := by
      zify at h₆ ⊢;linarith
    omega
  unfold clearLine gap at hc
  rw [hw'] at h₁ h₂
  omega

lemma line_kept {n t : ℕ} (hh : Hard n) (ht : Odd t) (h5 : ¬5 ∣ t)
    (hw : 10*t^4+5 ≤ 10*n.sqrt) (hc : clearLine n t) (M : ℕ) :
    line t ∈ lines n M ∧ remN n (line t) + 6*t^4 = 5*n := by
  classical
  have hp : 0<t := by omega
  have h₁ := Nat.sqrt_le_self n
  have h₂ : t^4 ≤ n.sqrt := by omega
  have h₃ : t^2 ≤ n.sqrt := (Nat.pow_le_pow_right hp (by decide : 2 ≤ 4)).trans h₂
  have ht₁ : t ≤ n.sqrt.sqrt := Nat.le_sqrt.mpr (by rwa [← sq])
  have ht₂ : t^2 ≤ (5*n).sqrt := Nat.le_sqrt.mpr (by rw [show t^2*t^2=t^4 by ring];omega)
  have he : remN n (line t)=5*n-6*t^4 := by
    unfold remN line
    dsimp
    rw [show 5*t^4+(t^2)^2=6*t^4 by ring]
  have hle : 6*t^4 ≤ 5*n := by nlinarith [Nat.sqrt_le n]
  have he' : remN n (line t)+6*t^4=5*n := by omega
  refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hp,ht₁⟩,
    mem_Icc.mpr ⟨pow_pos hp _,ht₂⟩⟩,hp,?_,?_,?_,?_⟩,he'⟩
  · change Pair t (↑(t^2:ℕ))
    exact ⟨8*(t:ℤ)^2,18*(t:ℤ)^2,by positivity,by positivity,by ring,by push_cast;ring⟩
  · have h : t^4%5=1 := by
      rw [Nat.pow_mod]
      have := Nat.mod_lt t (by decide : 0<5)
      interval_cases h : t%5 <;> first | decide | omega
    omega
  · have h := (odd_pow ht).2
    unfold Hard at hh
    omega
  · intro w _ he₁ he₂
    rw [he] at he₁ he₂
    exact (wide hw hc w he₁ he₂).elim

end A282161.Sum
