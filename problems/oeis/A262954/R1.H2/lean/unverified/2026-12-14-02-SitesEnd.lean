import CountSite
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

theorem safe_phase (n c i : ℕ) : safe c n (phase n+2*i) := by
  right
  intro t h
  have hv := h.of_dvd (by decide : 8 ∣ 56)
  rw [Nat.ModEq,Nat.add_mul_mod_self_left] at hv
  have hh := fourth_mod_eight i
  unfold phase at hv
  split at hv
  · omega
  · rw [zero_add] at hv;omega

theorem perm_bounds (c n : ℕ) : 28 ≤ (permitted c n).card ∧ (permitted c n).card ≤ 56 := by
  have hi : (range 28).image (fun i => phase n+2*i) ⊆ permitted c n := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hi;unfold phase;split <;> omega),
      safe_phase n c i⟩
  have hh := card_le_card hi
  rw [card_image_of_injective _ (by intro i j h;dsimp at h;omega),card_range] at hh
  exact ⟨hh,(card_filter_le ..).trans (card_range _).le⟩

def share (c n d : ℕ) : ℝ :=
  if c=2 ∨ 7∣d then 1 else (permitted c n).card/56

theorem share_bounds (c n d : ℕ) : 1/2 ≤ share c n d ∧ share c n d ≤ 1 := by
  have hl : (28:ℝ) ≤ (permitted c n).card := by exact_mod_cast (perm_bounds c n).1
  have hu : ((permitted c n).card:ℝ) ≤ 56 := by exact_mod_cast (perm_bounds c n).2
  unfold share
  split <;> constructor <;> linarith

theorem site_eq (hd : d%2=1) (c n : ℕ) :
    (mean c n d).re = share c n d * ((chi c d:ℝ)*(blocked n d).card/d) := by
  have hp : 0<d := by omega
  unfold share mean
  split
  · rename_i h
    rw [unrestricted h]
    push_cast
    simp only [← Complex.ofReal_intCast,← Complex.ofReal_natCast,← Complex.ofReal_ofNat,
      ← Complex.ofReal_mul,← Complex.ofReal_div,Complex.ofReal_re]
    ring
  · rename_i h
    have h₂ := Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2∣d by omega)
    have h₇ := (show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr
      (show ¬7∣d from fun hh => h (Or.inr hh))
    rw [projected hp (show Nat.Coprime 56 d from (h₂.pow_left 3).mul_left h₇)]
    push_cast
    simp only [← Complex.ofReal_intCast,← Complex.ofReal_natCast,← Complex.ofReal_ofNat,
      ← Complex.ofReal_mul,← Complex.ofReal_div,Complex.ofReal_re]
    ring

end
end A262954.Wide
