import Packed
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
open Local (psi chord ram psi_add psi_eq psi_cancel chord_sum mem_red red)
open scoped ComplexConjugate

def clear (c n : ℕ) := ∀ x, safe c n x

theorem clear_two (n : ℕ) : clear 2 n := fun _ => Or.inl rfl

theorem clear_mod (hh : 2≤n%8) (c : ℕ) : clear c n := by
  intro x
  right
  intro t he
  have hv := he.of_dvd (by decide : 8∣56)
  rw [Nat.ModEq,Nat.add_mul_mod_self_left] at hv
  have hd : x=2*(x/2) ∨ x=1+2*(x/2) := by omega
  have hl := fourth_mod_eight (x/2)
  rcases hd with h|h <;> rw [h] at hv <;> omega

theorem permitted_clear (hc : clear c n) : permitted c n = range 56 :=
  filter_true_of_mem (fun i _ => hc i)

theorem gate_clear (hc : clear c n) (hr : r∈range 56) :
    gateAmp c n r = if r=0 then 1 else 0 := by
  rw [gateAmp,permitted_clear hc,← map_sum]
  have he : (∑ a ∈ range 56, psi 56 (r*a)) = if 56∣r then (56:ℂ) else 0 := by
    simpa only [mul_comm r,Nat.cast_ofNat] using Local.psi_ortho (by decide : 0<56) r
  rw [he]
  have : 56∣r ↔ r=0 := by have := mem_range.mp hr;omega
  simp only [this]
  split
  · rw [map_ofNat];norm_num
  norm_num

def simpleWaves (n W q i : ℕ) :=
  ∑ b ∈ red q with b ∈ band q W, rootAmp n q b * psi q (b*i)

theorem simple_shape (hc : clear c n) (hq : 0<q) (W i : ℕ) :
    reducedWaves c n W q i = simpleWaves n W q i := by
  rw [reducedWaves,simpleWaves,sum_filter]
  refine sum_congr rfl fun b hb => ?_
  have h₀ : 0∈range 56 := by simp
  rw [sum_eq_single_of_mem 0 h₀]
  · rw [atom,gate_clear hc h₀,if_pos rfl,mul_zero,zero_add,
      selected_scale (by decide : 0<56) hq,selected,Nat.mod_eq_of_lt (mem_red.mp hb).1]
    split <;> simp
  intro r hr h
  rw [atom,gate_clear hc hr,if_neg h,zero_mul,zero_mul]

theorem reduced_empty (hw : 112*q≤W) (c n i : ℕ) : reducedWaves c n W q i=0 := by
  simp [reducedWaves,atom,selected,band_empty (by omega : 2*(56*q)≤W)]

theorem short_clear (hc : clear c n) (hq : 0<q) (hw : 2*q≤W) (i : ℕ) :
    reducedWaves c n W q i = 0 := by
  rw [simple_shape hc hq]
  simp [simpleWaves,band_empty hw]

end
end A262954.Wide
