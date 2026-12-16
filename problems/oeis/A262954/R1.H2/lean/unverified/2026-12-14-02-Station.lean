import NewCrit
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}
open Majority (N mask spanT)
open Wide (Data chan layer panel square)
variable {f : ℕ → ℝ}
open Wide (uniqueAt present signal kept)
open Wide (transition plusDrop minusDrop span_big coord_upper location_nn location_le peak)
open Wide (length smear_lower)
variable {α β : ℝ}
open Spectrum (bits)
open Majority (row)
open Spectrum (Index freq)

def tones (D W : ℕ) : Finset Index :=
  (roughSet 2 D).sigma fun q => (Local.red q).filter fun b => b ∈ band q W

def atom (n D : ℕ) (α β : ℝ) (z : Index) :=
  (cyl n D z.1 α β:ℂ)*Wide.rootAmp n z.1 z.2

def sweep (n D W : ℕ) (α β t : ℝ) :=
  ∑ z ∈ tones D W with freq z≤t, atom n D α β z

theorem fieldSum_atoms (n D W i : ℕ) (α β : ℝ) :
    fieldSum n D W i α β = ∑ z ∈ tones D W, atom n D α β z * e ((i:ℝ)*freq z) := by
  rw [fieldSum,tones,sum_sigma]
  refine sum_congr rfl fun q hq => ?_
  have hp := (Wide.odd_mem.mp hq).1
  rw [Wide.simpleWaves,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [atom,← Spectrum.phase_eq hp i b,mul_assoc]
  simp only [Local.psi,Nat.cast_mul]
  congr 3
  ring

theorem freq_narrow (hw : 0<W) (z : Index) (hz : z ∈ tones D W) :
    -(2/(W:ℝ)) ≤ freq z ∧ freq z ≤ 2/(W:ℝ) := by
  obtain ⟨hd,hh⟩ := mem_sigma.mp hz
  have h₀ := (Wide.odd_mem.mp hd).1
  have ht := (mem_filter.mp (mem_filter.mp hh).2).2
  apply abs_le.mp
  rw [freq,abs_div,abs_of_pos (by positivity : (0:ℝ)<z.1),div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact_mod_cast ht.le

def quiet (n D W : ℕ) (α β v : ℝ) :=
    ∀ z ∈ tones D W, ‖sweep n D W α β (freq z)‖ ≤ v

theorem quiet.to_field (hw : 0<W) (hv : 0≤v) (hh : quiet n D W α β v) (i : ℕ) :
    ‖fieldSum n D W i α β‖ ≤ v*(32*i/(W:ℝ)+1) := by
  rw [fieldSum_atoms]
  apply (Spectrum.abel_est (freq_narrow (D:=D) hw) hh
    (neg_le_self (by positivity))
    hv (Nat.cast_nonneg i)).trans_eq
  ring

end
end A262954.Window
