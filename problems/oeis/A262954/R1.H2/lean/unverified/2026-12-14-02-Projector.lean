import RootAverage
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

def projector (N W : ℕ) (F : ℕ → ℂ) (i : ℕ) :=
  (1/(N:ℂ))*∑ h ∈ band N W, ∑ x ∈ range N, chord N h i x * F x

theorem project_mul (N W i : ℕ) (c : ℂ) (F : ℕ → ℂ) :
    projector N W (fun x => c*F x) i = c*projector N W F i := by
  unfold projector
  simp_rw [mul_left_comm (chord ..) c,← mul_sum]
  ring

theorem project_sum {α : Type} (S : Finset α) (F : α → ℕ → ℂ) (N W i : ℕ) :
    projector N W (fun x => ∑ a ∈ S,F a x) i = ∑ a ∈ S, projector N W (F a) i := by
  unfold projector
  rw [← mul_sum,sum_comm (s:=S)]
  congr 1
  exact sum_congr rfl fun h _ => by simp_rw [mul_sum];rw [sum_comm]

def selected (N W a : ℕ) : ℂ := if a%N ∈ band N W then 1 else 0

theorem project_plane (hd : 0<d) (W a i : ℕ) :
    projector d W (fun x => psi d (a*x)) i = selected d W a * psi d (a*i) := by
  have hh (h) (he : h ∈ band d W) :
      (∑ x ∈ range d, chord d h i x * psi d (a*x)) =
        if a%d=h then psi d (a*i)*d else 0 := by
    have hl := mem_range.mp (mem_erase.mp (mem_filter.mp he).1).2
    have ht (x) : chord d h i x * psi d (a*x) =
        psi d (h*i) * chord d x a h := by
      rw [chord,chord,mul_comm x a,mul_comm x h];ring
    simp_rw [ht,← mul_sum,chord_sum hd]
    simp only [show a ≡ h [MOD d] ↔ a%d=h by rw [Nat.ModEq,Nat.mod_eq_of_lt hl]]
    split
    · rename_i hv
      have hx : a ≡ h [MOD d] := by rw [Nat.ModEq,Nat.mod_eq_of_lt hl,hv]
      rw [psi_eq hd (hx.mul_right i)]
    rw [mul_zero]
  rw [projector,sum_congr rfl hh,sum_ite_eq,selected]
  split
  · have : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  ring

theorem chord_exponential (d h i x : ℕ) :
    chord d h i x = Wave.e (((i:ℝ)-x)*(h/(d:ℝ))) := by
  rw [chord,psi,psi,← Wave.e_sub]
  push_cast;ring_nf

def gateRoot (c n d x : ℕ) : ℂ :=
  if safe c n x ∧ 8*x^4 ≡ 8*n+1 [MOD d] then 1 else 0

theorem tone_project (c n d W i : ℕ) :
    tone (fun k => band k W) c n d i =
      (chi c d:ℂ)*projector (56*d) W (gateRoot c n d) i := by
  unfold tone projector gateRoot
  rw [sum_comm]
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,chord_exponential]
  unfold sites;ring

end
end A262954.Wide
