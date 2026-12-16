import Projector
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

theorem band_iff (ha : a<d) :
    a ∈ band d W ↔ a≠0 ∧ W*min a (d-a) < 2*d := by
  have hh : ((a:ℤ).bmod d).natAbs = min a (d-a) := by
    rw [Int.bmod_def,Int.emod_eq_of_lt (by omega) (by exact_mod_cast ha)]
    split <;> omega
  rw [band,mem_filter,mem_erase,mem_range,hh,and_iff_left ha]

theorem selected_scale (hk : 0<k) (hd : 0<d) (W a : ℕ) :
    selected (k*d) W (k*a) = selected d W a := by
  have h₁ := band_iff (W:=W) (Nat.mod_lt (k*a) (Nat.mul_pos hk hd))
  rw [Nat.mul_mod_mul_left,← Nat.mul_sub,Nat.mul_min_mul_left,
      mul_left_comm W k,mul_left_comm 2 k,Nat.mul_lt_mul_left hk,
      mul_ne_zero_iff,and_iff_right hk.ne'] at h₁
  simp only [selected,Nat.mul_mod_mul_left,h₁,band_iff (Nat.mod_lt a hd)]

theorem scaled_projection (hd : 0<d) (hq : q∣d) (r b W i : ℕ) :
    projector (56*d) W (fun x => psi 56 (r*x) * psi q (b*x)) i =
      selected (56*q) W (q*r+56*b)*(psi 56 (r*i)*psi q (b*i)) := by
  have h₁ := Nat.pos_of_dvd_of_pos hq hd
  obtain ⟨k,hk⟩ := hq
  have h₂ : 0<k := by rw [hk] at hd;exact Nat.pos_of_mul_pos_left hd
  have he : 56*d=k*(56*q) := by rw [hk];ring
  have hh (x) : psi 56 (r*x)*psi q (b*x) =
      psi (56*d) ((k*(q*r+56*b))*x) := by
    rw [he,mul_assoc k,psi_cancel h₂,add_mul,mul_assoc,mul_assoc,psi_add,
      psi_cancel (by decide : 0<56),mul_comm 56 q,psi_cancel h₁]
  simp_rw [hh,project_plane (by positivity : 0<56*d)]
  rw [he,selected_scale h₂ (by positivity)]

end
end A262954.Wide
