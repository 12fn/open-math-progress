import ScaledBand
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

def gateAmp (c n r : ℕ) : ℂ :=
  (1/56)*∑ a ∈ permitted c n, conj (psi 56 (r*a))

def rootAmp (n q b : ℕ) := rootAvg n q (fun a => conj (psi q (b*a)))

theorem gate_mod (c n x : ℕ) : x%56 ∈ permitted c n ↔ safe c n x := by
  rw [permitted,mem_filter,mem_range,and_iff_right (Nat.mod_lt _ (by decide))]
  have hh : x%56 ≡ x [MOD 56] := Nat.mod_mod _ _
  unfold safe
  exact or_congr_right <| forall_congr' fun t => not_congr
    ⟨fun h => h.trans ((hh.pow 4).add_right _),fun h => h.trans ((hh.pow 4).symm.add_right _)⟩

theorem gate_expansion (c n x : ℕ) :
    ∑ r ∈ range 56, gateAmp c n r * psi 56 (r*x) =
      if safe c n x then (1:ℂ) else 0 := by
  have he (r) : gateAmp c n r * psi 56 (r*x) =
      1/56 * ∑ a ∈ permitted c n, chord 56 r x a := by
    rw [gateAmp,mul_assoc,sum_mul]
    exact congrArg (_*·) (sum_congr rfl fun a _ => mul_comm ..)
  have hh (a) (ha : a ∈ permitted c n) :
      (∑ r ∈ range 56, chord 56 r x a) = if x%56=a then (56:ℂ) else 0 := by
    have hl := mem_range.mp (mem_filter.mp ha).1
    rw [chord_sum (by decide)]
    simp only [Nat.ModEq,Nat.mod_eq_of_lt hl,Nat.cast_ofNat]
  simp_rw [he,← mul_sum]
  rw [sum_comm,sum_congr rfl hh,sum_ite_eq]
  simp only [gate_mod]
  split <;> norm_num

theorem root_mod (hd : 0<d) (n x : ℕ) : x%d ∈ blocked n d ↔ 8*x^4 ≡ 8*n+1 [MOD d] := by
  rw [blocked,mem_filter,mem_range,and_iff_right (Nat.mod_lt _ hd)]
  have hh := ((show x%d ≡ x [MOD d] from Nat.mod_mod _ _).pow 4).mul_left 8
  exact ⟨hh.symm.trans,hh.trans⟩

theorem root_delta (hd : 0<d) (n x : ℕ) :
    ∑ a ∈ blocked n d, ∑ q ∈ d.divisors, ram q x a =
      if 8*x^4 ≡ 8*n+1 [MOD d] then (d:ℂ) else 0 := by
  have he (a) (ha : a ∈ blocked n d) :
      (∑ q ∈ d.divisors, ram q x a) = if x%d=a then (d:ℂ) else 0 := by
    rw [Local.ram_all hd]
    simp only [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha).1)]
  rw [sum_congr rfl he,sum_ite_eq]
  simp only [root_mod hd]

theorem phase_lift (hw : shallow n X) (hm : d≤X) (ho : d%2=1) (hq : q∣d) (b x : ℕ) :
    ∑ a ∈ blocked n d, chord q b x a =
      (blocked n d).card*(rootAmp n q b * psi q (b*x)) := by
  have hp := Nat.pos_of_dvd_of_pos hq (show 0<d by omega)
  obtain ⟨k,rfl⟩ := hq
  have hk : k%2=1 := by
    rw [Nat.mul_mod] at ho
    have : q%2=0 ∨ q%2=1 := by omega
    rcases this with h|h <;> rw [h] at ho <;> simp at ho <;> omega
  have hh : repeats q (fun a => conj (psi q (b*a))) :=
    fun _ _ h => congrArg _ (psi_eq hp (h.mul_left b))
  unfold chord rootAmp
  rw [← mul_sum,lift_induction hw hp hm hk hh]
  ring

end
end A262954.Wide
