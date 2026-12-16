import ChooseMoment
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}

def flagged (b w j l : ℕ) :=
  (range (2^b)).filter fun n =>
    1/(meshSize w:ℝ) ≤ |drift (part (2^j) (markAt (meshSize w) (2^j) l)) n|

theorem flag_bound (hb : 18≤b) (hw : 64≤w) (hu : b≤2^w)
    (hl : 65536*w≤j) (hj : j<endB b) (hm : l ≤ meshSize w) :
    (flagged b w j l).card ≤ 64*2^driftExp b := by
  let M := markAt (meshSize w) (2^j) l
  let S := part (2^j) M
  have hp : 2≤2^j := Nat.le_self_pow (by omega) _
  have hM : M ≤ 2^(j+1) := by
    have h := (Nat.mul_le_mul_right (2^j/meshSize w) hm).trans (Nat.mul_div_le _ _)
    rw [pow_succ']
    unfold M markAt
    omega
  have hs : S ⊆ Ioc (2^j) (2^(j+1)) := by
    intro p hh
    obtain ⟨⟨h₁,h₂⟩,_⟩ := part_mem.mp hh
    exact mem_Ioc.mpr ⟨h₁,h₂.trans hM⟩
  have hf : flagged b w j l ⊆ range (2^momentSize b j) :=
    (filter_subset _ _).trans (range_mono (Nat.pow_le_pow_right (by decide) (le_max_left ..)))
  have he := Typical.count_bad (extend_grid b j) (part_primes hp hM) (order_mesh hu hw j)
    hs (by positivity) (by positivity) (by unfold meshSize;positivity) hf
    (fun n h => (mem_filter.mp h).2)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(2^j)^momentOrder b j)
  apply he.trans
  rw [meshSize,show (64:ℕ)=2^6 by decide,← pow_mul,← pow_mul,← pow_add 2 6 (404*w*3),
    ← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := size_exponent hb hw hl hj
  omega

end
end A262954.Window
