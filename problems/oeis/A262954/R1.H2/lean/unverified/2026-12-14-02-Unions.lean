import MeshCount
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

def flaggedBlock (b w j : ℕ) :=
  (range (meshSize w+1)).biUnion (flagged b w j)
def flaggedAll (b w : ℕ) :=
  (Ico (65536*w) (endB b)).biUnion (flaggedBlock b w)

theorem bflag_bound (hb : 18≤b) (hw : 64≤w) (hu : b≤2^w)
    (hl : 65536*w≤j) (hj : j<endB b) :
    (flaggedBlock b w j).card ≤ (meshSize w+1)*(64*2^driftExp b) := by
  apply card_biUnion_le.trans
  apply le_trans (b:=∑ _l ∈ range (meshSize w+1),64*2^driftExp b)
  · exact sum_le_sum fun l h => flag_bound hb hw hu hl hj (Nat.le_of_lt_succ (mem_range.mp h))
  rw [sum_const,card_range,smul_eq_mul]

theorem all_cost (hb : 18≤b) (hw : 64≤w) (hu : b≤2^w) :
    (flaggedAll b w).card ≤ b*((meshSize w+1)*(64*2^driftExp b)) := by
  apply card_biUnion_le.trans
  apply le_trans (b:=∑ _j ∈ Ico (65536*w) (endB b),(meshSize w+1)*(64*2^driftExp b))
  · exact sum_le_sum fun j h => bflag_bound hb hw hu (mem_Ico.mp h).1 (mem_Ico.mp h).2
  rw [sum_const,Nat.card_Ico,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (by unfold endB;omega)

theorem all_bound (hw : 64≤w) (hl : 2^30*w≤b) (hu : b≤2^w) :
    (flaggedAll b w).card ≤ 2^(681*b/1000) := by
  have hm : meshSize w+1 ≤ 2^(404*w+1) := by
    rw [meshSize,pow_succ]
    have : 0<2^(404*w) := by positivity
    omega
  apply (all_cost (by omega) hw hu).trans
  apply (Nat.mul_le_mul hu (Nat.mul_le_mul_right _ hm)).trans
  rw [show (64:ℕ)=2^6 by decide,← pow_add 2 6,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold driftExp;omega)

theorem calm_outside (hw : 64≤w) (hl : 2^30*w≤b) (hu : b≤2^w) (hn : n<2^b)
    (hf : n∉flaggedAll b w) : calm n (zone w) (2^endB b) (slack w) := by
  have h : 65536*w ≤ endB b := by unfold endB;omega
  refine from_regular h (by positivity) (Nat.le_self_pow (by omega) 2)
    (pow_dvd_pow 2 (by omega : 404*w≤65536*w)) ?_ (mesh_slack hw hu (by unfold endB;omega))
  intro j hj l hm
  by_contra! hd
  exact hf (mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr ⟨l,mem_range.mpr (Nat.lt_succ_of_le hm),
    mem_filter.mpr ⟨mem_range.mpr hn,hd⟩⟩⟩)

end
end A262954.Window
