import RimCard
import CanonicalRoot
namespace OMA.A198014Work
open OMA.S_oeis_a198014

def boundaryCorners (M : MapData) := (outside M).filter
  (fun d => degree M d=2 ∧ degree M (face M d)=2)

theorem ite_three_two_eq_two (P : Prop) [Decidable P] :
    (if P then (3:ℕ) else 2)=2 ↔ ¬P := by split_ifs <;> simp_all

theorem boundary_corners_card {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    (hn : 0<n) : (boundaryCorners M).card=3 := by
  obtain ⟨d,hd,hw⟩ := canonical_start_exists h
  have ho : orbit (face M) d=outside M := orbit_eq_iff.mpr (mem_orbit.mp hd).symm
  have hc : (orbit (face M) d).card=6*n+7 := ho ▸ outside_card_boundary h
  unfold boundaryCorners
  rw [← ho,filter_orbit_image,Finset.card_image_of_injective _ (orbit_pow_injective (face M) d)]
  rw [hc]
  let a : Fin (6*n+7) := ⟨0,by omega⟩
  let b : Fin (6*n+7) := ⟨2*n+1,by omega⟩
  let c : Fin (6*n+7) := ⟨4*n+4,by omega⟩
  have he : (Finset.univ.filter (fun i : Fin (6*n+7) =>
      degree M ((face M^i.val) d)=2 ∧ degree M (face M ((face M^i.val) d))=2))={a,b,c} := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    have hs : face M ((face M^i.val) d)=(face M^(i.val+1)) d := by
      rw [pow_succ',Equiv.Perm.mul_apply]
    rw [hs,degree_from_boundaryWord h hd hw,degree_from_boundaryWord h hd hw,
      Nat.mod_eq_of_lt i.isLt,ite_three_two_eq_two,ite_three_two_eq_two,boundary_breaks n i.val hn i.isLt]
    simp only [Fin.ext_iff,a,b,c]
  rw [he]
  have hab : a≠b := by intro he; have hv := congrArg Fin.val he; dsimp [a,b] at hv; omega
  have hac : a≠c := by intro he; have hv := congrArg Fin.val he; dsimp [a,c] at hv; omega
  have hbc : b≠c := by intro he; have hv := congrArg Fin.val he; dsimp [b,c] at hv; omega
  simp [hab,hac,hbc]

end OMA.A198014Work
