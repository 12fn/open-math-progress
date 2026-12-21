import Attain
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

open Finset
namespace OrdinalSched
variable {m : ℕ} {X : Input}

-- Maintain the offline loads, the target load and volume simultaneously.
theorem compress {ι : Type} [Fintype ι] (F : ι → ℕ → ℝ) (g : Good X)
    (big : Fintype.card ι < X.length) :
    ∃ Y : Input, Good Y ∧ Y.length < X.length ∧ ∀ b, ev Y (F b) = ev X (F b) := by
  classical
  let n := X.length
  let k : Fin n → ℕ := fun j => (X.get j).1
  let w : Fin n → ℝ := fun j => (X.get j).2
  let V : Fin n → ι → ℝ := fun j b => F b (k j)
  have nn (j) : 0 ≤ w j := g _ (List.get_mem X j)
  have dep : ¬LinearIndependent ℝ V := by
    intro li
    have := li.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_pi] at this
    exact big.not_ge this
  obtain ⟨d,rel,j,ne⟩ := Fintype.not_linearIndependent_iff.mp dep
  obtain ⟨d,hr,pos⟩ : ∃ d : Fin n → ℝ, (∑ j, d j • V j) = 0 ∧ 0 < d j := by
    rcases lt_or_gt_of_ne ne with neg|pos
    · exact ⟨fun a => -d a, by simp [neg_smul, sum_neg_distrib, rel], neg_pos.mpr neg⟩
    exact ⟨d,rel,pos⟩
  let T := univ.filter fun a => 0 < d a
  obtain ⟨z,hz,least⟩ := T.exists_min_image (fun a => w a / d a)
    ⟨j,mem_filter.mpr ⟨mem_univ _, pos⟩⟩
  have dz := (mem_filter.mp hz).2
  let t := w z / d z
  have t0 : 0 ≤ t := div_nonneg (nn _) dz.le
  let c := fun a => w a - t * d a
  have cz : c z = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ dz.ne').symm
  have cp (a) : 0 ≤ c a := by
    apply sub_nonneg.mpr
    rcases le_or_gt (d a) 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos t0 h).trans (nn a)
    exact (le_div_iff₀ h).mp (least a (mem_filter.mpr ⟨mem_univ _,h⟩))
  let S := univ.erase z
  refine ⟨S.toList.map (fun a => (k a, c a)),?_,?_,fun b => ?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact cp i
  · simp only [List.length_map,length_toList,S,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin]
    unfold n
    omega
  · have e := congrFun hr b
    simp only [sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, V] at e
    have ex : ev X (F b) = ∑ a, w a * F b (k a) := by
      change (X.map _).sum = _
      conv_lhs => rw [← List.ofFn_get X, List.map_ofFn, List.sum_ofFn]
      rfl
    rw [ex]
    change ((S.toList.map _).map _).sum = _
    rw [List.map_map, ← List.sum_toFinset _ S.nodup_toList, toList_toFinset]
    change ∑ a ∈ S, c a * F b (k a) = _
    rw [show S = univ.erase z from rfl, sum_erase _ (by rw [cz,zero_mul])]
    simp only [c, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, e, mul_zero, sub_zero]

theorem sparse {X : Input} (s t : Schedule m) (i : Fin m) (g : Good X) :
    ∃ Y : Input, Good Y ∧ Y.length ≤ m+2 ∧ volume Y = volume X ∧
      load s Y i = load s X i ∧ ∀ b, load t Y b = load t X b := by
  by_cases little : X.length ≤ m+2
  · exact ⟨X,g,little,rfl,rfl,fun _ => rfl⟩
  let F : Option (Option (Fin m)) → ℕ → ℝ
    | none => rank
    | some none => rc s i
    | some (some b) => rc t b
  obtain ⟨Z,gz,lt,eq⟩ := compress F g (by simp; omega)
  obtain ⟨Y,gy,small,vol,loadi,bins⟩ := sparse s t i gz
  exact ⟨Y,gy,small,vol.trans (eq none),loadi.trans (eq (some none)),
    fun b => (bins b).trans (eq (some (some b)))⟩
termination_by X.length

end OrdinalSched
