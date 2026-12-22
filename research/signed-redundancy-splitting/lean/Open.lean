import Signed
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Stability under perturbations of the observed law, including refitting. -/
namespace Signed
noncomputable section
open Filter Topology Real Set
open scoped Classical

def Violates (r : Table) :=
  (∀ i, 0 < r i) ∧ alone true r < common true r ∧ -alone false r < -common false r

lemma strictTests (i : Cell) :
    a p i ≠ 1 ∧ b p i ≠ 1 ∧ jnt p i ≠ 1 ∧ c p i ≠ 1 := by
  revert i
  simp only [Cell, Fin.forall_iff_succ, Fin.forall_fin_zero, and_true]
  simp only [c,jnt,a,b,ms,ma,mb,sa,sb,ab,flipS,flipA,flipB,p,Matrix.cons_val,
      Matrix.cons_val_succ,Matrix.cons_val_zero]
  norm_num

lemma regular (i : Cell) :
    ContinuousAt (fun r => a r i) p ∧ ContinuousAt (fun r => b r i) p ∧
    ContinuousAt (fun r => jnt r i) p ∧ ContinuousAt (fun r => c r i) p ∧
    0 < b p i ∧ 0 < c p i := by
  have hsa (k) : 0 < sa p k := add_pos (pos _) (pos _)
  have hsb (k) : 0 < sb p k := add_pos (pos _) (pos _)
  have hab : 0 < ab p i := add_pos (pos _) (pos _)
  have hs : 0 < ms p i := add_pos (hsa _) (hsa _)
  have ha : 0 < ma p i := add_pos (hsa _) (hsa _)
  have hb : 0 < mb p i := add_pos (hsb _) (hsb _)
  have ca : ContinuousAt (fun r => a r i) p := by
    exact ContinuousAt.div (by unfold sa; fun_prop) (by unfold ms ma sa; fun_prop)
      (mul_pos hs ha).ne'
  have cb : ContinuousAt (fun r => b r i) p := by
    exact ContinuousAt.div (by unfold sb; fun_prop) (by unfold ms mb sa sb; fun_prop)
      (mul_pos hs hb).ne'
  have cj : ContinuousAt (fun r => jnt r i) p := by
    exact ContinuousAt.div (continuous_apply i).continuousAt (by unfold ms ab sa; fun_prop)
      (mul_pos hs hab).ne'
  have pj : 0 < jnt p i := div_pos (pos _) (mul_pos hs hab)
  have pb : 0 < b p i := div_pos (hsb _) (mul_pos hs hb)
  have pa : 0 < a p i := div_pos (hsa _) (mul_pos hs ha)
  exact ⟨ca,cb,cj,(ca.mul cb).div cj pj.ne',pb,div_pos (mul_pos pa pb) pj⟩

lemma stable {f : Table → ℝ} (z : Bool) (hf : ContinuousAt f p) (hn : f p ≠ 1) :
    ∀ᶠ r in 𝓝 p, selected z (f r) ↔ selected z (f p) := by
  rcases lt_or_gt_of_ne hn with h|h
  · filter_upwards [hf.eventually_lt continuousAt_const h] with r hr
    cases z <;> simp [selected,hr,h,h.not_gt,hr.not_gt]
  · filter_upwards [continuousAt_const.eventually_lt hf h] with r hr
    cases z <;> simp [selected,hr,h,h.not_gt,hr.not_gt]

lemma gate (i : Cell) (f : Table → ℝ) (u : Table → Prop) [∀ r, Decidable (u r)]
    (hf : ContinuousAt f p) (hn : 0 < f p) (hu : ∀ᶠ r in 𝓝 p, u r ↔ u p) :
    ContinuousAt (fun r : Table => if u r then r i * log (f r) else 0) p := by
  by_cases h : u p
  · apply ((continuous_apply i).continuousAt.mul (hf.log hn.ne')).congr
    filter_upwards [hu] with r hr
    exact (if_pos (hr.mpr h)).symm
  · apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [hu] with r hr
    exact (if_neg (mt hr.mp h)).symm

lemma cont_alone (z : Bool) : ContinuousAt (alone z) p := by
  apply tendsto_finsetSum
  intro i _
  obtain ⟨_,cb,_,_,pb,_⟩ := regular i
  exact gate i (fun r => b r i) (fun r => selected z (b r i)) cb pb
    (stable z cb (strictTests i).2.1)

lemma cont_common (z : Bool) : ContinuousAt (common z) p := by
  apply tendsto_finsetSum
  intro i _
  obtain ⟨ca,cb,cj,cc,_,pc⟩ := regular i
  obtain ⟨ha,hb,hj,hc⟩ := strictTests i
  refine gate i (fun r => c r i) (fun r => selected z (a r i) ∧ selected z (b r i) ∧
    selected z (jnt r i) ∧ selected z (c r i)) cc pc ?_
  filter_upwards [stable z ca ha,stable z cb hb,stable z cj hj,stable z cc hc]
    with r h1 h2 h3 h4
  exact and_congr h1 (and_congr h2 (and_congr h3 h4))

lemma near : p ∈ interior {r | Violates r} := by
  apply mem_interior_iff_mem_nhds.mpr
  have hp : ∀ᶠ r in 𝓝 p, ∀ i, 0 < r i := by
    apply eventually_all.mpr
    intro i
    exact continuousAt_const.eventually_lt (continuous_apply i).continuousAt (pos i)
  refine hp.and ?_
  exact ((cont_alone true).eventually_lt (cont_common true) positive).and
    ((cont_alone false).neg.eventually_lt (cont_common false).neg negative)

lemma closed_all {X ι : Type} [TopologicalSpace X] (P : X → ι → Prop)
    (h : ∀ i, IsClosed {x | P x i}) : IsClosed {x | ∀ i, P x i} := by
  rw [ofPred_forall]
  exact isClosed_iInter h

lemma compact_laws : IsCompact {q | Law q} := by
  apply (isCompact_Icc (a := (0 : Table)) (b := 1)).of_isClosed_subset
  · exact (closed_all (fun q : Table => fun i => 0 ≤ q i)
      (fun i => isClosed_le continuous_const (continuous_apply i))).inter
      (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const)
  · intro q h
    refine ⟨h.1,fun i => ?_⟩
    change q i ≤ 1
    rw [← h.2]
    exact Finset.single_le_sum (f := q) (fun j _ => h.1 j) (Finset.mem_univ i)

lemma closed_same : IsClosed {x : Table × Table | Same x.2 x.1} := by
  unfold Same
  apply IsClosed.inter
  · apply closed_all
    intro i
    unfold sa
    exact isClosed_eq (by fun_prop) (by fun_prop)
  apply IsClosed.inter
  · apply closed_all
    intro i
    unfold sb
    exact isClosed_eq (by fun_prop) (by fun_prop)
  apply closed_all
  intro i
  unfold ab
  exact isClosed_eq (by fun_prop) (by fun_prop)

lemma cont_entropy : Continuous entropy :=
  continuous_finsetSum _ (fun i _ => (Real.continuous_mul_log.comp (continuous_apply i)).neg)

def MaxFit (q r : Table) := Law r ∧ Same r q ∧
    ∀ t, Law t → Same t q → entropy t ≤ entropy r

lemma exists_max (q : Table) (h : Law q) : ∃ r, MaxFit q r := by
  have hK : IsCompact ({r | Law r} ∩ {r | Same r q}) :=
    compact_laws.inter_right (closed_same.preimage
      (show Continuous (fun r : Table => (q,r)) by fun_prop))
  obtain ⟨r,⟨hr,hs⟩,hm⟩ := hK.exists_isMaxOn
    ⟨q,h,fun _ => rfl, fun _ => rfl,fun _ => rfl⟩ cont_entropy.continuousOn
  exact ⟨r,hr,hs,fun t ht hst => hm (show t ∈ _ from ⟨ht,hst⟩)⟩

def bad : Set (Table × Table) :=
  ({q | Law q} ×ˢ {q | Law q}) ∩ ({x | Same x.2 x.1} ∩
    ({x | entropy x.1 ≤ entropy x.2} ∩ {x | x.2 ∉ interior {r | Violates r}}))

lemma closed_bad : IsClosed (Prod.fst '' bad) := by
  have hk : IsCompact bad :=
    (compact_laws.prod compact_laws).inter_right
      (closed_same.inter ((isClosed_le (cont_entropy.comp continuous_fst)
        (cont_entropy.comp continuous_snd)).inter
        (isOpen_interior.isClosed_compl.preimage continuous_snd)))
  exact (hk.image continuous_fst).isClosed

theorem open_failure :
    ∀ᶠ q in 𝓝 p, Law q → (∃ r, MaxFit q r) ∧ ∀ r, MaxFit q r → Violates r := by
  have hn : p ∉ Prod.fst '' bad := by
    rintro ⟨⟨q,r⟩,⟨⟨_,hr⟩,hs,hEntropy,hb⟩,e⟩
    change q = p at e
    subst q
    have eq : r = p := by
      by_contra ne
      exact (fit.2.2 r hr hs ne).not_ge hEntropy
    exact hb (show r ∈ interior {r | Violates r} from eq.symm ▸ near)
  filter_upwards [closed_bad.isOpen_compl.mem_nhds hn] with q h
  intro hq
  refine ⟨exists_max q hq, ?_⟩
  intro r hr
  apply interior_subset (s := {r | Violates r})
  by_contra hh
  exact h ⟨(q,r),⟨⟨hq,hr.1⟩,hr.2.1,hr.2.2 q hq
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,hh⟩,rfl⟩

#print axioms open_failure
end
end Signed
