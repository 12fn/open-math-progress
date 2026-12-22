import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Set
namespace Wedge

def fiber (f : ℝ → ℝ) (L a b : ℝ) := {x | x ∈ Ioc a b ∧ f x = L}

lemma piece {f : ℝ → ℝ} {a b : ℝ} (L : ℝ) (ab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hm : StrictAntiOn f (Icc a b)) :
    (fiber f L a b).Finite ∧
    (fiber f L a b).ncard = if f b ≤ L ∧ L < f a then 1 else 0 := by
  split
  · rename_i h
    obtain ⟨x,hx,hL⟩ := intermediate_value_Icc' ab hc (show L ∈ Icc _ _ from ⟨h.1,h.2.le⟩)
    have hx' : a < x := hx.1.lt_of_ne (by intro eq; rw [eq] at h; exact h.2.ne hL.symm)
    have : fiber f L a b = {x} := by
      ext y
      exact ⟨fun hy => hm.injOn ⟨hy.1.1.le,hy.1.2⟩ hx (hy.2.trans hL.symm),
        fun (hy : y = x) => hy.symm ▸ (show x ∈ fiber f L a b from ⟨⟨hx',hx.2⟩,hL⟩)⟩
    rw [this]
    exact ⟨finite_singleton _, ncard_singleton _⟩
  · rename_i h
    have : fiber f L a b = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      have hy' : y ∈ Icc a b := ⟨hy.1.1.le,hy.1.2⟩
      apply h
      rw [← hy.2]
      exact ⟨hm.antitoneOn hy' (right_mem_Icc.mpr ab) hy.1.2,
        hm (left_mem_Icc.mpr ab) hy' hy.1.1⟩
    simp [this]

lemma join {f : ℝ → ℝ} {L a b c : ℝ} (ab : a ≤ b) (bc : b ≤ c)
    (h : (fiber f L a b).Finite) (h' : (fiber f L b c).Finite) :
    (fiber f L a c).Finite ∧
    (fiber f L a c).ncard = (fiber f L a b).ncard + (fiber f L b c).ncard := by
  have hu : fiber f L a c = fiber f L a b ∪ fiber f L b c := by
    ext x
    simp only [fiber,mem_ofPred_eq,mem_Ioc,mem_union]
    constructor
    · rintro ⟨⟨ax,xc⟩,ex⟩
      rcases le_or_gt x b with xb|xb
      · exact Or.inl ⟨⟨ax,xb⟩,ex⟩
      · exact Or.inr ⟨⟨xb,xc⟩,ex⟩
    · rintro (⟨⟨ax,xb⟩,ex⟩|⟨⟨bx,xc⟩,ex⟩)
      · exact ⟨⟨ax,xb.trans bc⟩,ex⟩
      · exact ⟨⟨ab.trans_lt bx,xc⟩,ex⟩
  rw [hu]
  exact ⟨h.union h',ncard_union_eq (disjoint_left.mpr fun _ u v => v.1.1.not_ge u.1.2) h h'⟩

noncomputable def test (l u L : ℝ) : ℕ :=
  if l < L ∧ L < u then 3 else if L = l ∨ L = u then 2 else 1

lemma count {f : ℝ → ℝ} {L a b c d : ℝ} (ab : a < b) (bc : b < c) (cd : c < d)
    (ha : L < f a) (hd : f d < L) (hc : ContinuousOn f (Icc a d))
    (h₁ : StrictAntiOn f (Icc a b)) (h₂ : StrictMonoOn f (Icc b c))
    (h₃ : StrictAntiOn f (Icc c d)) :
    f b < f c ∧ (fiber f L a d).ncard = test (f b) (f c) L := by
  have H := h₂ (left_mem_Icc.mpr bc.le) (right_mem_Icc.mpr bc.le) bc
  refine ⟨H,?_⟩
  have p := piece L ab.le (hc.mono (Icc_subset_Icc le_rfl (bc.trans cd).le)) h₁
  have q := piece (-L) bc.le (hc.mono (Icc_subset_Icc ab.le cd.le)).neg h₂.neg
  have eq : fiber (-f) (-L) b c = fiber f L b c := by ext; simp [fiber]
  rw [eq] at q
  have r := piece L cd.le (hc.mono (Icc_subset_Icc (ab.trans bc).le le_rfl)) h₃
  have j := join ab.le bc.le p.1 q.1
  rw [(join (ab.trans bc).le cd.le j.1 r.1).2,j.2,p.2,q.2,r.2]
  simp only [Pi.neg_apply,neg_le_neg_iff,neg_lt_neg_iff,test,ha,hd.le,and_true,true_and]
  split_ifs <;> first | rfl | (exfalso; grind)

end Wedge
