import Holes
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {w : ℕ} {S T : Finset ℕ}

lemma Marked.grow (h : Marked l m e X U S) (hu : U ≤ V) :
    Marked l m e X V S := by
  refine ⟨?_,h.distinct⟩
  intro i hi
  obtain ⟨h,hj,hju,hp,hpu,hc⟩ := h.data i hi
  exact ⟨h,hj,hju.trans hu,hp,hpu.trans hu,hc⟩

lemma Marked.combine (h : Marked l m e W X S) (h' : Marked l m e X Y T) (hw : W ≤ X)
    (hx : X ≤ Y) : Marked l m e W Y (S ∪ T) ∧ Disjoint S T := by
  have hsep (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ T) :
      joint i < joint j := (h.data i hi).2.2.1.trans_lt (h'.data j hj).2.1
  refine ⟨⟨?_,?_⟩,Finset.disjoint_left.mpr fun i hi hi' => (lt_irrefl _) (hsep i hi i hi')⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with hi|hi
    · exact (h.grow hx).data i hi
    obtain ⟨h,hj,hju,hp,hpu,hc⟩ := h'.data i hi
    exact ⟨h,hw.trans_lt hj,hju,hw.trans_lt hp,hpu,hc⟩
  intro i hi j hj hd hd' he
  rcases Finset.mem_union.mp hi with hi|hi <;> rcases Finset.mem_union.mp hj with hj|hj
  · exact h.distinct i hi j hj hd hd' he
  · exact ((hsep i hi j hj).ne he).elim
  · exact ((hsep j hj i hi).ne he.symm).elim
  exact h'.distinct i hi j hj hd hd' he

def extent (l w n : ℕ) : ℕ := l*(l*l*w)^n

lemma extent_succ (A l w n : ℕ) :
    A^(extent l w (n+1)) = (((A^(extent l w n))^l)^l)^w := by
  unfold extent
  rw [pow_succ (l*l*w)]
  simp only [← pow_mul,mul_assoc]

lemma extent_base (hl : 2 ≤ l) (hw : 1 ≤ w) : l ≤ extent l w n :=
  Nat.le_mul_of_pos_right _ (pow_pos (by positivity) _)

def HolesIn (e m w A d : ℕ) : Prop :=
  ∀ X ≥ A, ∃ U, X ≤ U ∧ U ≤ X^w ∧ 2*(partnerSet e m U).card ≤ d

lemma sample_bands (hn : ¬Perm) (hr : Regime l B) (hm : 4*l ≤ m)
    (hw : 1 ≤ w) (ha : B ≤ A) (ha' : level l 2 ≤ A)
    (hd : ∀ U ≥ A, d ≤ downCount l U) (hh : HolesIn e m w A d) (n : ℕ) :
    ∃ S : Finset ℕ, n*(d+1) ≤ 2*S.card ∧ Marked l m e (A^l) (A^(extent l w n)) S := by
  classical
  induction n with
  | zero => exact ⟨∅,by simp,by constructor <;> simp⟩
  | succ n ih =>
    obtain ⟨S,hs,hS⟩ := ih
    let X := A^(extent l w n)
    have hl := hr.1
    have hA := hr.2.1.trans ha
    have hx : A^l ≤ X := Nat.pow_le_pow_right (by omega) (extent_base hl hw)
    have hax := ((hr.2.2.1 _ ha).1).trans hx
    have hxx := (hr.2.2.1 _ (ha.trans hax)).1
    have hxy := hxx.trans ((hr.2.2.1 _ ((ha.trans hax).trans hxx)).1)
    obtain ⟨U,hu,hu',hp⟩ := hh _ (hax.trans hxy)
    obtain ⟨T,ht,hT⟩ := sample_hole hn hr hm (ha.trans hax) (ha'.trans hax) hu
      (hd U ((hax.trans hxy).trans hu)) hp
    obtain ⟨hfull,hdis⟩ := hS.combine (hT.grow hu') hx ((hxy.trans hu).trans hu')
    rw [extent_succ]
    refine ⟨S ∪ T,?_,hfull⟩
    rw [Finset.card_union_of_disjoint hdis,add_mul,one_mul]
    omega

