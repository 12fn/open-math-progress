import LastWalk
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

def ChainAt (l b k m X : ℕ) : Prop :=
  ∃ p r Y Z, Y ≤ X^(4*l^2) ∧ JointPair l b k X p r Y Z ∧ RoughWalk l b k X m p r

def LocalWalks (l : ℕ) : Prop :=
  ∀ k ≥ 1, ∀ m : ℕ, ∃ U ≥ 1, ∀ b : ℕ, ∃ T, ∀ X ≥ T,
    ChainAt l b k m X ∨
      ∃ A ≥ 1, X ≤ A^U ∧ A ≤ X^U ∧ A ≤ (desertCount l A)^U

lemma joint_local (hr : Regime l B) : LocalFew l (jointDepth l) :=
  (LocalFew.const l 9).mul ((local_terms hr (4*l^2)).add (LocalFew.const l 1))

lemma chain_at (hnp : ¬Perm) (hr : Regime l B)
    (hx : B ≤ X) (hj : joint 2 ≤ X) (hs : Sealed b D) (hd : D ≤ X)
    (hn : (jointDepth l X)^k < X) (hc : (termSet (linkWidth l m) X).card^k < X) :
    ChainAt l b k m X := by
  have hl := hr.1
  have hx' := hr.2.1.trans hx
  have hw : 4*l^2 ≤ linkWidth l m :=
    Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  have hsub : termSet (4*l^2) X ⊆ termSet (linkWidth l m) X := by
    intro j hj'
    obtain ⟨h1,h2⟩ := mem_termSet.mp hj'
    exact mem_termSet.mpr ⟨h1,h2.trans (Nat.pow_le_pow_right (by omega) hw)⟩
  obtain ⟨H,hh,hu,i,h,hg⟩ := joint_rise hnp hr hx hj
  have hy := h.bounds hr hx hh hu
  exact ⟨_,_,_,_,hy.1.trans hy.2.2,h.pair hr hx hh hu hg hs hd
    (by unfold jointDepth; omega) hn ((Nat.pow_le_pow_left (Finset.card_le_card hsub) k).trans_lt hc),
    h.rough_walk hnp hr hx hh hu hs hd hc⟩

lemma Regime.local_walks (hr : Regime l B) (hnp : ¬Perm) : LocalWalks l := by
  intro k hk m
  obtain ⟨U,hu,S,hS⟩ := joint_local hr k hk
  obtain ⟨V,hv,R,hR⟩ := local_terms hr (linkWidth l m) k hk
  refine ⟨max U V,by omega,fun b => ?_⟩
  obtain ⟨D,hs⟩ := seal_exists hnp b
  let T := max (max S R) (max (max B D) (joint 2))
  refine ⟨T,fun X hx => ?_⟩
  unfold T at hx
  have hx' : 1 ≤ X := by have := hr.2.1; omega
  by_cases h : FewDesertsNear l (max U V) X
  · exact Or.inl (chain_at hnp hr (by omega) (by omega) hs (by omega)
      (hS X (by omega) (h.shrink hx' hu (by omega))) (hR X (by omega) (h.shrink hx' hv (by omega))))
  unfold FewDesertsNear at h
  push Not at h
  exact Or.inr h

theorem local_walks (hnp : ¬Perm) : ∃ l ≥ 2, LocalWalks l := by
  obtain ⟨l,B,hr⟩ := exists_regime hnp
  exact ⟨l,hr.1,hr.local_walks hnp⟩

#print axioms local_walks
