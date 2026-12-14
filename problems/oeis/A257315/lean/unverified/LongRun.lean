import Advance
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

lemma good_subset (hnp : ¬Perm) (hr : Regime l B) (hx : B ≤ X)
    (hno : ¬ Crowded l X (l^(m+n)) d) (S : Finset ℕ)
    (hS : ∀ i ∈ S, JHigh (X^l) i ∧ joint i ≤ X^(l^m)) (j : ℕ) (hj : j ≤ n) :
    ∃ P ⊆ S, S.card ≤ P.card + j*((d+1)*jCount (X^l)) ∧ ∀ i ∈ P, GoodRun hnp l X j i := by
  classical
  have hl := hr.1
  have hb := hr.2.1.trans hx
  induction j with
  | zero => exact ⟨S,Finset.Subset.refl _,by simp,fun _ _ _ h => by omega⟩
  | succ j ih =>
    obtain ⟨P,hP,ht,hg⟩ := ih (by omega)
    let test (i : ℕ) := JHigh (X^l) (advance hnp j i) ∧ ¬ Hit X (joint (advance hnp j i))
    let T := P.filter fun i => ¬test i
    have hbad : T.card ≤ (d+1)*jCount (X^l) := by
      have hi : ∀ i ∈ T, JChange i :=
        fun _ hi => (hS _ (hP (Finset.mem_filter.mp hi).1)).1.1
      rw [← Finset.card_image_of_injOn (advance_inj hnp j T hi)]
      apply stop_bound hnp hr hx hno
      intro u hu
      obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hiP,hno'⟩ := Finset.mem_filter.mp hi'
      obtain ⟨h1,h2⟩ := hS i (hP hiP)
      exact ⟨h1.1.advance hnp j,(hg i hiP).large h1,(advance_bound hnp hr hx h1.1 h2 j).trans
        (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (by omega))),hno'⟩
    refine ⟨P.filter test,(Finset.filter_subset _ _).trans hP,?_,fun i hi k hk => ?_⟩
    · have he : (P.filter test).card + T.card = P.card :=
        Finset.card_filter_add_card_filter_not (s := P) test
      rw [add_mul,one_mul]
      omega
    obtain ⟨hi,hh⟩ := Finset.mem_filter.mp hi
    rcases (Nat.lt_succ_iff.mp hk).eq_or_lt with h|h
    · subst k; exact hh
    exact hg i hi k h

def runWidth (l n d : ℕ) := l^(n*(d+1)+1+n)

lemma JMinimum.long (h : JMinimum l X) (hnp : ¬Perm) (hr : Regime l B)
    (hx : B ≤ X) (hj : joint 2 ≤ X) (hn : 1 ≤ n) (d : ℕ) :
    Crowded l X (runWidth l n d) d ∨
      ∃ i, joint i < joint (i+1) ∧ joint i ≤ X^(l^(n*(d+1)+1)) ∧ GoodRun hnp l X n i := by
  refine or_iff_not_imp_left.mpr (fun hno => ?_)
  let m := n*(d+1)
  obtain ⟨S,hS,hp⟩ := h.sample hnp hr hx hj m
  obtain ⟨P,hP,hc,hg⟩ := good_subset (m := m+1) (n := n) hnp hr hx hno S
    (fun i hi => ⟨(hp i hi).1,(hp i hi).2.1⟩) n le_rfl
  have hpos : 0 < P.card := by
    rw [mul_add,mul_one] at hS
    rw [← mul_assoc] at hc
    have hm : 0 < m := Nat.mul_pos hn (Nat.succ_pos _)
    change S.card ≤ P.card + m*jCount (X^l) at hc
    omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hpos
  exact ⟨i,(hp _ (hP hi)).2.2,(hp _ (hP hi)).2.1,hg _ hi⟩

#print axioms JMinimum.long
