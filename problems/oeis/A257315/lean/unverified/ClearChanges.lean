import ChargeLinks
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

variable {hnp : ¬Perm}

lemma Ready.bound (h : Ready hnp (X^(l^3)) n i) (hr : Regime l B) (hx : B ≤ X)
    (hi : joint i ≤ X^(l^m)) (hj : j < n) :
    joint (advance hnp j i) ≤ X^(l^(m+n)) ∧
    topPair (advance hnp j i) ≤ X^(l^(m+n)) := by
  have hl := hr.1
  have hb := hr.2.1.trans hx
  have hi' : JChange i := (h 0 (by omega)).1
  have hv := advance_bound hnp hr hx hi' hi j
  have hh := h j hj
  have hx' := (hx.trans (Nat.le_self_pow (by positivity : l^3 ≠ 0) X)).trans hh.2.1.le
  have hu := (pair_upper hr hx' (joint_spec hh.1.1)).trans (Nat.pow_le_pow_left hv l)
  rw [← pow_mul,← pow_succ] at hu
  exact ⟨hv.trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (by omega))),
    hu.trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (by omega)))⟩

def OpenChange (X i : ℕ) : Prop := ClearTo X (joint i) (topPair i)

lemma ready_clean (hnp : ¬Perm) (hr : Regime l B) (hx : B ≤ X)
    (hn : 1 ≤ n) (hno : ¬Overloaded l X (l^(m+n)) d)
    (T : Finset ℕ) (hT : ∀ i ∈ T, joint i ≤ X^(l^m) ∧ Ready hnp (X^(l^3)) n i)
    (ht : n*(d*(l*jCount (X^l))) < T.card) :
    ∃ i ∈ T, ∀ j < n, OpenChange X (advance hnp j i) := by
  classical
  let Bad (j : ℕ) := T.filter fun i => ¬OpenChange X (advance hnp j i)
  have hbad (j : ℕ) (hj : j < n) : (Bad j).card ≤ d*(l*jCount (X^l)) := by
    have hh (i : ℕ) (hi : i ∈ Bad j) : JChange i :=
      ((hT i (Finset.mem_filter.mp hi).1).2 0 hn).1
    rw [← Finset.card_image_of_injOn (advance_inj hnp j _ hh)]
    apply pair_budget hnp hr hx hno
    intro u hu
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hi,hw⟩ := Finset.mem_filter.mp hi
    obtain ⟨hu',hg⟩ := hT i hi
    exact ⟨hg j hj,(hg.bound hr hx hu' hj).1,hw⟩
  by_contra! h
  have hs : T ⊆ (Finset.range n).biUnion Bad := by
    intro i hi
    obtain ⟨j,hj,hn⟩ := h i hi
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hj,Finset.mem_filter.mpr ⟨hi,hn⟩⟩
  apply ht.not_ge
  apply (Finset.card_le_card hs).trans
  apply Finset.card_biUnion_le.trans
  simpa using (Finset.sum_le_sum (s := Finset.range n)
    (fun j hj => hbad j (Finset.mem_range.mp hj)))

def shiftCount (l n d : ℕ) := (n+1)*n*(d*l)
def startLevel (l n d : ℕ) := 3+n+(shiftCount l n d+1)
def stringWidth (l n d : ℕ) := l^(startLevel l n d+n)

lemma JMinimum.clear_or_many (h : JMinimum l X) (hnp : ¬Perm) (hr : Regime l B)
    (hx : B ≤ X) (hj : joint 2 ≤ X) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    Overloaded l X (stringWidth l n d) d ∨
      ∃ i, joint i ≤ X^(l^(startLevel l n d)) ∧ Ready hnp (X^(l^3)) n i ∧ joint i < joint (i+1) ∧
        ∀ j < n, OpenChange X (advance hnp j i) := by
  refine or_iff_not_imp_left.mpr (fun hno => ?_)
  let m := shiftCount l n d
  obtain ⟨T,ht,hT⟩ := h.ready_set hnp hr hx hj m n
  have hl := hr.1
  have hm : 0 < m := by unfold m shiftCount; positivity
  have hb : n*(d*(l*jCount (X^l))) < T.card := by
    apply lt_of_mul_lt_mul_left _ (by omega : 0 ≤ n+1)
    have he : (n+1)*(n*(d*(l*jCount (X^l)))) = m*jCount (X^l) := by unfold m shiftCount; ring
    rw [he]
    exact (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hm).trans_le ht
  obtain ⟨i,hi,hg⟩ := ready_clean (m := startLevel l n d) hnp hr hx hn hno T
    (fun i hi => ⟨(hT i hi).1,(hT i hi).2.1⟩) hb
  exact ⟨i,(hT i hi).1,(hT i hi).2.1,(hT i hi).2.2,hg⟩

#print axioms JMinimum.clear_or_many
