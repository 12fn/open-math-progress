import ExitWindow
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

def JUp (V i : ℕ) : Prop := 2 ≤ i ∧ joint i ≤ V ∧ V < joint (i+1)
def JDown (V i : ℕ) : Prop := 2 ≤ i ∧ V < joint i ∧ joint (i+1) ≤ V

noncomputable def jCount (V : ℕ) := {i | JDown V i}.ncard

lemma j_finite (hnp : ¬Perm) (V : ℕ) : {i | JDown V i}.Finite := by
  obtain ⟨N,_,hN⟩ := tail_joint hnp V
  exact (Set.finite_Iio N).subset fun i hi => lt_of_not_ge fun hle =>
    (hN (i+1) (Nat.le_succ_of_le hle)).not_ge hi.2.2

open scoped Classical in
lemma joint_balance (hv : joint 2 ≤ V) (hn : 2 ≤ N) :
    ((Finset.range N).filter (JUp V)).card =
      ((Finset.range N).filter (JDown V)).card + if V < joint N then 1 else 0 := by
  induction N, hn using Nat.le_induction with
  | base =>
    have hempty (P : ℕ → Prop) (h : ∀ i, P i → 2 ≤ i) :
        (Finset.range 2).filter P = ∅ := by
      ext i
      simp only [Finset.mem_range,Finset.mem_filter,Finset.notMem_empty,iff_false]
      exact fun hi => hi.1.not_ge (h i hi.2)
    rw [hempty _ (fun _ h => h.1),hempty _ (fun _ h => h.1),if_neg hv.not_gt,add_zero]
  | succ n hn ih =>
    rw [Finset.range_add_one,Finset.filter_insert,Finset.filter_insert]
    have h1 : n ∉ (Finset.range n).filter (JUp V) := by simp
    have h2 : n ∉ (Finset.range n).filter (JDown V) := by simp
    split_ifs with a b c <;> try rw [Finset.card_insert_of_notMem h1]
    all_goals
      try rw [Finset.card_insert_of_notMem h2]
      unfold JUp JDown at *
      grind

lemma j_up_set (hnp : ¬Perm) (hv : joint 2 ≤ V) :
    ∃ S : Finset ℕ, S.card = jCount V + 1 ∧ ∀ i ∈ S, JUp V i := by
  classical
  obtain ⟨N,hN,ht⟩ := tail_joint hnp V
  have he : {i | JDown V i} =
      ↑((Finset.range N).filter (JDown V)) := by
    ext i
    simp only [Set.mem_ofPred_eq,Finset.mem_coe,Finset.mem_filter,Finset.mem_range]
    exact ⟨fun h => ⟨lt_of_not_ge fun hle =>
      (ht _ (Nat.le_succ_of_le hle)).not_ge h.2.2,h⟩,And.right⟩
  refine ⟨(Finset.range N).filter (JUp V),?_,fun _ h => (Finset.mem_filter.mp h).2⟩
  rw [joint_balance hv (by omega),if_pos (ht N le_rfl),jCount,he,Set.ncard_coe_finset]

lemma JUp.band (h : JUp (Y^l) i) (hr : Regime l B) (hy : B ≤ Y) :
    Y < joint i ∧ joint i ≤ Y^l := by
  refine ⟨lt_of_not_ge fun hle => ?_,h.2.1⟩
  have hp := joint_spec h.1
  have hs := joint_spec (Nat.le_succ_of_le h.1)
  have ht := (hr.2.2.1 _ hy).2 _ h.1 _ hp.2.1 hp.2.2.1 hle
  exact h.2.2.not_ge ((Nat.le_of_dvd ((by decide : 0 < 35).trans_le
    (a_odd_and_ge_35 hs.1).2) hs.2.2.1).trans ht)

def JMinimum (l X : ℕ) : Prop :=
  ∀ Y ≥ X, jCount (X^l) ≤ jCount (Y^l)

lemma j_minimum (l M : ℕ) : ∃ X ≥ M, JMinimum l X := by
  let S := {k | ∃ X ≥ M, jCount (X^l) = k}
  obtain ⟨X,hx,he⟩ := Nat.sInf_mem (show S.Nonempty from ⟨_,M,le_rfl,rfl⟩)
  exact ⟨X,hx,fun Y hy => he.le.trans
    (Nat.sInf_le (show jCount (Y^l) ∈ S from ⟨Y,hx.trans hy,rfl⟩))⟩

#print axioms j_up_set

def JChange (i : ℕ) : Prop := 2 ≤ i ∧ joint i ≠ joint (i+1)

def JHigh (V i : ℕ) : Prop := JChange i ∧ V < joint i ∧ V < joint (i+1)

lemma JChange.product (h : JChange i) : joint i * joint (i+1) ∣ a (i+1) := by
  have hp := joint_spec h.1
  have hq := joint_spec (Nat.le_succ_of_le h.1)
  exact ((Nat.coprime_primes hp.2.1 hq.2.1).mpr h.2).mul_dvd_of_dvd_of_dvd
    hp.2.2.2 hq.2.2.1

lemma JChange.step (h : JChange i) (hr : Regime l B) (hx : B ≤ joint i) :
    joint (i+1) ≤ a (i+1) ∧ a (i+1) ≤ joint i ^ l := by
  have hp := joint_spec h.1
  have hs := joint_spec (Nat.le_succ_of_le h.1)
  exact ⟨Nat.le_of_dvd ((by decide : 0 < 35).trans_le (a_odd_and_ge_35 hs.1).2) hs.2.2.1,
    (hr.2.2.1 _ hx).2 _ h.1 _ hp.2.1 hp.2.2.1 le_rfl⟩

lemma sample_from (h : ∀ Y ≥ X, K ≤ jCount (Y^l)) (hnp : ¬Perm) (hr : Regime l B)
    (hx : B ≤ X) (hj : joint 2 ≤ X) (m : ℕ) :
    ∃ S : Finset ℕ, m*(K+1) ≤ S.card ∧
      ∀ i ∈ S, JHigh (X^l) i ∧ joint i ≤ X^(l^(m+1)) ∧ joint i < joint (i+1) := by
  have hl := hr.1
  have ha := hr.2.1.trans hx
  induction m with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨S,hs,hp⟩ := ih
    let Y := X^(l^(m+1))
    have he : X^(l^(m+1+1)) = Y^l := by unfold Y; rw [pow_succ l (m+1),pow_mul]
    have hy : X^l ≤ Y := Nat.pow_le_pow_right (by omega) (Nat.le_self_pow (by omega) _)
    have hxy := (Nat.le_self_pow (by omega : l ≠ 0) X).trans hy
    have hyt := Nat.le_self_pow (by omega : l ≠ 0) Y
    obtain ⟨T,ht,hu⟩ := j_up_set hnp (hj.trans (hxy.trans hyt))
    have hdis : Disjoint S T := by
      apply Finset.disjoint_left.mpr
      intro i hi hi'
      exact ((hu i hi').band hr (hx.trans hxy)).1.not_ge (hp i hi).2.1
    refine ⟨S ∪ T,?_,?_⟩
    · rw [Finset.card_union_of_disjoint hdis,add_mul,one_mul,ht]
      exact Nat.add_le_add hs (Nat.add_le_add_right (h _ hxy) 1)
    intro i hi
    rw [he]
    rcases Finset.mem_union.mp hi with hi|hi
    · obtain ⟨h1,h2,h3⟩ := hp i hi
      exact ⟨h1,h2.trans hyt,h3⟩
    have h1 := hu i hi
    have h2 := hy.trans_lt (h1.band hr (hx.trans hxy)).1
    have h3 := h1.2.1.trans_lt h1.2.2
    exact ⟨⟨⟨h1.1,h3.ne⟩,h2,h2.trans h3⟩,h1.2.1,h3⟩

lemma JMinimum.sample (h : JMinimum l X) (hnp : ¬Perm) (hr : Regime l B)
    (hx : B ≤ X) (hj : joint 2 ≤ X) (m : ℕ) :
    ∃ S : Finset ℕ, m*(jCount (X^l)+1) ≤ S.card ∧
      ∀ i ∈ S, JHigh (X^l) i ∧ joint i ≤ X^(l^(m+1)) ∧ joint i < joint (i+1) := by
  exact sample_from h hnp hr hx hj m

#print axioms JMinimum.sample
