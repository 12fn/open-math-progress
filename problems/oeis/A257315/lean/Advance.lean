import JointBudget
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

lemma next_change_ex (hnp : ¬Perm) (i : ℕ) :
    ∃ j > i, joint j ≠ joint (j+1) := by
  by_contra! h
  obtain ⟨N,_,hN⟩ := tail_joint hnp (joint (i+1))
  have he (j : ℕ) (hj : i+1 ≤ j) : joint j = joint (i+1) := by
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih => exact (h j hj).symm.trans ih
  exact (hN (max N (i+1)) (le_max_left _ _)).ne
    (he _ (le_max_right _ _)).symm

open scoped Classical in
noncomputable def following (hnp : ¬Perm) (i : ℕ) := Nat.find (next_change_ex hnp i)

lemma following_spec (hnp : ¬Perm) (i : ℕ) :
    i < following hnp i ∧ joint (following hnp i) ≠ joint (following hnp i+1) :=
  Nat.find_spec (next_change_ex hnp i)

lemma following_min (hnp : ¬Perm) (hij : i < j) (hj : joint j ≠ joint (j+1)) :
    following hnp i ≤ j :=
  Nat.find_min' (next_change_ex hnp i) ⟨hij,hj⟩

lemma following_joint (hnp : ¬Perm) (i : ℕ) : joint (following hnp i) = joint (i+1) := by
  suffices h : ∀ j, i+1 ≤ j → j ≤ following hnp i → joint j = joint (i+1) from
    h _ (following_spec hnp i).1 le_rfl
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ j hj ih =>
    intro hh
    have he : joint j = joint (j+1) := by
      by_contra hne
      exact (Nat.lt_of_succ_le hh).not_ge (following_min hnp hj hne)
    exact he.symm.trans (ih (by omega))

noncomputable def advance (hnp : ¬Perm) (n i : ℕ) := (following hnp)^[n] i

lemma advance_zero (hnp : ¬Perm) (i : ℕ) : advance hnp 0 i = i := rfl

lemma advance_step (hnp : ¬Perm) (n i : ℕ) :
    advance hnp (n+1) i = following hnp (advance hnp n i) := by
  exact Function.iterate_succ_apply' (following hnp) n i

lemma advance_joint (hnp : ¬Perm) (n i : ℕ) :
    joint (advance hnp (n+1) i) = joint (advance hnp n i + 1) := by
  rw [advance_step,following_joint]

lemma advance_strict (hnp : ¬Perm) (i : ℕ) : StrictMono (fun n => advance hnp n i) := by
  apply strictMono_nat_of_lt_succ
  intro n
  change advance hnp n i < advance hnp (n+1) i
  rw [advance_step]
  exact (following_spec _ _).1

lemma JChange.advance (h : JChange i) (hnp : ¬Perm) (n : ℕ) :
    JChange (Shift32.advance hnp n i) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [advance_step]
    have hh := following_spec hnp (Shift32.advance hnp n i)
    exact ⟨ih.1.trans hh.1.le,hh.2⟩

lemma advance_mono (hnp : ¬Perm) (hj : JChange j) (hij : i < j) (n : ℕ) :
    advance hnp n i < advance hnp n j := by
  induction n with
  | zero => exact hij
  | succ n ih =>
    rw [advance_step,advance_step]
    exact (following_min hnp ih (hj.advance hnp n).2).trans_lt (following_spec hnp _).1

lemma advance_inj (hnp : ¬Perm) (n : ℕ) (S : Finset ℕ) (hs : ∀ i ∈ S, JChange i) :
    Set.InjOn (advance hnp n) ↑S := by
  intro i hi j hj he
  rcases lt_trichotomy i j with h|h|h
  · exact ((advance_mono hnp (hs _ hj) h n).ne he).elim
  · exact h
  exact ((advance_mono hnp (hs _ hi) h n).ne he.symm).elim

#print axioms advance_inj

lemma advance_bound (hnp : ¬Perm) (hr : Regime l B) (hx : B ≤ X)
    (hi : JChange i) (hu : joint i ≤ X^(l^m)) (n : ℕ) :
    joint (advance hnp n i) ≤ X^(l^(m+n)) := by
  have hl := hr.1
  induction n with
  | zero => exact hu
  | succ n ih =>
    have hb := hx.trans (Nat.le_self_pow (pow_pos (by omega : 0 < l) (m+n)).ne' X)
    have hp := joint_spec (hi.advance hnp n).1
    have hs := joint_spec (Nat.le_succ_of_le hp.1)
    rw [advance_joint,show m+n.succ = m+n+1 by omega,pow_succ l (m+n),pow_mul]
    exact (Nat.le_of_dvd ((by decide : 0 < 35).trans_le
      (a_odd_and_ge_35 hs.1).2) hs.2.2.1).trans
        ((hr.2.2.1 _ hb).2 _ hp.1 _ hp.2.1 hp.2.2.1 ih)

def GoodRun (hnp : ¬Perm) (l X n i : ℕ) : Prop :=
  ∀ j < n, JHigh (X^l) (advance hnp j i) ∧ ¬ Hit X (joint (advance hnp j i))

lemma GoodRun.large (h : GoodRun hnp l X n i) (hi : JHigh (X^l) i) :
    X^l < joint (advance hnp n i) := by
  cases n with
  | zero => exact hi.2.1
  | succ n =>
    rw [advance_joint]
    exact (h n (Nat.lt_succ_self n)).1.2.2

def Crowded (l X W d : ℕ) : Prop :=
  ∃ p ≤ X^W, Hit X p ∧ ∃ S : Finset ℕ, d*(initialHits p X).card < S.card ∧
    ∀ i ∈ S, JHigh (X^l) i ∧ joint i = p

lemma quiet_bound (hnp : ¬Perm) (hr : Regime l B) (hx : B ≤ X)
    (hno : ¬ Crowded l X W d) (S : Finset ℕ)
    (hS : ∀ i ∈ S, JHigh (X^l) i ∧ joint i ≤ X^W ∧ Hit X (joint i)) :
    S.card ≤ d*jCount (X^l) := by
  apply joint_weighted hnp hr hx S (fun _ h => (hS _ h).1)
  intro p hp
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
  by_contra! h
  exact hno ⟨joint i,(hS _ hi).2.1,(hS _ hi).2.2,_,h,fun j hj =>
    ⟨(hS _ (Finset.mem_filter.mp hj).1).1,(Finset.mem_filter.mp hj).2⟩⟩

lemma stop_bound (hnp : ¬Perm) (hr : Regime l B) (hx : B ≤ X)
    (hno : ¬ Crowded l X W d) (S : Finset ℕ)
    (hS : ∀ i ∈ S, JChange i ∧ X^l < joint i ∧ joint i ≤ X^W ∧
      ¬(JHigh (X^l) i ∧ ¬ Hit X (joint i))) :
    S.card ≤ (d+1)*jCount (X^l) := by
  classical
  have ha := j_down_count hnp (S.filter (JDown (X^l))) (fun _ h => (Finset.mem_filter.mp h).2)
  have hb : (S.filter (fun i => ¬JDown (X^l) i)).card ≤ d*jCount (X^l) := by
    apply quiet_bound hnp hr hx hno
    intro i hi
    obtain ⟨hi,hnd⟩ := Finset.mem_filter.mp hi
    obtain ⟨hc,hlo,hhi,hn⟩ := hS i hi
    have hh : JHigh (X^l) i :=
      ⟨hc,hlo,lt_of_not_ge (fun hle => hnd ⟨hc.1,hlo,hle⟩)⟩
    exact ⟨hh,hhi,Classical.byContradiction fun h => hn ⟨hh,h⟩⟩
  have ht := Finset.card_filter_add_card_filter_not (s := S) (JDown (X^l))
  rw [add_mul,one_mul]
  omega

#print axioms stop_bound
