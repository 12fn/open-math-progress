import RunGate
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}

structure PlainRun (l m i : ℕ)  : Prop extends RunRise l i where
  enter : a (backIndex i+1) = priorPrime i * joint i
  leave : a (i+1) = joint i * joint (i+1)
  closeLeft : joint i ^m ≤ priorPrime i ^(m+1)
  closeRight : joint (i+1)^m ≤ joint i^(m+1)

lemma plain_of_low (hr : Regime l B) (hm : 4*l ≤ m) (h : RunRise l i)
    (hb : B^l < joint i) (hy : ¬TallChange m i) (hx : ¬TallChange m (backIndex i)) :
    PlainRun l m i := by
  obtain ⟨hq,_,hne,hlt⟩ := back_pair h.index h.late
  have hj := (back_range h.index h.late).2.2 _ (Nat.lt_succ_self _) hlt
  have hn : joint (backIndex i) ≠ joint (backIndex i+1) := by rw [hj]; exact hne
  have hle : a (backIndex i+1)^m ≤ priorPrime i^(2*m+1) :=
    le_of_not_gt (fun ht => hx ⟨hn,ht⟩)
  obtain ⟨he,hrm,_⟩ := rise_low_exit hr hm h hb hy
  have ha := rise_low_entry hr hm h hb hy hx
  exact ⟨h,ha,he,run_cofactor hq.2.1 ha hle,hrm⟩

lemma PlainRun.ordered (h : PlainRun l m i) (h' : PlainRun l m j)
    (hij : i < j) (he : joint i = joint j) :
    joint (i+1) ≤ priorPrime j := by
  have hbj := back_separates h'.index h'.late hij h.up.ne
  obtain ⟨_,hp,_,_⟩ := back_pair h'.index h'.late
  have hs := joint_spec h.index
  have hle := later_ge h.index (Nat.succ_le_succ hbj) hs.2.1 hs.2.2.1
    (show joint i ∣ a (backIndex j+1) by rw [he]; exact hp.2.2.1)
  rw [h.leave,h'.enter,← he,mul_comm (priorPrime j)] at hle
  exact Nat.le_of_mul_le_mul_left hle hs.2.1.pos

lemma plain_sum (S : Finset ℕ) (hp : p.Prime) (hr : p ≤ r)
    (h : ∀ i ∈ S, PlainRun l m i ∧ joint i = p ∧ joint (i+1) ≤ r) :
    ∑ i ∈ S, rise l i ≤ height r - height p := by
  classical
  induction S using Finset.strongInductionOn generalizing r with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h0|hne
    · rw [h0,Finset.sum_empty]
      exact sub_nonneg.mpr (height_mono hp.one_lt hr)
    let j := S.max' hne
    have hj : j ∈ S := S.max'_mem _
    obtain ⟨hj',he,hle⟩ := h j hj
    have hsum := ih (S.erase j) (Finset.erase_ssubset hj)
      (le_max_left p (priorPrime j)) (by
        intro i hi
        obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hi
        have hij := lt_of_le_of_ne (show i ≤ j from S.le_max' i hm) hne
        obtain ⟨hi',he',_⟩ := h i hm
        exact ⟨hi',he',le_max_of_le_right (hi'.ordered hj' hij (he'.trans he.symm))⟩)
    rw [← Finset.sum_erase_add _ _ hj,hj'.amount,he]
    have := height_mono (joint_spec (Nat.le_succ_of_le hj'.index)).2.1.one_lt hle
    linarith


def PartnerTest (e m p q r : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ r.Prime ∧ q ≠ p ∧ p < r ∧ q < r ∧
    (p*q-32).Prime ∧ (p*r-32).Prime ∧
    p^m ≤ q^(m+1) ∧ r^m ≤ p^(m+1) ∧ (dirty e p (p*r)).card = 0

def PartnerBound (e m : ℕ) (C : ℝ) : Prop :=
  ∀ (P : Finset ℕ) (Q R : ℕ → ℕ), (∀ p ∈ P, PartnerTest e m p (Q p) (R p)) →
    ∑ p ∈ P, (height (R p) - height p) ≤ C

lemma PlainRun.test (h : PlainRun l m i)
    (hd : (dirty e (joint i) (a (i+1))).card = 0) :
    PartnerTest e m (joint i) (priorPrime i) (joint (i+1)) := by
  obtain ⟨hq,hp,hne,_⟩ := back_pair h.index h.late
  have hs := joint_spec (Nat.le_succ_of_le h.index)
  refine ⟨hp.2.1,hq.2.1,hs.2.1,hne,h.up,h.top,?_,?_,h.closeLeft,h.closeRight,?_⟩
  · rw [mul_comm,← h.enter]
    exact sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos _))
  · rw [← h.leave]
    exact sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos _))
  rwa [← h.leave]

lemma PlainRun.neighbor_cap (hl : 2 ≤ l) (h : PlainRun l m i) :
    height (joint (i+1)) - height (joint i) ≤ Real.log l := by
  have hs := joint_spec h.index
  have hs' := joint_spec (show 2 ≤ i+1 from Nat.le_succ_of_le h.index)
  have hx := (a_odd_and_ge_35 hs'.1).2
  have hle := height_mono hs'.2.1.one_lt
    ((Nat.le_of_dvd (by omega : 0 < a (i+1)) hs'.2.2.1).trans h.upper)
  rw [height_power hs.2.1.one_lt (by omega)] at hle
  linarith

def ToHigh (m i : ℕ) : Prop :=
  2 ≤ i ∧ TallChange m i

def hotSet (m p Y : ℕ) : Finset ℕ :=
  (Finset.range (Y+1)).filter (fun y => p ∣ y ∧ (y-32).Prime ∧ p^(2*m+1) < y^m)

lemma ToHigh.member (h : ToHigh m i) (hle : a (i+1) ≤ Y) :
    a (i+1) ∈ hotSet m (joint i) Y :=
  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),(joint_spec h.1).2.2.2,
    sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos _)),h.2.2⟩

