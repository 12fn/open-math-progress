import ClearHigh
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

def ActiveAt (m t p : ℕ) : Prop :=
  p.Prime ∧ ∃ i ≥ 2, p ∣ a i ∧ (t:ℝ)*lg p ≤ m*lg (a (i+1))

open scoped Classical in
noncomputable def onActive (m t p : ℕ) := if ActiveAt m t p then p else 0

def Scattered (m t : ℕ) : Prop := ∃ K, FewPerSquare (onActive m t) K

lemma ActiveAt.limited (h : ActiveAt m t p) (hr : Regime l B)
    (hb : B ≤ p) : t ≤ l*m := by
  obtain ⟨hp,i,hi,hd,hh⟩ := h
  have hy := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  have hv := lg_le (by omega : 0 < a (i+1))
    ((hr.2.2.1 _ hb).2 i hi p hp hd le_rfl)
  rw [lg_pow] at hv
  have hl : (t:ℝ) ≤ l*m := le_of_mul_le_mul_right (by
    linarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) m)]) (lg_pos hp.one_lt)
  exact_mod_cast hl

lemma over_scattered (hr : Regime l B) (hh : l*m < t) : Scattered m t := by
  classical
  refine ⟨0,B,fun X hx S hS => ?_⟩
  have h : S = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hgt := (hS p hp).1
    unfold onActive at hgt
    split at hgt
    · exact hh.not_ge (ActiveAt.limited ‹_› hr (hx.trans hgt.le))
    omega
  simp [h]

lemma not_scattered (h : ¬Scattered m t) (K D : ℕ) :
    ∃ X ≥ D, ∃ P : Finset ℕ, K < P.card ∧ ∀ p ∈ P, X < p ∧ p ≤ X^2 ∧ ActiveAt m t p := by
  classical
  unfold Scattered FewPerSquare at h
  push Not at h
  obtain ⟨X,hX,P,hP,hc⟩ := h K D
  refine ⟨X,hX,P,hc,fun p hp => ?_⟩
  obtain ⟨hl,hu⟩ := hP p hp
  unfold onActive at hl hu
  split at hl
  · rename_i ha
    rw [if_pos ha] at hu
    exact ⟨hl,hu,ha⟩
  omega

lemma Scattered.range (h : Scattered m t) (e : ℕ) :
    ∃ K D, ∀ X ≥ D, ∀ S : Finset ℕ, (∀ s ∈ S,
      X ≤ s ∧ s ≤ X^e ∧ ActiveAt m t s) → S.card ≤ K := by
  classical
  obtain ⟨C,hc⟩ := h
  obtain ⟨D,hd⟩ := hc.iterate
  refine ⟨C*e+1,max D 1,fun X hx S hS => ?_⟩
  have hle : (S.erase X).card ≤ C*e := by
    apply hd X (by omega) e
    intro s hs
    obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hs
    obtain ⟨hlo,hhi,ha⟩ := hS _ hs
    rw [onActive,if_pos ha]
    exact ⟨by omega,hhi.trans (Nat.pow_le_pow_right (by omega) (Nat.lt_two_pow_self).le)⟩
  have hh := Finset.card_le_card (show S ⊆ insert X (S.erase X) by
    intro s hs; by_cases h : s = X <;> simp [h,hs])
  have ht := Finset.card_insert_le X (S.erase X)
  omega


lemma Scattered.window (h : Scattered m t) (d e : ℕ) :
    ∃ K D, ∀ A ≥ D, ∀ S : Finset ℕ, (∀ s ∈ S,
      A < s^d ∧ s ≤ A^e ∧ ActiveAt m t s) → S.card ≤ K := by
  obtain ⟨K,D,hh⟩ := h.range (d*e)
  refine ⟨K,D^d,fun A ha S hs => ?_⟩
  rcases S.eq_empty_or_nonempty with he|hne
  · simp [he]
  let X := S.min' hne
  have hx := (hs X (S.min'_mem hne)).1
  have hd : D ≤ X := le_of_not_gt fun hg => hx.not_ge ((Nat.pow_le_pow_left hg.le _).trans ha)
  apply hh X hd
  intro s h
  obtain ⟨_,hu,hact⟩ := hs _ h
  exact ⟨S.min'_le _ h,hu.trans ((Nat.pow_le_pow_left hx.le _).trans_eq (pow_mul _ _ _).symm),hact⟩

lemma scattered_low (hl : 2 ≤ l) (hm : l ≤ m) (h : Scattered m (2*m-1)) :
    ∃ K D, LowActivity l m K D := by
  obtain ⟨K,D,hs⟩ := h.window (2*l) 2
  refine ⟨K,D,fun A ha => hs A ha _ (fun s h => ?_)⟩
  obtain ⟨⟨hp,i,hi,hd,hy⟩,hlo,hhi⟩ := mem_nearPool.mp h
  refine ⟨hlo,hhi,hp,i,hi,hd,?_⟩
  rw [Nat.cast_sub (by omega : 1 ≤ 2*m),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  exact hy

lemma maximal_activity (hr : Regime l B) (hm : l ≤ m)
    (h : ¬Scattered m (2*m-1)) :
    ∃ t, 2*m ≤ t+1 ∧ t ≤ l*m ∧ ¬Scattered m t ∧ Scattered m (t+1) := by
  let S := {t : ℕ | ¬Scattered m t}
  have hb : BddAbove S :=
    ⟨l*m,fun _ ht => le_of_not_gt (fun hh => ht (over_scattered hr hh))⟩
  have hs : sSup S ∈ S := Nat.sSup_mem (show S.Nonempty from ⟨_,h⟩) hb
  have ht := le_csSup hb (show 2*m-1 ∈ S from h)
  refine ⟨sSup S,by omega,le_of_not_gt (fun h => hs (over_scattered hr h)),hs,?_⟩
  by_contra hno
  exact Nat.not_succ_le_self _ (le_csSup hb (show sSup S+1 ∈ S from hno))

#print axioms maximal_activity
