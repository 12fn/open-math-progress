import PowerPatterns
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

def LastShared (H : ℝ) (i : ℕ) : Prop :=
  2 ≤ i ∧ lg (joint i) ≤ H ∧ ∀ j > i, H < lg (joint j)

lemma last_shared (hnp : ¬Perm) (h : lg (joint 2) ≤ H) :
    ∃ i, LastShared H i := by
  let S := {i : ℕ | 2 ≤ i ∧ lg (joint i) ≤ H}
  obtain ⟨N,hN,ht⟩ := tail hnp ⌊Real.exp H⌋₊
  have hb : BddAbove S := by
    refine ⟨N,fun i hi => le_of_not_gt fun hgt => ?_⟩
    obtain ⟨hi,hl⟩ := hi
    have hj := joint_spec hi
    have hm := (ht i hgt.le).trans_le (Nat.minFac_le_of_dvd hj.2.1.two_le hj.2.2.1)
    apply hm.not_ge
    apply Nat.le_floor
    have he := Real.exp_le_exp.mpr hl
    unfold lg at he
    rwa [Real.exp_log (by exact_mod_cast hj.2.1.pos)] at he
  have hi : sSup S ∈ S := Nat.sSup_mem (show S.Nonempty from ⟨2,le_rfl,h⟩) hb
  exact ⟨_,hi.1,hi.2,fun j hj => lt_of_not_ge fun hle =>
    hj.not_ge (le_csSup hb (show j ∈ S from ⟨hi.1.trans hj.le,hle⟩))⟩

lemma LastShared.high (h : LastShared H i) (hh : lg (X^l) ≤ H) (j : ℕ) (hj : i < j) :
    X^l < a j := by
  have hi := h.1
  have hp := joint_spec (by omega : 2 ≤ j)
  have ha := (a_odd_and_ge_35 hp.1).2
  exact (lt_of_lg hp.2.1.pos (hh.trans_lt (h.2.2 j hj))).trans_le
    (Nat.le_of_dvd (by omega) hp.2.2.1)

lemma LastShared.rough (h : LastShared H i) (hr : Regime l B)
    (hx : B ≤ X) (hh : lg (X^l) ≤ H) (hj : i ≤ j) (hp : p.Prime) (hd : p ∣ a j) :
    X < p := by
  apply lt_of_not_ge
  exact fun he => (h.high hh (j+1) (by omega)).not_ge
    ((hr.2.2.1 X hx).2 j (h.1.trans hj) p hp hd he)

lemma LastShared.final (h : LastShared H i) : Final (joint i) i := by
  refine ⟨joint_spec h.1,fun j hj => le_of_not_gt fun hgt => ?_⟩
  have hle : joint j ≤ joint i := Nat.minFac_le_of_dvd hj.2.1.two_le
    (Nat.dvd_gcd hj.2.2.1 hj.2.2.2)
  exact (h.2.2 j hgt).not_ge ((lg_le (joint_spec hj.1).2.1.pos hle).trans h.2.1)

#print axioms last_shared
#print axioms LastShared.final

lemma LastShared.bounds (h : LastShared H i) (hr : Regime l B)
    (hx : B ≤ X) (hh : lg (X^l) ≤ H) (hu : H ≤ 4*lg (X^l)) :
    a (i+1) ≤ (joint i)^l ∧ a (i+1+1) ≤ (joint i)^l ∧ (joint i)^l ≤ X^(4*l^2) := by
  have hp := joint_spec h.1
  have hx' := h.rough hr hx hh le_rfl hp.2.1 hp.2.2.1
  have hc := (hr.2.2.1 (joint i) (hx.trans hx'.le)).2
  refine ⟨hc i hp.1 _ hp.2.1 hp.2.2.1 le_rfl,
    hc _ (Nat.le_succ_of_le hp.1) _ hp.2.1 hp.2.2.2 le_rfl,?_⟩
  have hb := hr.2.1
  apply le_of_lg (pow_pos (by omega) _)
  rw [lg_pow,lg_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  rw [lg_pow] at hu
  linarith [mul_le_mul_of_nonneg_left (h.2.1.trans hu) (Nat.cast_nonneg (α := ℝ) l)]

lemma LastShared.locate (h : LastShared H i) (hr : Regime l B)
    (hx : B ≤ X) (hh : lg (X^l) ≤ H) (hu : H ≤ 4*lg (X^l)) :
    i+1 ∈ termSet (4*l^2) X := by
  have hl := hr.1
  have hb := h.bounds hr hx hh hu
  exact mem_termSet.mpr ⟨(Nat.le_self_pow (by omega : l ≠ 0) X).trans_lt
    (h.high hh _ (Nat.lt_succ_self _)),hb.1.trans hb.2.2⟩

lemma separate_joints (ha : 1 < A) (hn : 9*(K+1) ≤ n) (hij : i < j) (hj : j ≤ K)
    (hi : LastShared (probe A n i) u) (hj' : LastShared (probe A n j) u)
    (hc : n*lg (joint (u+1)) ≤ (n+1:ℝ)*lg (joint u)) : False := by
  have hlt : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
  obtain ⟨_,hu,he⟩ := probe_bounds ha hn (hij.le.trans hj)
  have he' := (probe_bounds ha hn hj).2.2
  have hl := lg_pos ha
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  linarith [mul_le_mul_of_nonneg_right hlt hl.le,
    mul_le_mul_of_nonneg_left hi.2.1 hn'.le,hi.2.1,
    mul_lt_mul_of_pos_left (hj'.2.2 (u+1) (by omega)) hn']

noncomputable def jointDepth (l X : ℕ) := 9*((termSet (4*l^2) X).card+1)

lemma joint_rise (hnp : ¬Perm) (hr : Regime l B)
    (hx : B ≤ X) (hs : joint 2 ≤ X) :
    ∃ H, lg (X^l) ≤ H ∧ H ≤ 4*lg (X^l) ∧ ∃ i, LastShared H i ∧
      (jointDepth l X+1:ℝ)*lg (joint i) < jointDepth l X*lg (joint (i+1)) := by
  classical
  let K := (termSet (4*l^2) X).card
  let n := jointDepth l X
  have hl := hr.1
  have hb := hr.2.1
  have hle := Nat.le_self_pow (by omega : l ≠ 0) X
  have ha : 1 < X^l := by omega
  have hn : 9*(K+1) ≤ n := le_rfl
  have hbase := lg_le (joint_spec (by decide : 2 ≤ 2)).2.1.pos (hs.trans hle)
  have hbds := fun j (hj : j ≤ K) => probe_bounds ha hn hj
  have hex (j : ℕ) (hj : j ≤ K) := last_shared hnp (hbase.trans (hbds j hj).1)
  choose! f hf using hex
  by_contra! hno
  have hc (j : ℕ) (hj : j ≤ K) := hno _ (hbds j hj).1 (hbds j hj).2.1 _ (hf j hj)
  have hinj : Set.InjOn (fun j => f j+1) ↑(Finset.range (K+1)) := by
    intro i hi j hj he
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have he' : f i = f j := Nat.succ.inj he
    rcases lt_trichotomy i j with h|h|h
    · exact (separate_joints ha hn h hj' (hf i hi') (by rw [he']; exact hf j hj') (hc i hi')).elim
    · exact h
    exact (separate_joints ha hn h hi' (hf j hj') (by rw [← he']; exact hf i hi') (hc j hj')).elim
  have hle' : (Finset.range (K+1)).card ≤ K := by
    apply Finset.card_le_card_of_injOn _ _ hinj
    intro j hj
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact (hf j hj').locate hr hx (hbds j hj').1 (hbds j hj').2.1
  rw [Finset.card_range] at hle'
  omega

#print axioms joint_rise
