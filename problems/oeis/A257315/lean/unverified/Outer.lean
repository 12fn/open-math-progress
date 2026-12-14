import Pristine
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {G H J : ℕ → ℕ} {R b : ℕ}

structure Outer (H J : ℕ → ℕ) (b : ℕ) : Prop where
  mono : Monotone J
  le : ∀ U, U ≤ J U
  upper : ∀ U, J U ^ b ≤ U^(b+1)
  lower : ∀ U, U^(b+1) < (J U + 1)^b
  larger : ∀ U, H U ≤ J U

lemma make_outer (hp : ∀ U : ℕ, H U ^ d ≤ U^(d+1)) (hb : 3 ≤ b) (hbd : b ≤ d) :
    ∃ J, Outer H J b := by
  obtain ⟨J,hJ⟩ := floor_scale hb
  refine ⟨J,?_,fun U => (hJ U).1,fun U => (hJ U).2.1,fun U => (hJ U).2.2,?_⟩
  · intro U V huv
    by_contra! hlt
    exact (hJ V).2.2.not_ge (((Nat.pow_le_pow_left (show J V+1 ≤ J U from hlt) _).trans
      (hJ U).2.1).trans (Nat.pow_le_pow_left huv _))
  intro U
  have ht : H U ^ b ≤ U^(b+1) := by
    by_cases hu : U = 0
    · have h0 := hp U
      rw [hu,zero_pow (by omega : d+1 ≠ 0)] at h0
      have hh : H U = 0 := by
        by_contra hne
        rw [hu] at hne
        exact (pow_pos (Nat.pos_of_ne_zero hne) d).not_ge h0
      rw [hh,zero_pow (by omega : b ≠ 0)]
      omega
    apply (Nat.pow_le_pow_iff_left (by omega : d ≠ 0)).mp
    rw [← pow_mul,Nat.mul_comm b d,pow_mul]
    apply (Nat.pow_le_pow_left (hp U) b).trans
    rw [← pow_mul,← pow_mul]
    apply Nat.pow_le_pow_right (Nat.pos_of_ne_zero hu)
    nlinarith
  by_contra! h
  exact (hJ U).2.2.not_ge ((Nat.pow_le_pow_left (show J U+1 ≤ H U from h) _).trans ht)

lemma Outer.iter (o : Outer H J b) (hn : i ≤ j) : J^[i] A ≤ J^[j] A := by
  induction j,hn using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (o.le _)

lemma Outer.bound (o : Outer H J b) (h : U ≤ J^[n] A) :
    H U ≤ J^[n+1] A := by
  rw [Function.iterate_succ_apply']
  exact (o.larger U).trans (o.mono h)

lemma Outer.band (o : Outer H J b) (_hb : 3 ≤ b)
    (hu : U^b ≤ (J^[n] A)^(b+1)) :
    U ≤ J^[n+1] A := by
  rw [Function.iterate_succ_apply']
  by_contra! h
  exact (o.lower _).not_ge ((Nat.pow_le_pow_left
    (show J (J^[n] A)+1 ≤ U from h) _).trans hu)


lemma Ramp.three_bad (w : Ramp G H C) (o : Outer H J b) (hb : 3 ≤ b)
    (hd : b ≤ d) (hp : ∀ U : ℕ, H U ^ d ≤ U^(d+1)) (ha : C^4 ≤ A)
    (hA : R^4 ≤ A^5) (hr : J^[9] A ≤ R)
    (hmin : ∀ X ≥ A, pairedCount G H A ≤ pairedCount G H X)
    (hh : ∀ X ≥ A, ∃ U ≥ X, U^b ≤ X^(b+1) ∧ ¬BothCuts A R d U)
    (hn : n ≤ 3) :
    ∃ S : Finset ℕ, n * pairedCount G H A ≤ S.card ∧
      ∀ q ∈ S, A < q ∧ q ≤ J^[2*n+2] A ∧ q.Prime ∧ Stained G H A R q := by
  classical
  induction n with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨S,hs,hS⟩ := ih (by omega)
    let k := 2*n+2
    have hk : 2 ≤ k := by unfold k; omega
    have hak : A ≤ J^[k] A := o.iter (show 0 ≤ k by omega)
    obtain ⟨U,hu,hu',hf⟩ := hh _ hak
    have hub := o.band hb hu'
    have hlow : H (H A) ≤ U :=
      (o.bound (o.bound (show A ≤ J^[0] A from le_rfl))).trans
        ((o.iter hk).trans hu)
    have hup := (o.bound (o.bound hub)).trans ((o.iter (by unfold k; omega :
      k+1+1+1 ≤ 9)).trans hr)
    obtain ⟨T,ht,hT⟩ := w.failed_cut (by omega : 1 ≤ d) hp ha hA hlow hup hf
    have hdis : Disjoint S T := by
      apply Finset.disjoint_left.mpr
      intro q hq hq'
      exact (hT q hq').1.not_ge ((hS q hq).2.1.trans hu)
    refine ⟨S ∪ T,?_,?_⟩
    · rw [Finset.card_union_of_disjoint hdis,add_mul,one_mul]
      exact Nat.add_le_add hs ((hmin _ (hak.trans hu)).trans ht)
    intro q hq
    rcases Finset.mem_union.mp hq with h|h
    · obtain ⟨h1,h2,h3⟩ := hS q h
      exact ⟨h1,h2.trans (o.iter (by omega)),h3⟩
    obtain ⟨h1,h2,h3⟩ := hT q h
    exact ⟨(hak.trans hu).trans_lt h1,
      (h2.trans (o.bound hub)).trans (o.iter (by unfold k; omega)),h3⟩


lemma Ramp.good_band (w : Ramp G H C) (o : Outer H J b) (hb : 3 ≤ b)
    (hd : b ≤ d) (hp : ∀ U : ℕ, H U ^ d ≤ U^(d+1)) (ha : C^4 ≤ A)
    (hA : R^4 ≤ A^5) (hr : J^[9] A ≤ R)
    (hmin : ∀ X ≥ A, pairedCount G H A ≤ pairedCount G H X) :
    ∃ X ≥ A, ∀ U ≥ X, U^b ≤ X^(b+1) → BothCuts A R d U := by
  classical
  have hca := (Nat.le_self_pow (by decide : 4 ≠ 0) C).trans ha
  have hh := w.low.trans hca
  have hpow : H A < A^2 := by
    by_contra! hbad
    have hle := (Nat.pow_le_pow_left hbad d).trans (hp A)
    rw [← pow_mul] at hle
    exact (Nat.pow_lt_pow_right (by omega : 1 < A) (by omega : d+1 < 2*d)).not_ge hle
  by_contra! hf
  obtain ⟨S,hs,hS⟩ := w.three_bad o hb hd hp ha hA hr hmin hf (le_refl 3)
  have hpr (q : ℕ) (hq : q ∈ S) := And.intro (hS q hq).1 (hS q hq).2.2.1
  have h1 := w.few_stained hca hA S hpr
  have h2 := w.charge_up hca hpow hA S hpr
  have he := Finset.filter_true_of_mem (s := S) (p := Stained G H A R)
    (fun q hq => (hS q hq).2.2.2)
  rw [he] at h1 h2
  have h3 := w.supply_pos hca
  have h4 := w.up_pos hca hpow
  unfold pairedCount at hs
  omega


def PureBands (k b d : ℕ) : Prop :=
  ∀ D, ∃ A ≥ D, 35 ≤ A ∧ ∃ R, R^k ≤ A^(k+1) ∧
    ∃ X ≥ A, ∀ U ≥ X, U^b ≤ X^(b+1) → BothCuts A R d U

lemma Ramp.pure_bands (w : Ramp G H C)
    (hp : ∀ U : ℕ, H U ^ d ≤ U^(d+1))
    (hb : 4*(2^9-1) ≤ b) (hk : (2^9-1)*k ≤ b) (hd : b ≤ d) : PureBands k b d := by
  classical
  intro D
  have hb' : 3 ≤ b := by omega
  obtain ⟨J,hJ⟩ := make_outer hp hb' hd
  let P (n : ℕ) := ∃ A ≥ max (C^4) D, pairedCount G H A = n
  have hex : ∃ n, P n := ⟨_,_,le_rfl,rfl⟩
  obtain ⟨A,ha,he⟩ := Nat.find_spec hex
  have hc : C^4 ≤ A := by omega
  have h35 := w.low.trans ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans hc)
  have hmin (U : ℕ) (hu : A ≤ U) : pairedCount G H A ≤ pairedCount G H U :=
    he.le.trans (Nat.find_min' hex ⟨U,ha.trans hu,rfl⟩)
  have hA := narrow_iter hJ.upper (by omega : 1 ≤ A) (by omega)
    (show (2^9-1)*4 ≤ b by omega)
  exact ⟨A,by omega,h35,J^[9] A,
    narrow_iter hJ.upper (by omega) (by omega) hk,
    w.good_band hJ hb' hd hp hc hA le_rfl hmin⟩

theorem pure_band_alternative (hn : ¬Perm)
    (hb : 4*(2^9-1) ≤ b) (hk : (2^9-1)*k ≤ b) (hd : b ≤ d) :
    (∀ t ≥ 3, LargeGaps t d) ∨ PureBands k b d := by
  by_cases h : ∀ t ≥ 3, LargeGaps t d
  · exact Or.inl h
  push Not at h
  obtain ⟨t,ht,hg⟩ := h
  obtain ⟨T,hT⟩ := limit_of_no_gaps ht hg
  obtain ⟨G,H,C,w,hp⟩ := make_ramp hn (by omega) hT
  exact Or.inr (w.pure_bands hp hb hk hd)

#print axioms pure_band_alternative

