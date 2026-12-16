import Uniform
namespace Shift32

variable {l B K A X : ℕ} {Q : ℕ → ℕ}

lemma down_count (hinj : Function.Injective Q) (h0 : Q 0 ≤ A) {S : Finset ℕ}
    (hs : ∀ i ∈ S, A < Q i ∧ Q (i+1) ≤ A) :
    S.card ≤ Nat.card (Upwards Q A) := by
  classical
  let _ : Fact (Function.Injective Q) := ⟨hinj⟩
  have hex (i : ↥S) : ∃ j, j < i.val ∧ Q j ≤ A ∧
      ∀ t, j < t → t ≤ i.val → A < Q t := by
    have hi := (hs i.val i.property).1
    have hpos : 0 < i.val := by
      by_contra! hle
      rw [Nat.eq_zero_of_le_zero hle] at hi
      omega
    obtain ⟨j,_,hj,hq,ht⟩ := final_before (P := fun t => Q t ≤ A) h0 hpos
    refine ⟨j,hj,hq,?_⟩
    intro t hjt hti
    rcases hti.eq_or_lt with rfl | hl
    · exact hi
    exact lt_of_not_ge (ht t hjt hl)
  choose j hj using hex
  let f (i : ↥S) : Upwards Q A := ⟨j i,(hj i).2.1,(hj i).2.2 _ (by omega) (hj i).1⟩
  have hsep (i i' : ↥S) (hlt : i.val < i'.val) : j i ≠ j i' := by
    intro he
    have hji := (hj i).1
    exact ((hj i').2.2 (i.val+1) (by omega) hlt).not_ge (hs _ i.property).2
  have hf : Function.Injective f := by
    intro i i' he
    have hji : j i = j i' := congrArg Subtype.val he
    rcases lt_trichotomy i.val i'.val with hl|he'|hg
    · exact (hsep i i' hl hji).elim
    · exact Subtype.ext he'
    exact (hsep i' i hg hji.symm).elim
  simpa using Nat.card_le_card_of_injective f hf

def FewPerSquare (Q : ℕ → ℕ) (C : ℕ) : Prop :=
  ∃ T, ∀ X ≥ T, ∀ S : Finset ℕ, (∀ i ∈ S, X < Q i ∧ Q i ≤ X^2) → S.card ≤ C

lemma Limitation.thin (h : Limitation l B K) :
    ∃ C, ∀ b : ℕ, ∀ Q, ControlledPath b l B Q → FewPerSquare Q C := by
  obtain ⟨M,hm⟩ := h.bounded_crossings
  obtain ⟨N,hn⟩ := h.uniform
  refine ⟨K+N+M,?_⟩
  intro b Q hp
  let D := max (Q 0) (B^(l^3))
  have hl := h.power
  have hbd : B ≤ D :=
    (Nat.le_self_pow (pow_pos (by omega : 0 < l) 3).ne' B).trans (le_max_right _ _)
  refine ⟨D^(l^3),?_⟩
  intro X hx S hs
  obtain ⟨A,ha,hax,hw,hw'⟩ :=
    root_cut hl (h.big.trans hbd) (by decide : 1 ≤ 3) hx
  have hba := hbd.trans ha
  have hq0 : Q 0 ≤ A := (le_max_left _ _).trans ha
  have hA := h.big.trans hba
  have hpow : X^2 ≤ A^(l^11) := by
    have hh := Nat.pow_le_pow_left hw' 2
    rw [← pow_mul] at hh
    have he : l^(3+1)*2 ≤ l^11 := by
      calc
        _ ≤ l^(3+1)*l := Nat.mul_le_mul_left _ hl
        _ = l^5 := (pow_succ l 4).symm
        _ ≤ l^11 := Nat.pow_le_pow_right (by omega) (by decide)
    exact hh.trans (Nat.pow_le_pow_right (by omega) he)
  have hlow : (A^l)^l ≤ X := by
    rw [← pow_mul,← pow_two]
    exact (Nat.pow_le_pow_right (by omega : 0 < A)
      (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))).trans hw
  let P (i : ℕ) := A < Q (i+1)
  haveI : DecidablePred P := fun i => inferInstanceAs (Decidable (A < Q (i+1)))
  let R := S.filter P
  let f (i : ↥R) := Q i.val
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (hp.inj he)
  have hg (i : ↥R) : (A^l)^l < f i ∧ f i ≤ A^(l^11) ∧
      (f i).Prime ∧ Launches A (f i) := by
    obtain ⟨hi,hgt⟩ := Finset.mem_filter.mp i.property
    exact ⟨hlow.trans_lt (hs _ hi).1,(hs _ hi).2.trans hpow,(hp.edge _).1,
      hp.launches _ _ hgt⟩
  have hright := (h.capacity hba f hf hg).le.trans (Nat.add_le_add_left (hn A) K)
  rw [Fintype.card_coe] at hright
  have hleft : (S.filter fun i => ¬P i).card ≤ M := by
    apply le_trans _ (hm b Q hp A ((le_max_right _ _).trans ha))
    apply down_count hp.inj hq0
    intro i hi
    obtain ⟨hmem,hlo⟩ := Finset.mem_filter.mp hi
    exact ⟨hax.trans (hs i hmem).1,le_of_not_gt hlo⟩
  exact (Finset.card_filter_add_card_filter_not (s := S) P).symm.le.trans
    (Nat.add_le_add hright hleft)

theorem many_or_thin (h : ¬Perm) :
    ∃ l : ℕ, 2 ≤ l ∧ (Unlimited (l^11) ∨
      ∃ C D, ∀ b, ∃ Q : ℕ → ℕ, Function.Injective Q ∧
      (∀ i, Edge b (Q i) (Q (i+1))) ∧
      (∀ i, Q (i+1) ≤ (max D (Q i))^l) ∧ FewPerSquare Q C) := by
  obtain ⟨l,hl,hc⟩ := limitation_or_many h
  refine ⟨l,hl,?_⟩
  rcases hc with hu | ⟨B,K,hh⟩
  · exact Or.inl hu
  obtain ⟨C,hC⟩ := hh.thin
  right
  refine ⟨C,B,?_⟩
  intro b
  obtain ⟨Q,hp⟩ := controlled_path h hh.ctrl b
  exact ⟨Q,hp.inj,hp.edge,fun i => hp.bound i _ (le_max_left _ _)
    (le_max_right _ _),hC b Q hp⟩

#print axioms many_or_thin


lemma FewPerSquare.iterate {C : ℕ} (h : FewPerSquare Q C) :
    ∃ D, ∀ X ≥ D, ∀ n : ℕ, ∀ S : Finset ℕ,
      (∀ i ∈ S, X < Q i ∧ Q i ≤ X^(2^n)) → S.card ≤ C*n := by
  obtain ⟨D,hd⟩ := h
  refine ⟨D,?_⟩
  intro X hx n
  induction n with
  | zero =>
    intro S hs
    have he : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      simpa using (hs i hi).1.trans_le (hs i hi).2
    simp [he]
  | succ n ih =>
    intro S hs
    let Y := X^(2^n)
    have hy : D ≤ Y := hx.trans (Nat.le_self_pow (by positivity) _)
    let P := fun i => Q i ≤ Y
    haveI : DecidablePred P := fun i => inferInstanceAs (Decidable (Q i ≤ Y))
    have hlo : (S.filter P).card ≤ C*n := by
      apply ih
      intro i hi
      obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hi
      exact ⟨(hs _ hi).1,hp⟩
    have hhi : (S.filter fun i => ¬P i).card ≤ C := by
      apply hd _ hy
      intro i hi
      obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hi
      exact ⟨lt_of_not_ge hp, by unfold Y; rw [← pow_mul,← pow_succ]; exact (hs _ hi).2⟩
    rw [Nat.mul_succ]
    exact (Finset.card_filter_add_card_filter_not (s := S) P).symm.le.trans
      (Nat.add_le_add hlo hhi)

#print axioms FewPerSquare.iterate

