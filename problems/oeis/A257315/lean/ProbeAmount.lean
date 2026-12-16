import Subpower
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

lemma term_set_finite (X W : ℕ) :
    {i : ℕ | X < a i ∧ a i ≤ X^W}.Finite := by
  let T := {i : ℕ | 1 ≤ i ∧ X < a i ∧ a i ≤ X^W}
  have hf : T.Finite := by
    have hi : a '' T ⊆ Set.Iic (X^W) := by rintro _ ⟨i,hi,rfl⟩; exact hi.2.2
    exact ((Set.finite_Iic _).subset hi).of_finite_image
      (a_injOn.mono fun _ h => Set.mem_Ici.mpr h.1)
  apply (hf.insert 0).subset
  intro i hi
  exact or_iff_not_imp_left.mpr fun he => ⟨Nat.one_le_iff_ne_zero.mpr he,hi⟩

noncomputable def termSet (W X : ℕ) := (term_set_finite X W).toFinset

lemma mem_termSet : i ∈ termSet W X ↔ X < a i ∧ a i ≤ X^W :=
  (term_set_finite _ _).mem_toFinset

lemma term_count_few (h : SparseIntervals W) : Few (fun X => (termSet W X).card) := by
  intro k hk
  obtain ⟨T,hT⟩ := h k hk
  exact ⟨T,fun X hx => hT _ hx _ (fun i hi => mem_termSet.mp hi)⟩

noncomputable def probesUsed (l X : ℕ) := (termSet (4*l) X).card * (4*l)
noncomputable def probeDepth (l X : ℕ) := 9*(probesUsed l X+1)

lemma depth_few (h : SparseIntervals (4*l)) : Few (probeDepth l) :=
  (Few.const 9).mul (((term_count_few h).mul (Few.const (4*l))).add (Few.const 1))

lemma CapUp.locate (h : CapUp H i) (hr : Regime l B) (ht : HighEnough l B H)
    (hx : 1 < X) (hlo : 2*l*lg X ≤ H) (hhi : H ≤ 4*l*lg X) :
    X < squareSource H i ∧ ∃ k ∈ termSet (4*l) X, squareSource H i ∣ a k ∧
      0 < a k ∧ a k ≤ X^(4*l) := by
  classical
  have hg := (h.square_source hr ht).large hr.1 hlo
  have hi := h.1
  refine ⟨hg,?_⟩
  obtain ⟨k,hk,hd,hh⟩ : ∃ k ≥ 2, squareSource H i ∣ a k ∧ lg (a k) ≤ H := by
    unfold squareSource
    split
    · exact ⟨i,by omega,Nat.minFac_dvd _,h.sizes.1⟩
    have hd := (joint_spec (by omega : 2 ≤ i-2)).2.2.2
    rw [show i-2+1 = i-1 by omega] at hd
    exact ⟨i-1,by omega,hd,(h.full_indirect ‹_›).2.2.1⟩
  have ha : 0 < a k := by have := (a_odd_and_ge_35 hk).2; omega
  have hle : a k ≤ X^(4*l) := by
    apply le_of_lg (pow_pos (by omega) _)
    rw [lg_pow,Nat.cast_mul,Nat.cast_ofNat]
    exact hh.trans hhi
  exact ⟨k,mem_termSet.mpr ⟨hg.trans_le (Nat.le_of_dvd ha hd),hle⟩,hd,ha,hle⟩

lemma available_probe (hnp : ¬Perm) (hr : Regime l B)
    (hx : 1 < X) (ht : HighEnough l B (lg X))
    (hl : 2*l*lg X ≤ H) (hu : H ≤ 4*l*lg X)
    (hn : 1 ≤ n) (hno : ¬AboveSquare l n H) :
    ∃ p, (FullSource l H p ∧ (n:ℝ)*H ≤ (2*n+4:ℝ)*lg p) ∧
      X < p ∧ p.Prime ∧ ∃ i ∈ termSet (4*l) X, p ∣ a i ∧ 0 < a i ∧ a i ≤ X^(4*l) := by
  classical
  have hl' : (2:ℝ) ≤ l := by exact_mod_cast hr.1
  have hH := ht.up (show lg X ≤ H by nlinarith [lg_pos hx])
  obtain ⟨T,hT,hs⟩ := cap_up_set hnp hH.start
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have h := hs i hi
  have hp := h.square_source hr hH
  obtain ⟨hgt,hex⟩ := h.locate hr hH hx hl hu
  refine ⟨_,⟨hp,le_of_not_gt ?_⟩,hgt,hp.prime,hex⟩
  unfold squareSource
  split
  · exact fun hbig => hno (h.high_direct hr hH hn ‹_› rfl hbig)
  exact fun hbig => hno (h.high_indirect hr hH ‹_› hbig)


lemma probe_above (hnp : ¬Perm) (hr : Regime l B) (hx : 1 < X)
    (ht : HighEnough l B (lg X)) :
    ∃ H, 2*l*lg X ≤ H ∧ H ≤ 4*l*lg X ∧ AboveSquare l (probeDepth l X) H := by
  classical
  let A := X^l
  let K := probesUsed l X
  let n := probeDepth l X
  have hl := hr.1
  have hA : 1 < A := hx.trans_le (Nat.le_self_pow (by omega) X)
  have hlg : lg A = l*lg X := lg_pow _ _
  have hn : 9*(K+1) ≤ n := le_rfl
  have hb (j : ℕ) (hj : j ≤ K) :
      2*l*lg X ≤ probe A n j ∧ probe A n j ≤ 4*l*lg X := by
    obtain ⟨_,hu,he⟩ := probe_bounds hA hn hj
    rw [hlg] at hu he
    refine ⟨le_of_mul_le_mul_left ?_ (by exact_mod_cast (show 0 < n by omega) : (0:ℝ) < n),by linarith⟩
    have hnn : 0 ≤ 9*(j:ℝ)*lg A :=
      mul_nonneg (by positivity) (lg_pos hA).le
    rw [hlg] at hnn
    linarith
  by_contra! hno
  have hf (j : ℕ) (hj : j ≤ K) :=
    available_probe hnp hr hx ht (hb j hj).1 (hb j hj).2 (by omega : 1 ≤ n)
      (hno _ (hb j hj).1 (hb j hj).2)
  choose! f hf' using hf
  let S := Finset.range (K+1)
  have hinj : Set.InjOn f ↑S := by
    intro i hi j hj he
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rcases lt_trichotomy i j with h|h|h
    · exact (probe_separate hA hn h hj' (hf' i hi').1.1 (by rw [he]; exact (hf' j hj').1.2)).elim
    · exact h
    exact (probe_separate hA hn h hi' (hf' j hj').1.1 (by rw [← he]; exact (hf' i hi').1.2)).elim
  have hle : (S.image f).card ≤ K := by
    apply charge_many (termSet (4*l) X) _ hx
    intro p hp
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
    exact (hf' j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).2
  rw [Finset.card_image_of_injOn hinj,show S.card = K+1 from Finset.card_range _] at hle
  omega

lemma high_by_terms (hnp : ¬Perm) (hr : Regime l B) (hx : 1 < X)
    (ht : HighEnough l B (lg X)) :
    ∃ p > X, ∃ Y ≤ X^(4*l^2), HighWitness l (probeDepth l X) p Y := by
  obtain ⟨H,hl,hu,p,Y,hgt,hp,hy⟩ := probe_above hnp hr hx ht
  refine ⟨p,lt_of_lg hy.prime.pos (lt_of_mul_lt_mul_left (hl.trans_lt hgt) (by positivity)),
    Y,hy.bound.trans ?_,hy⟩
  apply le_of_lg (pow_pos (by omega : 0 < X) _)
  rw [lg_pow,lg_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  linarith [mul_le_mul_of_nonneg_left (hp.trans hu) (Nat.cast_nonneg (α := ℝ) l)]

#print axioms high_by_terms
