import WideStep
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

lemma FullSource.near (h : FullSource l H p) (_hm : 1 ≤ m) : NearActive m p := by
  obtain ⟨i,hi,hd,hbig⟩ := h.reach
  have hl := lg_le (pow_pos h.prime.pos _) hbig
  rw [lg_pow] at hl
  norm_num at hl
  refine ⟨h.prime,i,hi,hd,?_⟩
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) m),
    lg_pos h.prime.one_lt]

lemma FullSource.pool (h : FullSource l H p) (hm : 1 ≤ m) (ha : 1 < A)
    (hlo : lg A ≤ H) (hhi : H ≤ 4*lg A) :
    p ∈ nearPool l m A := by
  apply mem_nearPool.mpr
  refine ⟨h.near hm,lt_of_lg (pow_pos h.prime.pos _) ?_,
    le_of_lg (pow_pos (by omega : 0 < A) _) ?_⟩
  · rw [lg_pow,Nat.cast_mul,Nat.cast_ofNat]
    exact hlo.trans_lt h.lo
  rw [lg_pow]; norm_num; linarith [h.hi]

noncomputable def probe (A n j : ℕ) := (2*n+9*j:ℝ)*lg A / n

lemma probe_bounds (ha : 1 < A) (hn : 9*(K+1) ≤ n) (hj : j ≤ K) :
    lg A ≤ probe A n j ∧ probe A n j ≤ 4*lg A ∧
    (n:ℝ)*probe A n j = (2*n+9*j:ℝ)*lg A := by
  have hpos := lg_pos ha
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hj' : (9:ℝ)*j ≤ n := by exact_mod_cast (show 9*j ≤ n by omega)
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
  unfold probe
  rw [le_div_iff₀ hn',div_le_iff₀ hn',mul_div_cancel₀ _ hn'.ne']
  exact ⟨by nlinarith,by nlinarith, rfl⟩

lemma probe_separate (ha : 1 < A) (hn : 9*(K+1) ≤ n) (hij : i < j) (hj : j ≤ K)
    (hi : FullSource l (probe A n i) p)
    (hc : (n:ℝ)*probe A n j ≤ (2*n+4:ℝ)*lg p) : False := by
  have hlt : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
  obtain ⟨_,hu,he⟩ := probe_bounds ha hn (hij.le.trans hj)
  have he' := (probe_bounds ha hn hj).2.2
  have hl := lg_pos ha
  have hhi : lg p ≤ 2*lg A := by linarith [hi.hi]
  linarith [mul_le_mul_of_nonneg_right hlt hl.le,
    mul_le_mul_of_nonneg_left hi.hi (Nat.cast_nonneg (α := ℝ) n)]


lemma band_high (hnp : ¬Perm) (hr : Regime l B) (hm : 1 ≤ m)
    (ha : 1 < A) (ht : HighEnough l B (lg A)) (hn : 9*(K+1) ≤ n)
    (hpool : (nearPool l m A).card ≤ K) :
    ∃ H, lg A ≤ H ∧ H ≤ 4*lg A ∧ AboveSquare l n H := by
  classical
  by_contra! hno
  have hf (j : ℕ) (hj : j ≤ K) :=
    let hv := probe_bounds ha hn hj
    high_or_close hnp hr (ht.up hv.1) (by omega : 1 ≤ n) (hno _ hv.1 hv.2.1)
  choose! f hf' using hf
  have hle : (Finset.range (K+1)).card ≤ (nearPool l m A).card := by
    apply Finset.card_le_card_of_injOn f
    · intro j hj
      have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hv := probe_bounds ha hn hj'
      exact (hf' j hj').1.pool hm ha hv.1 hv.2.1
    intro i hi j hj he
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rcases lt_trichotomy i j with h|h|h
    · exact (probe_separate ha hn h hj' (hf' i hi').1 (by rw [he]; exact (hf' j hj').2)).elim
    · exact h
    exact (probe_separate ha hn h hi' (hf' j hj').1 (by rw [← he]; exact (hf' i hi').2)).elim
  rw [Finset.card_range] at hle
  omega

def LowActivity (l m K D : ℕ) : Prop :=
  ∀ A ≥ D, (nearPool l m A).card ≤ K

def highWidth (l : ℕ) := 8*l^2

lemma high_interval_at (hnp : ¬Perm) (hr : Regime l B) (hm : l ≤ m)
    (hn : 9*(K+1) ≤ n) (hlow : (nearPool l m (X^(2*l))).card ≤ K)
    (ha : 1 < X) (ht : HighEnough l B (lg X)) :
    ∃ p > X, ∃ Y ≤ X^(highWidth l), HighWitness l n p Y := by
  have hl := hr.1
  let A := X^(2*l)
  have hXA : X ≤ A := Nat.le_self_pow (by omega) _
  have hA : lg A = 2*l*lg X := by unfold A; rw [lg_pow,Nat.cast_mul,Nat.cast_ofNat]
  obtain ⟨H,hlo,hhi,p,Y,hp,hp',hy⟩ := band_high hnp hr (by omega : 1 ≤ m) (ha.trans_le hXA)
    (ht.up (lg_le (by omega) hXA)) hn hlow
  rw [hA] at hlo hhi
  refine ⟨p,lt_of_lg hy.prime.pos (lt_of_mul_lt_mul_left (hlo.trans_lt hp) (by positivity)),
    Y,hy.bound.trans ?_,hy⟩
  apply le_of_lg (pow_pos (by omega : 0 < X) _)
  rw [lg_pow,lg_pow,highWidth,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  linarith [mul_le_mul_of_nonneg_left (hp'.trans hhi) (Nat.cast_nonneg (α := ℝ) l)]

lemma high_interval (hnp : ¬Perm) (hr : Regime l B) (hm : l ≤ m)
    (hn : 9*(K+1) ≤ n) (hlow : LowActivity l m K D)
    (hX : D ≤ X) (ha : 1 < X) (ht : HighEnough l B (lg X)) :
    ∃ p > X, ∃ Y ≤ X^(highWidth l), HighWitness l n p Y :=
  high_interval_at hnp hr hm hn (hlow _ (hX.trans
    (Nat.le_self_pow (by have := hr.1; omega) _))) ha ht

#print axioms high_interval_at
#print axioms high_interval
