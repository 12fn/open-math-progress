import WideBand
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

def Unspoiled (e p Y : ℕ) : Prop :=
  ∀ z : ℕ, z.Prime → p ∣ z+32 → z+32 ≤ Y →
    ∀ s : ℕ, s.Prime → s ∣ z+32 → p < s^e

lemma HighWitness.used_value (h : HighWitness l n p Y)
    (hz : z.Prime) (hd : p ∣ z+32) (hle : z+32 ≤ Y) :
    ∃ k ≥ 1, a k = z+32 := by
  obtain ⟨i,hi,hdi,hyi⟩ := h.used
  rcases (hle.trans hyi).eq_or_lt with he | hlt
  · exact ⟨i+1,by omega,he.symm⟩
  obtain ⟨k,hk,_,hke⟩ := saturated hi h.prime hdi hz hd hlt
  exact ⟨k,hk,hke⟩

lemma HighWitness.interval_dip (hy : HighWitness l n p Y) (hr : Regime l B)
    (ha : B^(2*l) ≤ A) (h3 : a 3 ≤ A)
    (hap : A < p) (hY : Y ≤ A^W) (hno : ¬Unspoiled (2*l*W) p Y) :
    ∃ k, CapDown (lg A) k ∧ p ≤ a k ∧ a k ≤ Y := by
  unfold Unspoiled at hno
  push Not at hno
  obtain ⟨z,hz,hd,hle,s,hs,hd',hsmall⟩ := hno
  obtain ⟨k,hk,hke⟩ := hy.used_value hz hd hle
  have hpz := Nat.le_of_dvd (by omega : 0 < z+32) hd
  have hl := hr.1
  have hb := hr.2.1.trans ((Nat.le_self_pow (by omega : 2*l ≠ 0) B).trans ha)
  have hw : W ≠ 0 := by intro hz; rw [hz,pow_zero] at hY; omega
  have hsA : s^(2*l) ≤ A := (Nat.pow_le_pow_iff_left hw).mp
    (by rw [← pow_mul]; exact hsmall.trans (hpz.trans (hle.trans hY)))
  have hk4 : 4 ≤ k := by
    by_contra! hle'
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl
    · have : a 1 = 34 := rfl
      omega
    · have : a 2 = 35 := rfl
      omega
    omega
  have hnext := hr.at_divisor (by omega : 2 ≤ k) hs.two_le (by rwa [hke])
  have hh : capped (k+1) ≤ A := by
    apply (capped_bounds (by omega : 3 ≤ k+1)).2.trans
    apply (Nat.pow_le_pow_left hnext _).trans
    rw [← pow_mul,mul_comm l]
    rcases le_total B s with hbs|hbs
    · rwa [max_eq_right hbs]
    rwa [max_eq_left hbs]
  refine ⟨k,⟨hk4,lg_lt (by omega) ?_,lg_le (capped_pos (by omega)) hh⟩,by omega,by omega⟩
  exact lt_of_lt_of_le (by omega : A < a k) (capped_bounds (by omega)).1

lemma disjoint_dips (hnp : ¬Perm) (hw : 1 ≤ W) (ha : 1 ≤ A) (m : ℕ)
    (h : ∀ X ≥ A, X^W ≤ A^(W^m) →
      ∃ k, CapDown (lg A) k ∧ X < a k ∧ a k ≤ X^W) :
    m ≤ capCount (lg A) := by
  classical
  have hs (n : ℕ) (hn : n ≤ m) : ∃ S : Finset ℕ,
      S.card = n ∧ ∀ k ∈ S, CapDown (lg A) k ∧ a k ≤ A^(W^n) := by
    induction n with
    | zero => exact ⟨∅,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨S,hS,hK⟩ := ih (by omega)
      have hlo : A ≤ A^(W^n) := Nat.le_self_pow (by positivity) _
      have hhi : (A^(W^n))^W ≤ A^(W^m) := by
        rw [← pow_mul,← pow_succ]
        exact Nat.pow_le_pow_right ha (Nat.pow_le_pow_right hw hn)
      obtain ⟨k,hk,hl,hu⟩ := h _ hlo hhi
      have hnot : k ∉ S := fun h => hl.not_ge (hK _ h).2
      rw [pow_succ W,pow_mul A]
      refine ⟨insert k S,by rw [Finset.card_insert_of_notMem hnot,hS],fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact ⟨hk,hu⟩
      exact ⟨(hK _ hi).1,(hK _ hi).2.trans (Nat.le_self_pow (by omega) _)⟩
  obtain ⟨S,hS,hK⟩ := hs m le_rfl
  rw [capCount,Set.ncard_eq_toFinset_card _ (cap_finite hnp _),← hS]
  exact Finset.card_le_card fun i hi => (cap_finite hnp _).mem_toFinset.mpr (hK i hi).1


def RareHigh (l n e K p Y : ℕ) : Prop :=
  p.Prime ∧ p ∣ Y ∧ (Y-32).Prime ∧ p^(2*n+1) < Y^n ∧ Y ≤ p^l ∧
    Unspoiled e p Y ∧ (wideHits n p).card ≤ K

lemma HighWitness.rare (h : HighWitness l n p Y) (hclean : Unspoiled e p Y)
    (hfew : (wideHits n p).card ≤ K) : RareHigh l n e K p Y := by
  have hy := h.shift.two_le
  refine ⟨h.prime,h.dvd,h.shift,lt_of_lg (pow_pos (by omega : 0 < Y) _) ?_,h.bound,hclean,hfew⟩
  rw [lg_pow,lg_pow,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  exact h.high

lemma LowActivity.rare (hlow : LowActivity l m K D) (hnp : ¬Perm) (hr : Regime l B)
    (hm : l ≤ m) (hn : 4*m ≤ n) (hn' : 9*(K+1) ≤ n) (hcap : ∀ J, capCount J ≤ C)
    (h0 : D ≤ A) (ht : HighEnough l B (lg A))
    (ha : B^(4*l) ≤ A) (h3 : a 3 ≤ A) :
    ∃ p > A, ∃ Y ≤ A^(highWidth l ^ (C+1)),
      RareHigh l n (2*l*(highWidth l ^ (C+1))) (wideLimit l n K C) p Y := by
  have hl := hr.1
  have hba := (Nat.pow_le_pow_right (by have := hr.2.1; omega : 0 < B)
    (show 2*l ≤ 4*l by omega)).trans ha
  have hbig := hr.2.1.trans ((Nat.le_self_pow (by omega : 2*l ≠ 0) B).trans hba)
  have hw : 1 ≤ highWidth l := by change 0 < highWidth l; unfold highWidth; positivity
  by_contra! hno
  apply Nat.not_succ_le_self C
  apply le_trans _ (hcap (lg A))
  apply disjoint_dips hnp hw (by omega)
  intro X hX hhi
  obtain ⟨p,hp,Y,hY,hy⟩ := high_interval hnp hr hm hn' hlow (h0.trans hX)
    (by omega : 1 < X) (ht.up (lg_le (by omega) hX))
  have hbound := hy.wide.few hnp hr hm hn (by omega) (by omega) hcap (hlow p (by omega))
  have hbad := hno p (hX.trans_lt hp) Y (hY.trans hhi)
  obtain ⟨k,hk,hk',hky⟩ := hy.interval_dip hr hba h3 (hX.trans_lt hp) (hY.trans hhi)
    (fun h => hbad (hy.rare h hbound))
  exact ⟨k,hk,hp.trans_le hk',hky.trans hY⟩


def UniformRareHigh (l : ℕ) : Prop :=
  ∃ n ≥ 1, ∃ e ≥ 1, ∃ K T : ℕ, ∀ A ≥ T, ∃ p > A, ∃ Y ≤ A^e, RareHigh l n e K p Y

lemma LowActivity.uniform (hlow : LowActivity l m K D) (hnp : ¬Perm)
    (hr : Regime l B) (hm : l ≤ m) (hcap : ∀ J, capCount J ≤ C) :
    UniformRareHigh l := by
  let n := 4*m + 9*(K+1)
  let W := highWidth l ^ (C+1)
  have hl := hr.1
  have hw : 0 < W := by unfold W highWidth; positivity
  let T := max D (max (a 3) (max (capped 4) (B^(4*l))))
  have hb := hr.2.1
  refine ⟨n,by unfold n; omega,2*l*W,by change 0 < 2*l*W; positivity,
    wideLimit l n K C,T,fun A ha => ?_⟩
  unfold T at ha
  have hba : B^(4*l) ≤ A := by omega
  have hB := (Nat.le_self_pow (by omega : 4*l ≠ 0) B).trans hba
  have h4 : capped 4 ≤ A := by omega
  have ht : HighEnough l B (lg A) := by
    refine ⟨lg_pos (by omega),lg_le (capped_pos (by decide)) h4,?_⟩
    have hh := lg_le (pow_pos (by omega : 0 < B) _) hba
    rw [lg_pow,Nat.cast_mul,Nat.cast_ofNat] at hh
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (lg_pos (by omega : 1 < B)).le]
  obtain ⟨p,hp,Y,hY,hy⟩ := hlow.rare hnp hr hm (by unfold n; omega : 4*m ≤ n)
    (by unfold n; omega) hcap (by omega) ht hba (by omega)
  exact ⟨p,hp,Y,hY.trans (Nat.pow_le_pow_right (by omega)
    (Nat.le_mul_of_pos_left _ (by omega : 0 < 2*l))),hy⟩

#print axioms LowActivity.uniform
