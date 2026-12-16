import Counted
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

def Unmarked (l : ℕ) (H : ℝ) (p : ℕ) : Prop :=
  ∀ c, SeenAt H p c → ∀ s : ℕ, s.Prime → s ∣ c → p < s^(2*l^3)

def Owes (J : ℝ) (p : ℕ) : Prop :=
  p.Prime ∧ ∃ k, CapDown J k ∧ p ∣ a k ∧ a k < p^2

lemma owes_count (hnp : ¬Perm) (P : Finset ℕ) (ho : ∀ p ∈ P, Owes J p) :
    P.card ≤ capCount J := by
  classical
  have hfin := cap_finite hnp J
  choose! k hk using fun p hp => (ho p hp).2
  rw [capCount,Set.ncard_eq_toFinset_card _ hfin]
  apply Finset.card_le_card_of_injOn k
  · exact fun p hp => hfin.mem_toFinset.mpr (hk p hp).1
  intro p hp q hq he
  obtain ⟨hd,hdp,hle⟩ := hk p hp
  have hh := hd.1
  have ha := (a_odd_and_ge_35 (by omega : 2 ≤ k p)).2
  obtain ⟨_,hdq,hle'⟩ := hk q hq
  rw [← he] at hdq hle'
  exact unique_great_prime (ho p hp).1 (ho q hq).1 hdp hdq (by omega) hle hle'

lemma small_log_test (hl : 2 ≤ l) (hs : s.Prime) (_hp : p.Prime)
    (hsm : s^(2*l^3) ≤ p) (hu : lg p ≤ l^2*J) : 2*l*lg s ≤ J := by
  have hv := lg_le (pow_pos hs.pos _) hsm
  rw [lg_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hv
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < l^2)
  exact le_trans (by linarith only [hv]) hu

lemma FromUp.owes (hp : FromUp l H p) (hr : Regime l B) (h3 : a 3 ≤ D) (hBD : B ≤ D)
    (hJ : 2*l*lg D ≤ J) (hl : J < lg p) (hu : lg p ≤ l^2*J)
    (hno : ¬Unmarked l H p) : Owes J p := by
  unfold Unmarked at hno
  push Not at hno
  obtain ⟨c,hc,s,hs,hd,hsm⟩ := hno
  have hB := hr.2.1
  have hbl := lg_pos (by omega : 1 < D)
  have hle : lg D ≤ J := by
    have hll : (2:ℝ) ≤ l := by exact_mod_cast hr.1
    nlinarith
  have hb := lt_of_lg hp.prime.pos (hle.trans_lt hl)
  obtain ⟨i,hi,he⟩ := hp.step
  obtain ⟨k,hk,_,hke⟩ := hp.used (by omega) (h3.trans_lt hb) hi he hc
  have hc2 := hc.1
  have hnp : ¬(a k).Prime := by rw [hke]; exact Nat.not_prime_mul hp.prime.ne_one (by omega)
  have hd' : s ∣ a k := by rw [hke]; exact hd.trans (dvd_mul_left _ _)
  have hh := hr.at_divisor (by omega : 2 ≤ k) hs.two_le hd'
  have hg : lg (capped (k+1)) ≤ J := by
    have ht := lg_le (capped_pos (by omega : 3 ≤ k+1))
      ((capped_bounds (by omega : 3 ≤ k+1)).2.trans (Nat.pow_le_pow_left hh 2))
    rw [lg_pow,lg_pow] at ht
    norm_num at ht
    apply ht.trans
    rw [← mul_assoc]
    rcases le_total B s with h|h
    · rw [max_eq_right h]
      exact small_log_test hr.1 hs hp.prime hsm hu
    rw [max_eq_left h]
    exact le_trans (mul_le_mul_of_nonneg_left (lg_le (by omega) hBD) (by positivity)) hJ
  refine ⟨hp.prime,k,⟨hk,?_,hg⟩,?_,?_⟩
  · rw [capped_eq hnp,hke]
    exact hl.trans_le (lg_le hp.prime.pos (Nat.le_mul_of_pos_right _ (by omega)))
  · rw [hke]; exact dvd_mul_right _ _
  rw [hke,pow_two]
  exact Nat.mul_lt_mul_of_pos_left hc.2.1 hp.prime.pos

