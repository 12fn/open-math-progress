import NeighborGrowth
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

lemma SquareFault.lt (hf : SquareFault p c) (hp : p.Prime) : c < p := by
  obtain ⟨hc,hle,_,hh⟩ := hf
  rcases hh with hn|hs
  · exact lt_of_le_of_ne hle (fun he => hn (he.symm ▸ hp))
  exact lt_of_lt_of_le (by simpa using Nat.pow_lt_pow_right hc (by decide : 1 < 2)) hs

def RegularFault (b n p c : ℕ) : Prop :=
  SquareFault p c ∧ ∃ s : ℕ, s.Prime ∧ s ∣ c ∧ ∃ z : ℕ,
    z.Prime ∧ s ∣ z+32 ∧ Small b (z+32) ∧ (z+32)^(n+1) ≤ (p*c)^n

open scoped Classical in
noncomputable def paidFaults (b n p : ℕ) :=
  (Finset.range (p+1)).filter (RegularFault b n p)

lemma paid_iff : c ∈ paidFaults b n p ↔ RegularFault b n p c := by
  classical
  rw [paidFaults,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h.1.2.1),h⟩⟩

lemma Regime.at_divisor (hr : Regime l B) (hi : 2 ≤ i) (hv : 2 ≤ v) (hd : v ∣ a i) :
    a (i+1) ≤ (max B v)^l :=
  (hr.2.2.1 _ (le_max_left _ v)).2 i hi v.minFac (Nat.minFac_prime (by omega))
    ((Nat.minFac_dvd _).trans hd) ((Nat.minFac_le (by omega)).trans (le_max_right _ _))

lemma SquareFault.prime_out (hf : SquareFault p c) (hr : Regime l B)
    (hn : l ≤ n) (hb : B^(2*l) ≤ p) (hi : 2 ≤ i) (he : a i = p*c)
    (hu : (a (i+1)).Prime) (hd : a (i+1) ∣ c) :
    (a (i+1)^2)^(n+1) ≤ (p*c)^n := by
  obtain ⟨hc,hle,hpr,hh⟩ := hf
  have hl := hr.1
  rcases hh with hnp|hsq
  · obtain ⟨v,hv⟩ := hd
    have hv2 : 2 ≤ v := by
      by_contra! h
      rcases (show v = 0 ∨ v = 1 by omega) with h0|h1
      · rw [h0,mul_zero] at hv; omega
      rw [h1,mul_one] at hv
      exact hnp (hv.symm ▸ hu)
    have ht := hr.at_divisor hi hv2 (by rw [he,hv]; exact (dvd_mul_left _ _).trans (dvd_mul_left _ _))
    rcases le_total B v with hv'|hv'
    · rw [max_eq_right hv'] at ht
      have hvn := ht.trans (Nat.pow_le_pow_right (by omega : 0 < v) hn)
      have ha : a (i+1)^(n+1) ≤ c^n := by
        rw [pow_succ,hv,mul_pow]
        exact Nat.mul_le_mul_left _ hvn
      rw [← pow_mul,mul_comm 2, pow_mul]
      exact (Nat.pow_le_pow_left ha 2).trans (by
        rw [pow_two,mul_pow]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle n))
    rw [max_eq_left hv'] at ht
    have hs : a (i+1)^2 ≤ p := by
      apply (Nat.pow_le_pow_left ht 2).trans
      rwa [← pow_mul,mul_comm l]
    rw [pow_succ,mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hs _) ((Nat.pow_le_pow_left
      (Nat.le_of_dvd (by omega) (show a (i+1) ∣ c from ⟨v,hv⟩)) 2).trans
        (Nat.pow_le_pow_right (by omega) (show 2 ≤ n by omega)))
  exact (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hd) _) _).trans
    (RootHit.ratio ⟨hc,hsq,hpr⟩ (by omega))


lemma RegularFault.drop_cap (hc : RegularFault b n p c) (hr : Regime l B)
    (hn : l ≤ n) (hb : B^(2*l) ≤ p)
    (hs : Sealed b D) (hp : p.Prime) (hD : D < p)
    (hk : 3 ≤ k) (he : a k = p*c) (hx : a (k+1) ≠ p) :
    (n+1:ℝ) * lg (capped (k+1)) ≤ n * lg (p*c) := by
  obtain ⟨h,r,hr',hd,z,hz,hzd,hsm,hpow⟩ := hc
  have h2 := h.1
  have hbig : D < a k := by rw [he]; exact hD.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have hclear := hs.2 k (by omega) hbig _ hr' (hd.trans (by rw [he]; exact dvd_mul_left _ _))
  have hlt := lt_of_not_ge (fun hle => hclear _ hz hzd hle hsm)
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_add]
  apply lg_pow_le (capped_pos (by omega))
  by_cases hpr : (a (k+1)).Prime
  · have hd' := (prime_neighbors (by omega) hpr).1
    rw [Nat.add_sub_cancel,he] at hd'
    have hd'' := (hpr.dvd_mul.mp hd').resolve_left (fun hh =>
      hx ((Nat.prime_dvd_prime_iff_eq hpr hp).mp hh))
    exact (Nat.pow_le_pow_left (capped_bounds (by omega : 3 ≤ k+1)).2 _).trans
      (h.prime_out hr hn hb (by omega) he hpr hd'')
  rw [capped_eq hpr]
  exact (Nat.pow_le_pow_left hlt.le _).trans hpow

structure FullSource (l : ℕ) (H : ℝ) (p : ℕ) : Prop where
  prime : p.Prime
  reach : ∃ i ≥ 2, p ∣ a i ∧ p^2 ≤ a (i+1)
  lo : H < 2*l*lg p
  hi : 2*lg p ≤ H

lemma FullSource.large (hp : FullSource l H p) (hl : 2 ≤ l)
    (hd : 2*l*lg D ≤ H) : D < p := by
  apply lt_of_lg hp.prime.pos
  exact lt_of_mul_lt_mul_left (hd.trans_lt hp.lo) (by positivity)

lemma FullSource.used (hp : FullSource l H p) (hb : 35 < p) (hf : SquareFault p c) :
    ∃ k ≥ 3, a k = p*c := by
  obtain ⟨i,hi,hd,hbig⟩ := hp.reach
  have hge := hf.2.2.1.two_le
  have he : p*c-32+32 = p*c := by omega
  have hl : p*c-32+32 < a (i+1) := by
    rw [he]
    exact lt_of_lt_of_le (by rw [pow_two]; exact
      Nat.mul_lt_mul_of_pos_left (hf.lt hp.prime) hp.prime.pos) hbig
  obtain ⟨k,hk,_,he'⟩ := saturated hi hp.prime hd hf.2.2.1
    (by rw [he]; exact dvd_mul_right _ _) hl
  rw [he] at he'
  refine ⟨k,?_,he'⟩
  have hle := Nat.le_mul_of_pos_right p (by have := hf.1; omega : 0 < c)
  by_contra! hle'
  rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
  · have : a 1 = 34 := rfl
    omega
  have : a 2 = 35 := rfl
  omega


lemma FullSource.paid_down (hp : FullSource l H p) (hr : Regime l B) (hh : 0 < H)
    (hf : RegularFault b n p c) (hn : l ≤ n) (hs : Sealed b D)
    (hb : B^(2*l) ≤ p) (hd : D < p)
    (hk : 4 ≤ k) (he : a k = p*c) (hx : a (k+1) ≠ p) :
    ∃ j < divisions l n, CapDown (tick H l n j) k := by
  have hl := hr.1
  have hc := hf.1.1
  have hnp : ¬(a k).Prime := by rw [he]; exact Nat.not_prime_mul hp.prime.ne_one (by omega)
  have hu : lg (p*c) ≤ H := by
    rw [lg_prod hp.prime.pos (by omega)]
    linarith [hp.hi, lg_le (by omega : 0 < c) hf.1.2.1]
  have ht : H < 2*l*lg (p*c) :=
    hp.lo.trans_le (mul_le_mul_of_nonneg_left
      (lg_le hp.prime.pos (Nat.le_mul_of_pos_right _ (by omega))) (by positivity))
  obtain ⟨j,hj,hj',hj''⟩ := tick_between hl hh hu ht
    (hf.drop_cap hr hn hb hs hp.prime hd (by omega) he hx) (Real.log_natCast_nonneg _)
  exact ⟨j,hj,hk,by rwa [capped_eq hnp,he],hj'⟩

#print axioms FullSource.paid_down
