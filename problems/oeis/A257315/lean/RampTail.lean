import Relax
import Uphill
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A b B U V W X Y q c l i j k m e d r s t K C N : ℕ}

lemma LateBound.at_power (h : LateBound l N) (hl : 2*d ≤ l) (hpos : 1 ≤ l)
    (hi : N ≤ i) (hp : q.Prime) (hd : q ∣ a i) :
    a (i+1)^d ≤ q^(2*d+1) := by
  by_contra! hlt
  apply (Nat.pow_lt_pow_left hlt (by omega : l ≠ 0)).not_ge
  calc
    (a (i+1)^d)^l = (a (i+1)^l)^d := by rw [← pow_mul,← pow_mul,Nat.mul_comm d]
    _ ≤ (q^(2*l+2))^d := Nat.pow_le_pow_left (h i hi q hp hd) _
    _ ≤ (q^(2*d+1))^l := by
      rw [← pow_mul,← pow_mul]
      exact Nat.pow_le_pow_right hp.pos (by nlinarith)

lemma LateBound.twelfth (h : LateBound l N) (hl : 6 ≤ l)
    (hi : N ≤ i) (hp : q.Prime) (hd : q ∣ a i) :
    a (i+1)^5 ≤ q^12 := by
  by_contra! hlt
  apply (Nat.pow_lt_pow_left hlt (by omega : l ≠ 0)).not_ge
  calc
    (a (i+1)^5)^l = (a (i+1)^l)^5 := by rw [← pow_mul,← pow_mul,Nat.mul_comm 5]
    _ ≤ (q^(2*l+2))^5 := Nat.pow_le_pow_left (h i hi q hp hd) _
    _ ≤ (q^12)^l := by
      rw [← pow_mul,← pow_mul]
      exact Nat.pow_le_pow_right hp.pos (by omega)


lemma LateBound.product (h : LateBound l N) (hl : 6 ≤ l)
    (hi : N ≤ i) (hq : Shared q i) (hr : Shared r (i+1)) (hlt : q < r) :
    a (i+1) = q*r := by
  obtain ⟨hi',hqp,hqd,hqd'⟩ := hq
  obtain ⟨hi'',hrp,hrd,hrd'⟩ := hr
  have hge := (a_odd_and_ge_35 hi'').2
  have hqr := ((Nat.coprime_primes hqp hrp).mpr hlt.ne).mul_dvd_of_dvd_of_dvd hqd' hrd
  obtain ⟨k,hk⟩ := hqr
  have hk1 : k = 1 := by
    by_contra hne
    have hkp := Nat.minFac_prime hne
    have hdiv : q*r*k.minFac ∣ a (i+1) := by
      rw [hk]; exact Nat.mul_dvd_mul_left (q*r) (Nat.minFac_dvd k)
    have hd := dvd_of_mul_left_dvd hdiv
    have hg := (a_odd_and_ge_35 (by omega : 2 ≤ i+1+1)).2
    exact product_bound hqp.pos hlt (Nat.le_of_dvd (by omega) hdiv)
      (h.twelfth hl hi hqp hqd)
      ((Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hrd') _).trans
        (h.twelfth hl (by omega) hkp hd))
  simpa [hk1] using hk


lemma LateBound.ramp (hn : ¬Perm) (h : LateBound l N) (hd : 3 ≤ d) (hl : 2*d ≤ l) :
    ∃ H C, Ramp joint H C ∧ ∀ U : ℕ, H U ^ d ≤ U^(d+1) := by
  obtain ⟨H,hH⟩ := floor_scale hd
  let C := max 35 (max (joint 2) (L N).sum)
  have hearly (i : ℕ) (hi : i < N) : a (i+1) ≤ C :=
    (List.le_sum_of_mem ((mem_L_iff_exists_a N _).mpr
      ⟨i+1,by omega,by omega,rfl⟩)).trans (by unfold C; omega)
  refine ⟨H,C,⟨by unfold C; omega,fun U => (hH U).1,fun _ hi => joint_spec hi,?_,
    by unfold C; omega,?_,?_⟩,fun U => (hH U).2.1⟩
  · intro X
    obtain ⟨K,hK,ht⟩ := tail hn X
    refine ⟨K,?_⟩
    intro i hi
    have hs := joint_spec (hK.trans hi)
    exact (ht i hi).trans_le (Nat.minFac_le_of_dvd hs.2.1.two_le hs.2.2.1)
  · intro U hu i hi s hs hsi hsu
    rcases lt_or_ge i N with hlt|hge
    · exact ((hearly i hlt).trans hu).trans_lt
        ((Nat.lt_succ_of_le (hH U).1).trans_le (Nat.le_mul_of_pos_left _ hs.pos))
    by_contra! hbad
    apply (Nat.pow_le_pow_left hbad d).not_gt
    calc
      a (i+1)^d ≤ s^(2*d+1) := h.at_power hl (by omega) hge hs hsi
      _ = s^d * s^(d+1) := by rw [← pow_add]; congr 1; omega
      _ < s^d * (H U+1)^d := Nat.mul_lt_mul_of_pos_left
        ((Nat.pow_le_pow_left hsu _).trans_lt (hH U).2.2) (pow_pos hs.pos _)
      _ = _ := (mul_pow _ _ _).symm
  intro U hu i hi hq hr
  have hs := joint_spec (by omega : 2 ≤ i+1)
  have hni : N ≤ i := by
    by_contra! hlt
    have hg := (a_odd_and_ge_35 hs.1).2
    exact hr.not_ge ((Nat.le_of_dvd (by omega) hs.2.2.1).trans ((hearly i hlt).trans hu))
  exact h.product (by omega) hni (joint_spec hi) hs (hq.trans_lt hr)


theorem refined_alternative (hn : ¬Perm) :
    (∃ L ≥ 2, ∀ l ≥ L, Numerous l ∨ DenseHigh l ∨ ThinHigh l) ∨
      (∀ k n : ℕ, NearPure k n ∧ NearAbove k n) := by
  by_cases h : ∃ L ≥ 2, ∀ l ≥ L, Numerous l ∨ DenseHigh l ∨ ThinHigh l
  · exact Or.inl h
  right
  push Not at h
  intro k n
  let d := 3 + (2^(n+5)-1)*4 + (2^(n+5)-1)*k
  have hd : 3 ≤ d := by unfold d; omega
  obtain ⟨L,hL,hp⟩ := late_alternative hn
  obtain ⟨l,hl,h1,h2,h3⟩ := h (max L (2*d)) (by omega)
  obtain ⟨N,hN,ht⟩ := (((hp l (by omega)).resolve_left h1).resolve_left h2).resolve_left h3
  obtain ⟨H,C,w,hw⟩ := ht.ramp hn hd (by omega)
  have hc : (2^(n+5)-1)*4 ≤ d := by unfold d; omega
  have hk : (2^(n+5)-1)*k ≤ d := by unfold d; omega
  constructor
  · intro D
    obtain ⟨A,ha,hA,S,hs,hq⟩ := w.local_pure (by omega) hw hc D
    exact ⟨A,ha,hA,H^[n+5] A,narrow_iter hw (by omega) (by omega) hk,S,hs,hq⟩
  intro D
  obtain ⟨A,ha,hA,S,hs,hq⟩ := w.local_above (by omega) hw hc D
  exact ⟨A,ha,hA,H^[n+5] A,narrow_iter hw (by omega) (by omega) hk,S,hs,hq⟩

#print axioms refined_alternative

