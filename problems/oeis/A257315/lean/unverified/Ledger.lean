import Potential
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}

def Stain (e p : ℕ) : Prop :=
  ∃ m, m ≤ p^2 ∧ p ∣ m ∧ (m-32).Prime ∧ ∃ s : ℕ, s.Prime ∧ s^e ≤ p ∧ s ∣ m

lemma Stain.strict (h : Stain e p) (he : 2 ≤ e) (hp : p.Prime) :
    ∃ m, p ≤ m ∧ m < p^2 ∧ p ∣ m ∧ (m-32).Prime ∧ ¬m.Prime ∧
      ∃ s : ℕ, s.Prime ∧ s^e ≤ p ∧ s ∣ m := by
  obtain ⟨m,hm,hd,hp',s,hs,hsp,hsd⟩ := h
  have hlt : s < p := lt_of_lt_of_le
    (by simpa using Nat.pow_lt_pow_right hs.one_lt (by omega : 1 < e)) hsp
  have hne : s ∣ p → False := fun hd' =>
    hlt.ne ((Nat.prime_dvd_prime_iff_eq hs hp).mp hd')
  have hg := hp'.two_le
  refine ⟨m,Nat.le_of_dvd (by omega) hd,lt_of_le_of_ne hm ?_,hd,hp',?_,s,hs,hsp,hsd⟩
  · intro heq
    exact hne (hs.dvd_of_dvd_pow (heq ▸ hsd : s ∣ p^2))
  intro hmp
  have heq := (Nat.prime_dvd_prime_iff_eq hp hmp).mp hd
  exact hne (heq.symm ▸ hsd)

lemma unique_great_prime (hp : p.Prime) (hq : q.Prime)
    (hd : p ∣ m) (hd' : q ∣ m) (hm : 0 < m)
    (hx : m < p^2) (hy : m < q^2) : p = q := by
  by_contra hn
  have h := Nat.le_of_dvd hm (((Nat.coprime_primes hp hq).mpr hn).mul_dvd_of_dvd_of_dvd hd hd')
  rw [pow_two] at hx hy
  rcases le_total p q with hl|hl
  · exact hx.not_ge ((Nat.mul_le_mul_left p hl).trans h)
  exact hy.not_ge ((Nat.mul_le_mul_right q hl).trans h)

lemma large_loss (hi : 3 ≤ i) (hcomp : ¬(a i).Prime)
    (hl : 2 ≤ l) (hpow : (a (i+1)^2)^(l^2) ≤ a i) :
    2 * Real.log l ≤ loss i := by
  have hg := adjusted_ge (by omega : 3 ≤ i+1)
  have hle := (Nat.pow_le_pow_left (adjusted_bounds (by omega : 3 ≤ i+1)).2 _).trans hpow
  have hh := height_mono (one_lt_pow₀ hg (by positivity : l^2 ≠ 0)) hle
  rw [height_power hg (pow_pos (by omega : 0 < l) 2),Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hh
  unfold loss
  rw [adjusted_eq hcomp]
  exact le_max_of_le_left (by linarith)


lemma stain_loss (hl : 2 ≤ l) (hB : 35 ≤ B)
    (hc : ∀ x ≥ B, x ≤ x^l ∧ Control x (x^l))
    (hp : p.Prime) (hbp : B^(l*2*l^2) ≤ p) (hs : Stain (l*2*l^2) p)
    (hi : 3 ≤ i) (hd : p ∣ a i) (hy : p^2 ≤ a (i+1)) :
    ∃ k, k ≤ i ∧ p ∣ a k ∧ a k < p^2 ∧ 2 * Real.log l ≤ loss k := by
  have he : 2 ≤ l*2*l^2 := by
    have h := Nat.le_mul_of_pos_right (l*2) (pow_pos (by omega : 0 < l) 2)
    omega
  have hbpow := Nat.pow_lt_pow_right (by omega : 1 < B) (by omega : 1 < l*2*l^2)
  rw [pow_one] at hbpow
  have hbp' : 35 < p := by omega
  obtain ⟨m,hpm,hm,hdm,hmp,hcomp,s,hsp,hsl,hsd⟩ := hs.strict he hp
  have heq : m-32+32 = m := by omega
  obtain ⟨k,hk,hki,hke⟩ := saturated (by omega : 2 ≤ i) hp hd hmp (by rwa [heq])
    (by rw [heq]; exact hm.trans_le hy)
  rw [heq] at hke
  subst m
  have hk3 : 3 ≤ k := by
    by_contra! hlt
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · have : a 1 = 34 := rfl
      omega
    have : a 2 = 35 := rfl
    omega
  have hy' := (hc (max B s) (le_max_left _ _)).2 _ (by omega : 2 ≤ k) _
    hsp hsd (le_max_right _ _)
  refine ⟨k,hki,hdm,hm,large_loss hk3 hcomp hl ?_⟩
  apply (Nat.pow_le_pow_left (Nat.pow_le_pow_left hy' 2) (l^2)).trans
  rw [← pow_mul,← pow_mul,← mul_assoc]
  apply le_trans _ hpm
  rcases le_total B s with h|h
  · rwa [max_eq_right h]
  rwa [max_eq_left h]


lemma total_square_gains (hl : 2 ≤ l) (hB : 35 ≤ B)
    (hc : ∀ x ≥ B, x ≤ x^l ∧ Control x (x^l))
    (S : Finset ℕ) (hS : S ⊆ Finset.range N)
    (hh : ∀ i ∈ S, 3 ≤ i ∧ 0 < gain i ∧ ¬((a i).Prime ∧ a (i+1) < a i^2) ∧
        B ≤ (a i).minFac ∧ B^(l*2*l^2) ≤ (a i).minFac ∧ Stain (l*2*l^2) (a i).minFac) :
    2 * ∑ i ∈ S, gain i ≤ ∑ i ∈ Finset.range N, loss i := by
  classical
  let P (i : ℕ) := (a i).minFac
  let T := S.image P
  have hdata (p : ℕ) (hp : p ∈ T) : p.Prime ∧ B ≤ p ∧
      ∃ k < N, p ∣ a k ∧ a k < p^2 ∧ 2 * Real.log l ≤ loss k := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hi3,hg,ho,hb,hbp,hst⟩ := hh i hi
    have ha := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
    have hpr := Nat.minFac_prime (by omega : a i ≠ 1)
    obtain ⟨k,hki,hk⟩ := stain_loss hl hB hc hpr hbp hst hi3
      (Nat.minFac_dvd _) (gain_other hi3 hg ho).1
    exact ⟨hpr,hb,k,hki.trans_lt (Finset.mem_range.mp (hS hi)),hk⟩
  choose! g hg using fun p hp => (hdata p hp).2.2
  have hinj : Set.InjOn g (↑T : Set ℕ) := by
    intro p hp q hq he
    obtain ⟨_,hd,hm,_⟩ := hg p hp
    obtain ⟨_,hd',hm',_⟩ := hg q hq
    rw [← he] at hd' hm'
    have hpos : 0 < a (g p) := by
      by_cases hi : 2 ≤ g p
      · have := (a_odd_and_ge_35 hi).2
        omega
      rcases (show g p = 0 ∨ g p = 1 by omega) with h|h <;> rw [h] <;> decide
    exact unique_great_prime (hdata p hp).1 (hdata q hq).1 hd hd' hpos hm hm'
  have htotal (p : ℕ) (hp : p ∈ T) :
      (∑ i ∈ S.filter (fun i => P i = p), gain i) ≤ Real.log l := by
    obtain ⟨hpr,hbp,_⟩ := hdata p hp
    have hsum := total_on_prime (S.filter (fun i => P i = p)) hpr (hc p hbp).1 (by
      intro i hi
      obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
      obtain ⟨hi3,hg,ho,_⟩ := hh i hi
      have hd : p ∣ a i := he ▸ Nat.minFac_dvd _
      exact ⟨hi3,hd,(hc p hbp).2 _ (by omega) _ hpr hd le_rfl,(gain_other hi3 hg ho).2⟩)
    rw [height_power hpr.one_lt (by omega)] at hsum
    linarith
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := T) (g := P)
    (fun i hi => Finset.mem_image_of_mem P hi) gain,Finset.mul_sum]
  have hsub : T.image g ⊆ Finset.range N := by
    intro k hk
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (hg p hp).1
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => loss_nonneg k))
  rw [Finset.sum_image hinj]
  exact Finset.sum_le_sum (fun p hp =>
    (mul_le_mul_of_nonneg_left (htotal p hp) (by norm_num : (0:ℝ) ≤ 2)).trans (hg p hp).2.2.2)

#print axioms total_square_gains
