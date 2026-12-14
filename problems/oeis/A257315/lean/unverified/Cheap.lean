import Prior
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}

def Clean (e q Y : ℕ) : Prop :=
  ∀ m ≤ Y, q ∣ m → (m-32).Prime → ∀ s : ℕ, s.Prime → s ∣ m → q < s^e

lemma energy_exponent (hl : 2 ≤ l) : l < l*2*l^2 := by
  have h := Nat.le_mul_of_pos_right (l*2) (pow_pos (by omega : 0 < l) 2)
  omega

lemma unclean_loss (hl : 2 ≤ l) (hB : 35 ≤ B)
    (hc : ∀ x ≥ B, x ≤ x^l ∧ Control x (x^l))
    (hp : p.Prime) (hbp : B^(l*2*l^2) ≤ p) (hs : ¬Clean (l*2*l^2) p (a (i+1)))
    (hi : 3 ≤ i) (hd : p ∣ a i) (hy : a (i+1) < p^2) :
    ∃ k, k ≤ i+1 ∧ p ∣ a k ∧ 0 < a k ∧ a k < p^2 ∧ 2 * Real.log l ≤ loss k := by
  unfold Clean at hs
  push Not at hs
  obtain ⟨m,hm',hdm,hmp,s,hsp,hsd,hsl⟩ := hs
  have he := energy_exponent hl
  have hbpow := Nat.pow_lt_pow_right (by omega : 1 < B) (by omega : 1 < l*2*l^2)
  rw [pow_one] at hbpow
  have hbp' : 35 < p := by omega
  have hm := hm'.trans_lt hy
  have hpm := Nat.le_of_dvd (by have := hmp.two_le; omega : 0 < m) hdm
  have hcomp : ¬m.Prime := by
    intro h
    have hps := ((Nat.prime_dvd_prime_iff_eq hsp h).mp hsd).trans
      ((Nat.prime_dvd_prime_iff_eq hp h).mp hdm).symm
    subst s
    have := Nat.pow_lt_pow_right hp.one_lt (by omega : 1 < l*2*l^2)
    rw [pow_one] at this
    omega
  have heq : m-32+32 = m := by omega
  obtain ⟨k,hk,hke⟩ : ∃ k, 1 ≤ k ∧ k ≤ i+1 ∧ a k = m := by
    rcases hm'.eq_or_lt with h|h
    · exact ⟨i+1,by omega,le_rfl,h.symm⟩
    obtain ⟨k,hk,hki,hke⟩ := saturated (by omega : 2 ≤ i) hp hd hmp (by rwa [heq])
      (by rwa [heq])
    exact ⟨k,hk,by omega,hke.trans heq⟩
  obtain ⟨hki,hke⟩ := hke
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
  refine ⟨k,hki,hdm,by omega,hm,large_loss hk3 hcomp hl ?_⟩
  apply (Nat.pow_le_pow_left (Nat.pow_le_pow_left hy' 2) (l^2)).trans
  rw [← pow_mul,← pow_mul,← mul_assoc]
  apply le_trans _ hpm
  rcases le_total B s with h|h
  · rwa [max_eq_right h]
  rwa [max_eq_left h]



def CheapStep (l q : ℕ) : Prop :=
  q.Prime ∧ (q-32).Prime ∧ ∃ i ≥ 3, a i = q ∧
    ∃ d c, 2 ≤ d ∧ d < c ∧ c < q ∧ a (i-1) = q*d ∧ a (i+1) = q*c ∧
      (q*d-32).Prime ∧ (q*c-32).Prime ∧ Clean (l*2*l^2) q (q*c) ∧
      (∀ v, 2 ≤ v → v < c → (q*v-32).Prime → q*v ≤ v^l) ∧
      ((earlierSet q d c).card : ℝ) * logStep l <
        2 * (height (q*c) - height (q*d))

lemma split_prime_gain (hi : 3 ≤ i) (hg : 0 < gain i)
    (hp : (a i).Prime) (hy : a (i+1) < a i^2) :
    ∃ d c, 2 ≤ d ∧ d < c ∧ c < a i ∧ a (i-1) = a i*d ∧ a (i+1) = a i*c ∧
      (a i*d-32).Prime ∧ (a i*c-32).Prime ∧
      gain i = height (a i*c) - height (a i*d) := by
  obtain ⟨⟨d,hd⟩,⟨c,hc⟩⟩ := prime_neighbors hi hp
  have hn := (gain_prime hi hg hp hy).1
  have hdc := Nat.lt_of_mul_lt_mul_left (hd.ge.trans_lt (hn.trans_eq hc))
  have hd2 : 2 ≤ d := by
    have hh := (a_odd_and_ge_35 (by omega : 2 ≤ i-1)).2
    by_contra! hlt
    rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl
    · rw [mul_zero] at hd; omega
    rw [mul_one] at hd
    exact a_ne_of_lt (by omega : 1 ≤ i-1) (by omega : i-1 < i) hd
  refine ⟨d,c,hd2,hdc,Nat.lt_of_mul_lt_mul_left
    (hc.ge.trans_lt (hy.trans_eq (pow_two _))),hd,hc,?_,?_,?_⟩
  · rw [← hd]
    exact sub_32_mapsTo (Set.mem_Ici.mpr (by omega : 1 ≤ i-1))
  · rw [← hc]
    exact sub_32_mapsTo (Set.mem_Ici.mpr (by omega : 1 ≤ i+1))
  rw [(gain_spec hi hg).2.2,← hc,← hd]
  unfold adjusted
  rw [if_pos ⟨hp,hy⟩,min_eq_left hn.le]


def Paid (i : ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ k ∈ S, k ≤ i+1 ∧ a i ∣ a k ∧ 0 < a k ∧ a k < a i^2) ∧
    2 * gain i ≤ ∑ k ∈ S, loss k

lemma paid_prime_gain (hl : 2 ≤ l) (hB : 35 ≤ B)
    (hc : ∀ x ≥ B, x ≤ x^l ∧ Control x (x^l))
    (hi : 3 ≤ i) (hg : 0 < gain i) (hp : (a i).Prime) (hy : a (i+1) < a i^2)
    (hbp : B^(l*2*l^2) < a i) (hn : ¬CheapStep l (a i)) : Paid i := by
  by_cases hcl : Clean (l*2*l^2) (a i) (a (i+1))
  · obtain ⟨d,c,hd,hdc,hcq,ha,ha',hpd,hpc,he⟩ := split_prime_gain hi hg hp hy
    have hb := (Nat.pow_le_pow_right (by omega : 0 < B)
      (energy_exponent hl).le).trans_lt hbp
    have hv := fun v hv hvc hpp =>
      prior_cost hl hB hc hp hb hi rfl ha ha' hcq (v := v) hv hvc hpp
    have hprice : 2 * gain i ≤ ((earlierSet (a i) d c).card : ℝ) * logStep l := by
      by_contra! hlt
      apply hn
      refine ⟨hp,sub_32_mapsTo (Set.mem_Ici.mpr (by omega : 1 ≤ i)),
        i,hi,rfl,d,c,hd,hdc,hcq,ha,ha',hpd,hpc,ha' ▸ hcl,
        fun v h1 h2 h3 => (hv v h1 h2 h3).1,?_⟩
      rwa [he] at hlt
    obtain ⟨S,hcard,hS⟩ := collect_prior hp hcq
      (fun v h1 h2 h3 => (hv v h1 h2 h3).2)
    refine ⟨S,?_,?_⟩
    · intro k hk
      obtain ⟨hk,hd,hp,hm,_⟩ := hS _ hk
      exact ⟨by omega,hd,hp,hm⟩
    apply hprice.trans
    rw [← hcard,← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum (fun k hk => (hS k hk).2.2.2.2)
  obtain ⟨k,hk,hd,hpos,hm,hlo⟩ := unclean_loss hl hB hc hp hbp.le hcl hi (dvd_refl _) hy
  refine ⟨{k},?_,?_⟩
  · simpa only [Finset.mem_singleton,forall_eq] using
      (show k ≤ i+1 ∧ a i ∣ a k ∧ 0 < a k ∧ a k < a i^2 from ⟨hk,hd,hpos,hm⟩)
  rw [Finset.sum_singleton]
  have hle := (gain_prime hi hg hp hy).2.trans
    (Real.log_le_log (by norm_num) (by exact_mod_cast hl : (2:ℝ) ≤ l))
  linarith



lemma total_prime_gains (S : Finset ℕ) (hS : S ⊆ Finset.range N)
    (hh : ∀ i ∈ S, 3 ≤ i ∧ (a i).Prime ∧ Paid i) :
    2 * ∑ i ∈ S, gain i ≤ ∑ i ∈ Finset.range (N+1), loss i := by
  classical
  choose! T hT using fun i hi => (hh i hi).2.2
  have hd : (↑S : Set ℕ).PairwiseDisjoint T := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    obtain ⟨_,h1,h2,h3⟩ := (hT _ hi).1 k hk
    obtain ⟨_,h4,_,h5⟩ := (hT _ hj).1 k hk'
    have he := unique_great_prime (hh i hi).2.1 (hh j hj).2.1 h1 h4 h2 h3 h5
    exact hne (a_injOn (Set.mem_Ici.mpr ((by decide : 1 ≤ 3).trans (hh i hi).1))
      (Set.mem_Ici.mpr ((by decide : 1 ≤ 3).trans (hh j hj).1)) he)
  have hsub : S.biUnion T ⊆ Finset.range (N+1) := by
    intro k hk
    obtain ⟨i,hi,hki⟩ := Finset.mem_biUnion.mp hk
    exact Finset.mem_range.mpr (((hT i hi).1 k hki).1.trans_lt
      (Nat.succ_lt_succ (Finset.mem_range.mp (hS hi))))
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => loss_nonneg i))
  rw [Finset.sum_biUnion hd,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi => (hT i hi).2)

