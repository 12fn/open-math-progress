import ACdouble
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma CoreOf.retained {n k X L r : ℕ} (h : CoreOf k n) (hn : n ∈ Icc 1 X)
    (hc : n ∉ largeChains X L) (hr : r.Prime) (hl : L < r) (hd : r ∣ n) :
    r ∈ k.primeFactors := by
  obtain ⟨hn0,hX⟩ := mem_Icc.mp hn
  have hrr := (Nat.le_of_dvd hn0 hd).trans hX
  have ht := h.cover (Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩)
  apply (mem_union.mp ht).resolve_right
  intro ho
  obtain ⟨s,hs,hrs,hdiv⟩ := lam_parent h.sq ho
  obtain ⟨hp,hsk,_⟩ := Nat.mem_primeFactors.mp hs
  have hs' := hsk.trans h.dvd
  have hsX := (Nat.le_of_dvd hn0 hs').trans hX
  have hco : r.Coprime s := hr.coprime_iff_not_dvd.mpr fun hh =>
    hrs.ne ((Nat.prime_dvd_prime_iff_eq hr hp).mp hh)
  have hr2 := hr.two_le
  rw [lam_prime hp (by omega)] at hdiv
  exact hc (mem_biUnion.mpr ⟨r,abovePrimes_spec.mpr ⟨hrr,hr,hl⟩,
    mem_biUnion.mpr ⟨s,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hsX,hp⟩,hdiv⟩,
      mem_filter.mpr ⟨hn,hco.mul_dvd_of_dvd_of_dvd hd hs'⟩⟩⟩)

def blockers (X L q : ℕ) :=
  (abovePrimes X L).filter fun r => r%q=1

lemma CoreOf.blockers {n k X L q : ℕ} (h : CoreOf k n) (hn : n ∈ Icc 1 X)
    (hc : n ∉ largeChains X L) (hq : q ∈ k.primeFactors) :
    n ∈ clearOf X (OMA.A277312.blockers X L q) := by
  refine mem_sdiff.mpr ⟨hn,?_⟩
  intro he
  obtain ⟨r,hr,hd⟩ := mem_biUnion.mp he
  obtain ⟨hr,hm⟩ := mem_filter.mp hr
  obtain ⟨_,hp,hl⟩ := abovePrimes_spec.mp hr
  have hk := h.retained hn hc hp hl (mem_filter.mp hd).2
  obtain ⟨hqp,hqk,_⟩ := Nat.mem_primeFactors.mp hq
  have hr2 : r ≠ 2 := by
    intro he
    subst r
    have hq2 := hqp.two_le
    by_cases ha : q = 2
    · simp [ha] at hm
    rw [Nat.mod_eq_of_lt (by omega : 2 < q)] at hm
    omega
  have h1 : q ∣ carmichael r := by
    rw [lam_prime hp hr2,← hm]
    exact Nat.dvd_sub_mod _
  have h2 := h1.trans (carmichael_dvd (Nat.dvd_of_mem_primeFactors hk))
  exact hqp.not_dvd_one (h.cop.gcd_eq_one ▸ Nat.dvd_gcd hqk h2)
#print axioms CoreOf.blockers

end OMA.A277312
