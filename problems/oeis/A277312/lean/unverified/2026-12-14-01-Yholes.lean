import Ypack
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def divisiblePart (X r : ℕ) := (Icc 1 X).filter fun a => r ∣ a
def untouched (X q : ℕ) := Icc 1 X \ (apPrimes X q).biUnion (divisiblePart X)
def holes (X q : ℕ) := (untouched X q).image (q^2 * ·)

lemma holes_subset {M q : ℕ} (X : ℕ) (hq : q.Prime) (hm : q^2 ≤ M) :
    holes X q ⊆ Icc 1 (X*M) := by
  intro n hn
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
  obtain ⟨ha,ha'⟩ := mem_Icc.mp (mem_sdiff.mp ha).1
  rw [mul_comm (q^2) a]
  exact mem_Icc.mpr ⟨Nat.mul_pos ha (pow_pos hq.pos _),Nat.mul_le_mul ha' hm⟩

lemma holes_disjoint {q : ℕ} (X M : ℕ) (hq : q.Prime) :
    Disjoint (packed X M) (holes X q) := by
  rw [disjoint_left]
  intro n hn hh
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hh
  obtain ⟨k,hk,h⟩ := mem_biUnion.mp hn
  obtain ⟨⟨hk0,hkX⟩,hc⟩ := cyclic_mem.mp hk
  obtain ⟨d,hd,he⟩ := mem_image.mp h
  obtain ⟨⟨hd0,_⟩,hs⟩ := smoothPart_spec.mp hd
  have hdv : q ∣ d := by
    by_contra h
    have h1 : q^2 ∣ k*d := dvd_of_mul_right_eq _ he.symm
    have h2 := ((hq.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_right h1
    rw [sq] at h2
    exact Nat.squarefree_iff_prime_squarefree.mp hc.sq q hq h2
  obtain ⟨r,hr,hqr,hdiv⟩ := lam_parent hc.sq
    (hs (Nat.mem_primeFactors.mpr ⟨hq,hdv,by omega⟩))
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrk := Nat.dvd_of_mem_primeFactors hr
  have hrX := (Nat.le_of_dvd hk0 hrk).trans hkX
  have hrq : ¬ r ∣ q^2 :=
    fun h => hqr.not_ge (Nat.le_of_dvd hq.pos (hrp.dvd_of_dvd_pow h))
  have hra := (hrp.dvd_mul.mp
    (show r ∣ q^2*a by rw [← he]; exact hrk.trans (dvd_mul_right ..))).resolve_left hrq
  have := hq.two_le
  rw [lam_prime hrp (by omega)] at hdiv
  exact (mem_sdiff.mp ha).2 (mem_biUnion.mpr ⟨r,
    mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hrX,hrp⟩,hdiv⟩,
    mem_filter.mpr ⟨(mem_sdiff.mp ha).1,hra⟩⟩)
#print axioms holes_disjoint
end OMA.A277312
