import Arepair
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Real Nat ArithmeticFunction

def exactInputs (N V g b m L : ℕ) := (range N).filter fun t =>
  Nat.gcd L (g*t) = g ∧ V < g*t+1 ∧ (g*t+1).Prime ∧ V < b*t+m ∧ (b*t+m).Prime

theorem corrected_bound {g b m L V N : ℕ} (hV : 2 ≤ V) (hg : 0 < g) (hb : 0 < b)
    (hL : 0 < L) (he : g*m = b+L) :
    ((exactInputs N V g b m L).card : ℝ) ≤
      2 * N * (ratio (2*g*b))^2 / (Real.log (V : ℝ))^2 + (V : ℝ)^640 := by
  obtain ⟨c,D,heq,hsep⟩ := fix_constant (V:=V) hL he
  have hh := sieve_pair (E:=2*g*b) (N:=N) hV (by positivity) (by simp [mul_assoc])
    heq (fun p hp => (hsep p hp).1)
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hh
  intro t ht
  obtain ⟨ht,hgcd,hq,hpr,hp,hpr'⟩ := mem_filter.mp ht
  refine mem_filter.mpr ⟨ht,Nat.coprime_of_dvd ?_⟩
  intro r hr hd hdiv
  have hm : r ∈ goodPrimes (2*g*b) V := by
    rw [← good_factors]
    exact Nat.mem_primeFactors.mpr ⟨hr,hd,(modulus_sqfree _ _).ne_zero⟩
  have hle := (good_mem hm).2.1
  have hnq : ¬r ∣ g*t+1 := fun hd => (hle.trans_lt hq).ne ((Nat.prime_dvd_prime_iff_eq hr hpr).mp hd)
  have hnp : ¬r ∣ b*t+m := fun hd => (hle.trans_lt hp).ne ((Nat.prime_dvd_prime_iff_eq hr hpr').mp hd)
  have hdc := (hr.dvd_mul.mp hdiv).resolve_left hnq
  obtain ⟨⟨hng,hnb,_⟩,hdc',hcm⟩ := hsep r hm
  by_cases hdL : r ∣ L
  · have hbt := (Nat.dvd_add_iff_left (hdc' hdL)).mpr hdc
    apply hng
    rw [← hgcd]
    exact Nat.dvd_gcd hdL (dvd_mul_of_dvd_right ((hr.dvd_mul.mp hbt).resolve_left hnb) _)
  · exact hnp ((((hcm hdL).add_left (b*t)).dvd_iff (dvd_refl _)).mp hdc)

#print axioms corrected_bound
