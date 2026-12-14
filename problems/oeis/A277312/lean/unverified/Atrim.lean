import Agprod
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Real Nat ArithmeticFunction

lemma coprime_line {p m b g t L : ℕ} (hp : p.Prime) (hm : 0 < m) (hlt : m < p)
    (he : g*m = b+L) (h : b*t+m = p) : m.Coprime L := by
  apply Nat.coprime_of_dvd
  intro r hr hrm hrl
  have hb : r ∣ b := (Nat.dvd_add_iff_left hrl).mpr (he ▸ dvd_mul_of_dvd_right hrm g)
  have hrp : r ∣ p := h ▸ Nat.dvd_add (dvd_mul_of_dvd_left hb t) hrm
  exact ((Nat.le_of_dvd hm hrm).trans_lt hlt).ne ((Nat.prime_dvd_prime_iff_eq hr hp).mp hrp)

noncomputable def trimmed (b L : ℕ) : ℝ :=
  ∏ p ∈ b.primeFactors.filter (fun p => ¬p ∣ L), (primeEulerFactor p)⁻¹

lemma ratio_split {m b g L : ℕ} (hg : 0 < g) (hb : 0 < b) (h2 : 2 ∣ g)
    (hd : g ∣ L) (he : g*m = b+L) (hc : m.Coprime L) :
    ratio (2*g*b) = ratio g * trimmed b L := by
  have hs : (2*g*b).primeFactors =
      g.primeFactors ∪ b.primeFactors.filter (fun p => ¬p ∣ L) := by
    ext r
    constructor
    · intro hr
      obtain ⟨hpr,hrd,_⟩ := Nat.mem_primeFactors.mp hr
      have hh : r ∣ g ∨ r ∣ b := by
        rcases hpr.dvd_mul.mp hrd with h | h
        · exact Or.inl ((hpr.dvd_mul.mp h).elim (fun h => h.trans h2) id)
        exact Or.inr h
      by_cases hl : r ∣ L
      · have hrg : r ∣ g := by
          rcases hh with h | h
          · exact h
          have ha : r ∣ g*m := by rw [he]; exact Nat.dvd_add h hl
          exact (hpr.dvd_mul.mp ha).resolve_right (fun hrm =>
            hpr.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hrm hl))
        exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hpr,hrg,hg.ne'⟩)
      · have hrb := hh.resolve_left (fun h => hl (h.trans hd))
        exact mem_union_right _ (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr,hrb,hb.ne'⟩,hl⟩)
    · intro hr
      rcases mem_union.mp hr with h | h
      · exact Nat.primeFactors_mono (dvd_mul_of_dvd_left (dvd_mul_left g 2) b) (by positivity) h
      exact Nat.primeFactors_mono (dvd_mul_left b (2*g)) (by positivity) (mem_filter.mp h).1
  have hdis : Disjoint g.primeFactors (b.primeFactors.filter (fun p => ¬p ∣ L)) :=
    disjoint_left.mpr fun p hp h => (mem_filter.mp h).2 ((Nat.dvd_of_mem_primeFactors hp).trans hd)
  rw [ratio,hs,prod_union hdis]
  rfl

#print axioms ratio_split
#print axioms coprime_line
