import ACsupport
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma CoreOf.packed_iff {X n k : ℕ} (h : CoreOf k n) (hn : 0 < n) (hx : n ≤ X) :
    n ∈ packed X X ↔ ∀ q ∈ k.primeFactors, ¬q^2 ∣ n := by
  constructor
  · intro hn' q hq hd
    obtain ⟨m,hm,hs⟩ := mem_biUnion.mp hn'
    obtain ⟨⟨hm0,_⟩,hc⟩ := cyclic_mem.mp hm
    have hu := (expansionStrip_support hm0 hs).2.2
    obtain ⟨d,hd',he⟩ := mem_image.mp hs
    have hmn : m ∣ n := ⟨d,he.symm⟩
    obtain rfl := h.unique hn (show CoreOf m n from ⟨hc,hmn,hu⟩)
    obtain ⟨hp,hqk,hk⟩ := Nat.mem_primeFactors.mp hq
    have hnd : ¬q ∣ d := by
      intro hdiv
      obtain ⟨⟨hd0,_⟩,ht⟩ := smoothPart_spec.mp hd'
      have hdv := Nat.dvd_of_mem_primeFactors (ht (Nat.mem_primeFactors.mpr ⟨hp,hdiv,by omega⟩))
      exact hp.not_dvd_one (h.cop.gcd_eq_one ▸ Nat.dvd_gcd hqk hdv)
    rw [←he] at hd
    exact Nat.squarefree_iff_prime_squarefree.mp hc.sq q hp
      (by simpa only [sq] using ((hp.coprime_iff_not_dvd.mpr hnd).pow_left 2).dvd_of_dvd_mul_right hd)
  · intro ha
    have hk := Nat.pos_of_ne_zero h.sq.ne_zero
    have hkX := (Nat.le_of_dvd hn h.dvd).trans hx
    obtain ⟨d,rfl⟩ := h.dvd
    have hd := Nat.pos_of_mul_pos_left hn
    refine mem_biUnion.mpr ⟨k,cyclic_mem.mpr ⟨⟨hk,hkX⟩,h.toCyclic⟩,
      mem_image.mpr ⟨d,smoothPart_spec.mpr ⟨⟨hd,(Nat.le_mul_of_pos_left _ hk).trans hx⟩,?_⟩,rfl⟩⟩
    intro q hq
    have hq' := Nat.primeFactors_mono (dvd_mul_left d k) hn.ne' hq
    apply (mem_union.mp (h.cover hq')).resolve_left
    intro hqk
    exact ha q hqk (by rw [sq]; exact Nat.mul_dvd_mul (Nat.dvd_of_mem_primeFactors hqk) (Nat.dvd_of_mem_primeFactors hq))

lemma packed_upper {X M : ℕ} (hm : 0 < M) : mass (packed X M) ≤ modelTotal X := by
  unfold modelTotal
  rw [show mass (packed X M) = ∑ k ∈ cyclicInputs X, mass (expansionStrip M k)
    from sum_biUnion (expansionStrip_disjoint _ _)]
  apply sum_le_sum
  intro k hk
  rw [expansionStrip_mass _ (cyclic_mem.mp hk).1.1]
  exact div_le_div_of_nonneg_right (smooth_bounds hm _
    (fun _ => Nat.prime_of_mem_primeFactors)).1 (Nat.cast_nonneg _)
#print axioms CoreOf.packed_iff
#print axioms packed_upper

end OMA.A277312
