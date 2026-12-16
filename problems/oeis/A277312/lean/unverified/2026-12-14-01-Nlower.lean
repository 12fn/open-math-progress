import Nlabels
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def cohort (R p k : ℕ) := packetHits R (p-1) (packet R k)

lemma cohort_card {R p k Y : ℕ} {ε : ℝ} (hp : p.Prime)
    (hk : k < p^2) (he : k - carmichael k = p) (hk' : p < k) (hs : Squarefree k)
    (hy : k ≤ Y) (ha : packet R k ∈ packetList ε R Y)
    (hout : p ∉ packetFirst ε R Y) : largeClass ε R ≤ (cohort R p k).card := by
  have hm : p ∈ packetHits R Y (packet R k) := by
    refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hk'.le.trans hy,hp⟩,?_⟩
    change p + carmichael k < p^2 ∧ Squarefree (p + carmichael k) ∧
      packet R (p + carmichael k) = packet R k
    rw [show p + carmichael k = k by have := hp.pos; omega]
    exact ⟨hk,hs,rfl⟩
  have hl : largeClass ε R ≤ ((packetHits R Y (packet R k)).filter (· < p)).card :=
    le_of_not_gt fun h => hout (mem_biUnion.mpr ⟨_,ha,mem_filter.mpr ⟨hm,h⟩⟩)
  refine hl.trans (card_le_card ?_)
  intro u hu
  obtain ⟨hu,hu'⟩ := mem_filter.mp hu
  obtain ⟨hu,hv⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,(Nat.mem_primesLE.mp hu).2⟩,hv⟩

theorem cohort_regular {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/4) :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p →
      largeClass ε R ≤ (cohort R p k).card := by
  obtain ⟨s,hs,h⟩ := (gap_many_primes (ε:=ε/4) (by positivity)).and
    (peers_scale.and (omega_normal one_pos))
  refine ⟨_,hs.union (packetFirst_light hε he),?_⟩
  filter_upwards [h,eventually_ge_atTop 20000,cutoff_size,
    logScale_top.eventually (eventually_ge_atTop (64/ε))] with R ha hr hc hE
      p hp hsc Y hY hy hout k hk hkp
  rw [mem_union,not_or] at hout
  obtain ⟨hw,hb,hω⟩ := ha p hp hsc Y hY hy hout.1
  have h1 : 1 ≤ R := by omega
  obtain ⟨hl,hu⟩ := hc p hsc
  have ht := (level_ge R).trans_lt (scale_prime hsc h1)
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hp ht.ne' hk hkp
  have h2 := two_lam_lt (by omega) ho hsq hn
  have hle : k ≤ Y := by omega
  refine cohort_card hp hk hkp hpk hsq hle (label_admissible (by omega) hle (hb k hk hkp)
    ?_ ?_) hout.2
  · have hh := hw k hk hkp
    rw [show k-p = carmichael k by omega] at hh
    have hr' : (20000:ℝ) ≤ R := by exact_mod_cast hr
    exact (height_cmp (by linarith : 0 < Real.log (Real.log p)) (logScale_le h1 hsc)
      (by linarith [le_logScale R]) (by rw [mul_comm]; exact (div_le_iff₀ hε).mp hE) he).trans hh
  · apply le_trans _ (label_omega hr)
    exact_mod_cast (show (k.primeFactors.card:ℝ) ≤ 10*R by
      linarith only [hu,(abs_le.mp (hω k hk hkp)).2])
#print axioms cohort_regular
end OMA.A277312
