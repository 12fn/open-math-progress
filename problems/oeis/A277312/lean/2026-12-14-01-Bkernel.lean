import Atrim
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Real ArithmeticFunction

structure Cyclic (m : ℕ) : Prop where
  sq : Squarefree m
  cop : m.Coprime (carmichael m)

lemma lam_parent {m r : ℕ} (hs : Squarefree m) (hr : r ∈ (carmichael m).primeFactors) :
    ∃ q ∈ m.primeFactors, r < q ∧ r ∣ carmichael q := by
  have hp := Nat.prime_of_mem_primeFactors hr
  have hd := Nat.dvd_of_mem_primeFactors hr
  rw [sqfree_lcm hs] at hd
  obtain ⟨q,hq,hdiv⟩ := (hp.prime.dvd_finsetProd_iff carmichael).mp
    (hd.trans (Finset.lcm_dvd_prod ..))
  have hpr := Nat.prime_of_mem_primeFactors hq
  exact ⟨q,hq,(Nat.le_of_dvd (lam_pos hpr.pos) hdiv).trans_lt (lam_lt hpr.one_lt),hdiv⟩

lemma Cyclic.larger {m n r : ℕ} (hm : Cyclic m) (hn : Cyclic n)
    (hr : r ∈ m.primeFactors) (hr' : r ∈ (carmichael n).primeFactors) :
    ∃ q ∈ n.primeFactors \ m.primeFactors, r < q := by
  obtain ⟨q,hq,hlt,hdiv⟩ := lam_parent hn.sq hr'
  refine ⟨q,Finset.mem_sdiff.mpr ⟨hq,?_⟩,hlt⟩
  intro h
  have hd : r ∣ carmichael m := by rw [sqfree_lcm hm.sq]; exact hdiv.trans (dvd_lcm h)
  exact (Nat.prime_of_mem_primeFactors hr).not_dvd_one
    (hm.cop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hr) hd)

lemma Cyclic.unique {m n : ℕ} (hm : Cyclic m) (hn : Cyclic n)
    (h : m.primeFactors ⊆ n.primeFactors ∪ (carmichael n).primeFactors)
    (h' : n.primeFactors ⊆ m.primeFactors ∪ (carmichael m).primeFactors) : m = n := by
  suffices he : m.primeFactors = n.primeFactors by
    rw [← Nat.prod_primeFactors_of_squarefree hm.sq,
        ← Nat.prod_primeFactors_of_squarefree hn.sq,he]
  let E := (m.primeFactors \ n.primeFactors) ∪ (n.primeFactors \ m.primeFactors)
  by_contra hh
  have he : E.Nonempty := by
    by_contra he
    apply hh
    exact Subset.antisymm (fun p hp => by
      by_contra ha; exact he ⟨p,mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp,ha⟩)⟩)
      (fun p hp => by
        by_contra ha; exact he ⟨p,mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp,ha⟩)⟩)
  obtain ⟨r,hr,hmax⟩ := exists_max_image E id he
  rcases mem_union.mp hr with hr|hr
  · obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨q,hq,hlt⟩ := hm.larger hn ha ((mem_union.mp (h ha)).resolve_left hb)
    exact hlt.not_ge (hmax q (mem_union_right _ hq))
  · obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨q,hq,hlt⟩ := hn.larger hm ha ((mem_union.mp (h' ha)).resolve_left hb)
    exact hlt.not_ge (hmax q (mem_union_left _ hq))

#print axioms Cyclic.unique
