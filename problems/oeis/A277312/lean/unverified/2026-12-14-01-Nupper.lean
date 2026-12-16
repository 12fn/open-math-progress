import Nencode
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma orderAtoms_count {S : Finset ℕ} {t h A : ℕ} (ha : 0 < A)
    (hs : ∀ u ∈ S, Squarefree (u+h) ∧ (u+h).totient = A ∧ (u+h).primeFactors.card = t) :
    S.card * t.factorial ≤ t ^ (cardFactors A) := by
  let e := fun u : S => (equivFinOfCardEq (hs u u.property).2.2).symm
  let F := fun x : S × Equiv.Perm (Fin t) => orderAtoms (e x.1) x.2
  have hi : Function.Injective F := by
    rintro ⟨u,σ⟩ ⟨v,τ⟩ hf
    change orderAtoms (e u) σ = orderAtoms (e v) τ at hf
    have h1 := orderAtoms_recover (e u) σ (hs _ u.property).1
    rw [hf,orderAtoms_recover (e v) τ (hs _ v.property).1] at h1
    have huv : v = u := Subtype.ext (Nat.add_right_cancel h1)
    subst v
    rw [orderAtoms_injective (e u) hf]
  have hm (x : S × Equiv.Perm (Fin t)) : F x ∈ Nat.finMulAntidiag t A := by
    have he := orderAtoms_in (e x.1) x.2 (hs _ x.1.property).1
    rwa [(hs _ x.1.property).2.1] at he
  have hh := Fintype.card_le_of_injective (fun x => (⟨F x,hm x⟩ : Nat.finMulAntidiag t A))
    (fun _ _ he => hi (congrArg Subtype.val he))
  simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_perm,Fintype.card_fin] at hh
  exact hh.trans (tuple_count _ _ ha)

lemma cohort_upper (R p k : ℕ) (hk : 0 < k) :
    (cohort R p k).card * k.primeFactors.card.factorial ≤
      k.primeFactors.card ^ (cardFactors k.totient) := by
  apply orderAtoms_count (h:=carmichael k) (Nat.totient_pos.mpr hk)
  intro u hu
  obtain ⟨_,_,hs,he⟩ := mem_filter.mp hu
  let v := u + carmichael k
  change packet R v = packet R k at he
  have hl : carmichael v = carmichael k := congrArg Prod.fst he
  have ht : v.totient / carmichael v = k.totient / carmichael k :=
    congrArg (fun x => x.2.1) he
  refine ⟨hs,?_,congrArg (fun x => x.2.2.1) he⟩
  change v.totient = k.totient
  exact (Nat.mul_div_cancel' (carmichael_dvd_totient v)).symm.trans
    ((congrArg₂ (· * ·) hl ht).trans (Nat.mul_div_cancel' (carmichael_dvd_totient k)))
#print axioms cohort_upper
end OMA.A277312
