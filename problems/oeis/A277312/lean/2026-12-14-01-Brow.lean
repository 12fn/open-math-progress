import Btrim
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Filter Real ArithmeticFunction

def rowK (X V m g : ℕ) : Finset ℕ :=
  (exactInputs (X/(m*g)+1) V g (g*m-carmichael m) m (carmichael m)).image
    fun t => m*(g*t+1)

def anyK (X V : ℕ) (A : Finset ℕ) :=
  A.biUnion fun m => (divs X m).biUnion (rowK X V m)

lemma rowK_mem {p k X V : ℕ} (hV : 2 ≤ V) (hp : p.Prime) (hpV : V < p)
    (hpk : p < k) (hX : k ≤ X) (hs : Squarefree k)
    (he : k - carmichael k = p) (hn : ¬ k.Prime)
    (hqex : ∃ q ∈ k.primeFactors, V^1000 < q) :
    ∃ m ∈ Icc 3 (X / V^1000), Squarefree m ∧
      ∃ q, q.Prime ∧ k=m*q ∧ q = k.primeFactors.sup id ∧ ∃ g ∈ divs X m, g = Nat.gcd (carmichael m) (q-1) ∧
        2 ∣ g ∧ k ∈ rowK X V m g := by
  obtain ⟨m,hm,hms,q,hq,hk,hmax,g,hg,hgd,hvq,t,ht,ht',hpt⟩ :=
    row_data hV hp hpV hpk hX hs he hn hqex
  have h2 : 2 ∣ g := by
    rw [hgd]
    exact Nat.dvd_gcd (lam_even (mem_Icc.mp hm).1)
      (by have := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega)); omega)
  refine ⟨m,hm,hms,q,hq,hk,hmax,g,hg,hgd,h2,mem_image.mpr
    ⟨t,mem_filter.mpr ⟨ht,?_⟩,by rw [ht',hk]⟩⟩
  rw [ht',hpt,show g*t=q-1 by omega]
  exact ⟨hgd.symm,hvq,hq,hpV,hp⟩

lemma rowK_card {X V m g : ℕ} (hm : 2 < m) (hd : g ∈ divs X m) :
    (rowK X V m g).card ≤ (row X V m g).card := by
  let b := g*m - carmichael m
  let S := exactInputs (X/(m*g)+1) V g b m (carmichael m)
  have hb : 0 < b := by
    have hg := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
    have := Nat.le_mul_of_pos_left m hg
    have := lam_lt (show 1 < m by omega)
    unfold b; omega
  have hi : Set.InjOn (fun t => b*t+m) (S : Set ℕ) :=
    fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hb (Nat.add_right_cancel he)
  refine card_image_le.trans ((card_image_of_injOn hi).symm.le.trans (card_le_card ?_))
  intro p hp
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
  obtain ⟨hrt,_,hvq,hq,hvp,hp⟩ := mem_filter.mp ht
  exact mem_image.mpr ⟨t,mem_filter.mpr ⟨hrt,(coprime_big hq hvq).mul_right
    (coprime_big hp hvp)⟩,rfl⟩

#print axioms rowK_mem
#print axioms rowK_card
