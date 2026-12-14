import SixUp
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Density
open ZeroSpacing.Trio (Code stamp moduli low letters distance_cat timely_part timely_after
  first_cut near_cut no_r nearby incoming)
variable {A S : Finset ℕ} {b n p r x y c t z v m d u : ℕ} {l w : List ℕ}

def powers (A : Finset ℕ) (m : ℕ) :=
  insert 1 ((A ×ˢ range (m+1)).image fun e => e.1^e.2)

def pairs (A : Finset ℕ) (m : ℕ) :=
  (powers A m ×ˢ powers A m).image fun e => e.1 * e.2

theorem pairs_card (A : Finset ℕ) (m : ℕ) :
    (pairs A m).card ≤ (1+A.card*(m+1))^2 := by
  have hh : (powers A m).card ≤ 1+A.card*(m+1) := by
    apply (card_insert_le _ _).trans
    apply (Nat.add_le_add_right card_image_le 1).trans
    rw [card_product,card_range,add_comm]
  apply card_image_le.trans
  rw [card_product,sq]
  exact Nat.mul_le_mul hh hh

theorem pair_product (hx : x ∈ powers A m) (hy : y ∈ powers A m) :
    x*y ∈ pairs A m :=
  mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

theorem own_power (hp : p ∈ A) (hi : v ≤ m) : p^v ∈ powers A m :=
  mem_insert_of_mem (mem_image.mpr ⟨(p,v),mem_product.mpr ⟨hp,mem_range.mpr (Nat.lt_succ_of_le hi)⟩,rfl⟩)


theorem single_power (hp : p ∈ A) (hi : v ≤ m) : p^v ∈ pairs A m := by
  simpa using pair_product (own_power hp hi) (show 1 ∈ powers A m from mem_insert_self _ _)

theorem cover (hx : 1 < x) (hs : usesPrimes S x) (ha : S ⊆ A)
    (hc : S.card ≤ 2) (ht : t ≤ 2^m) :
    ∃ d ∈ pairs A m, d ∣ x ∧ min x t ≤ d := by
  have hf : x.primeFactors ⊆ S := fun p hp =>
    hs p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have hu := hf.trans ha
  by_cases hh : ∃ p ∈ x.primeFactors, m ≤ x.factorization p
  · obtain ⟨p,hp,hv⟩ := hh
    exact ⟨_,single_power (hu hp) (le_refl m),
      (pow_dvd_pow _ hv).trans (Nat.ordProj_dvd _ _),
      (min_le_right _ _).trans (ht.trans
        (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _))⟩
  push Not at hh
  refine ⟨x,?_,dvd_refl _,min_le_left _ _⟩
  have he := Nat.factorization_prod_pow_eq_self (show x ≠ 0 by omega)
  rw [Finsupp.prod,Nat.support_factorization] at he
  have hl := (card_le_card hf).trans hc
  have hn : x.primeFactors.Nonempty := ⟨x.minFac,Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime hx.ne',Nat.minFac_dvd _,by omega⟩⟩
  have hv := card_pos.mpr hn
  rcases (show x.primeFactors.card=1 ∨ x.primeFactors.card=2 by omega) with h|h
  · obtain ⟨p,hp⟩ := card_eq_one.mp h
    have h₁ : p ∈ x.primeFactors := by simp [hp]
    rw [hp,prod_singleton] at he
    exact he ▸ single_power (hu h₁) (hh p h₁).le
  obtain ⟨p,q,hpq,h⟩ := card_eq_two.mp h
  have h₁ : p ∈ x.primeFactors := by simp [h]
  have h₂ : q ∈ x.primeFactors := by simp [h]
  rw [h,prod_pair hpq] at he
  exact he ▸ pair_product (own_power (hu h₁) (hh p h₁).le) (own_power (hu h₂) (hh q h₂).le)
end ZeroSpacing.Density

