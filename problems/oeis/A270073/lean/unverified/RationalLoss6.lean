import RationalMove6
namespace FourSquareRefinement.RationalSum
open Finset Moment Weight Transfer
variable {p q N M U V L i j : ℕ} {P : Finset ℕ}

structure Supply (P : Finset ℕ) (M U : ℕ) : Prop where
  prime : ∀ q∈P, Nat.Prime q
  lower : ∀ q∈P, M<q
  upper : ∀ q∈P, q≤U

lemma loss (h : Supply P M U) (hs : N≤M^2) :
    (pairs P N \ good P N).card≤N := by
  let T := pairs P N \ good P N
  have he (z : ℕ × ℕ) (hz : z∈T) : z.1∈Icc 1 N ∧ z.2∈P ∧ z.2 ∣ z.1 := by
    obtain ⟨hh,ht⟩ := mem_sdiff.mp hz
    have hu := mem_product.mp hh
    exact ⟨hu.1,hu.2,of_not_not (fun he => ht (mem_filter.mpr ⟨hh,he⟩))⟩
  have hi : Set.InjOn (fun z : ℕ × ℕ => z.1) T := by
    rintro ⟨i,q⟩ hz ⟨j,r⟩ hw (e : i=j)
    subst j
    obtain ⟨ht,hq,hu⟩ := he _ hz
    obtain ⟨_,hr,hv⟩ := he _ hw
    obtain ⟨hp,hb⟩ := mem_Icc.mp ht
    change q∈P at hq
    change r∈P at hr
    suffices q=r by simp [this]
    by_contra ho
    have hd : q*r ∣ i := ((Nat.coprime_primes (h.prime q hq) (h.prime r hr)).mpr ho).mul_dvd_of_dvd_of_dvd hu hv
    have hl : M^2<q*r := by rw [sq];exact Nat.mul_lt_mul_of_lt_of_lt (h.lower _ hq) (h.lower _ hr)
    exact hl.not_ge ((Nat.le_of_dvd hp hd).trans (hb.trans hs))
  simpa using card_le_card_of_injOn Prod.fst (s:=T) (t:=Icc 1 N) (fun z hz => (he z hz).1) hi

lemma trim (h : Supply P M U) (hs : N≤M^2)
    {a : ℕ × ℕ → ℝ} (ha : ∀ z, |a z|≤V) :
    |∑ z∈pairs P N,a z|≤(∑ z∈good P N,|a z|)+(N:ℝ)*V := by
  have hh : good P N⊆pairs P N := filter_subset _ _
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← sum_sdiff hh,add_comm]
  apply add_le_add le_rfl
  apply (sum_le_card_nsmul _ _ (V:ℝ) (fun z _ => ha z)).trans
  rw [nsmul_eq_mul]
  have := loss h hs
  gcongr

end FourSquareRefinement.RationalSum
