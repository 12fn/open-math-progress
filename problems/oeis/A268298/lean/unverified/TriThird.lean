import TriPair
open Finset OMA.S_oeis_a268298
namespace A268298


lemma tri_third {α : Type*} [DecidableEq α] {S : Finset α} {w : α → ℤ} {i j : α}
    (hi : i ∈ S) (hj : j ∈ S) (hij : i≠j)
    (he : ∑ z ∈ S,w z=0) (hne : w i+w j≠0) :
    ∃ k ∈ S, k≠i ∧ k≠j ∧ |w i+w j| ≤ S.card*|w k| := by
  let T := (S.erase i).erase j
  have hj' := mem_erase.mpr ⟨Ne.symm hij,hj⟩
  rw [← sum_erase_add _ _ hi,← sum_erase_add _ _ hj'] at he
  have hh : ∑ z ∈ T,w z=-(w i+w j) := by unfold T;omega
  have ht : T.Nonempty := by
    by_contra! h
    rw [h,sum_empty] at hh
    omega
  obtain ⟨k,hk,hm⟩ := T.exists_max_image (fun z => |w z|) ht
  obtain ⟨hkj,hk'⟩ := mem_erase.mp hk
  obtain ⟨hki,hk''⟩ := mem_erase.mp hk'
  refine ⟨k,hk'',hki,hkj,?_⟩
  have ht' := abs_sum_le_sum_abs w T
  rw [hh,abs_neg] at ht'
  refine ht'.trans ((sum_le_sum hm).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  gcongr
  exact (Subset.trans (erase_subset j _) (erase_subset i S))

def magThird (P a b c : ℕ) : Prop :=
  0 < c ∧ c≠a ∧ c≠b ∧ c ∣ P ∧ c<P/c ∧
    mag P a ≤ (2*P)^(37*(b-a)+1) * mag P c

lemma tri_mag {P a b c : ℕ} {v w u : ℤ} (hp : 0 < P) (h : magClose P a b) (hd : b ≤ 2*a)
    (hv : mag P a ≤ P^2 ∨ (mag P a:ℤ) ∣ v)
    (hw : mag P b ≤ P^2 ∨ (mag P b:ℤ) ∣ w) (hne : v+w≠0)
    (h1 : |v+w| ≤ P*|u|) (h2 : |u| ≤ 2*mag P c) :
    mag P a ≤ (2*P)^(37*(b-a)+1)*mag P c := by
  have hh := mag_pair_lower hp h hd hv hw hne
  have hr := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have ht := hh.trans (mul_le_mul_of_nonneg_left hr (by positivity))
  rw [pow_succ,mul_assoc,mul_assoc,show 2*(P*mag P c)=P*(2*mag P c) by ring]
  exact_mod_cast ht

