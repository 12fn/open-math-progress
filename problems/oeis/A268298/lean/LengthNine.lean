import CrossNine
open Finset OMA.S_oeis_a268298
namespace A268298

lemma factor_lengths {M A B x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x*y=M)
    (h : ∀ q : ℕ, q.Prime → q ∣ M → A ≤ q ∧ q ≤ B) :
    x.primeFactorsList.length+y.primeFactorsList.length=M.primeFactorsList.length ∧
    A^x.primeFactorsList.length ≤ x ∧ x ≤ B^x.primeFactorsList.length ∧
    A^y.primeFactorsList.length ≤ y ∧ y ≤ B^y.primeFactorsList.length := by
  have hv {z : ℕ} (hz : 0 < z) (hd : z ∣ M) :
      A^z.primeFactorsList.length ≤ z ∧ z ≤ B^z.primeFactorsList.length := by
    have hh := list_product_bounds z.primeFactorsList (fun q hq =>
      h q (Nat.prime_of_mem_primeFactorsList hq) ((Nat.dvd_of_mem_primeFactorsList hq).trans hd))
    rwa [Nat.prod_primeFactorsList hz.ne'] at hh
  have hu := (Nat.perm_primeFactorsList_mul hx.ne' hy.ne').length_eq
  rw [hxy,List.length_append] at hu
  exact ⟨hu.symm,(hv hx ⟨y,hxy.symm⟩).1,(hv hx ⟨y,hxy.symm⟩).2,
    hv hy ⟨x,hxy.symm.trans (mul_comm _ _)⟩⟩

lemma length_spacing {A B s i j : ℕ} (hA : 0 < A) (hB : A ≤ B)
    (hg : 9*B^s ≤ A^(s+1)) (hi : i ≤ s) (hj : i < j) : 9*B^i ≤ A^j := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [pow_add,← mul_assoc,show i+v+1=i+1+v by omega,pow_add A] at hg
  apply le_trans _ (Nat.pow_le_pow_right hA (by omega : i+1 ≤ j))
  exact (Nat.mul_le_mul_right_iff (by positivity : 0 < A^v)).mp
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB v)).trans hg)

lemma close_lengths {A B s i j u v x y z w : ℕ} (hA : 0 < A) (hB : A ≤ B)
    (hg : 9*B^s ≤ A^(s+1)) (hn : i+j ≤ 2*s+2) (hn' : i+j=u+v)
    (hx : A^i ≤ x) (hx' : x ≤ B^i) (hy : A^j ≤ y) (hy' : y ≤ B^j)
    (hz : A^u ≤ z) (hz' : z ≤ B^u) (hw : A^v ≤ w) (hw' : w ≤ B^v)
    (hxz : x < 9*z) (hzx : z < 9*x) (hyw : y < 9*w) (hwy : w < 9*y) : i=u := by
  by_contra hn''
  rcases lt_or_gt_of_ne hn'' with h|h
  · by_cases hl : i ≤ s
    · have := length_spacing hA hB hg hl h;omega
    have := length_spacing hA hB hg (by omega : v ≤ s) (by omega : v < j);omega
  by_cases hl : u ≤ s
  · have := length_spacing hA hB hg hl h;omega
  have := length_spacing hA hB hg (by omega : j ≤ s) (by omega : j < v);omega
