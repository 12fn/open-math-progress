import Peel
namespace A262954.BoxSum
open Finset DivSum Local Arc
open scoped Classical
noncomputable section
variable {n x d v H L X Y T R U a b : ℕ} {c B : ℝ} {f g : ℕ → ℝ}


open Mesh Remaining
variable {J : Finset ℕ} {E : ℕ}

def cancellation (n E : ℕ) (J : Finset ℕ) : Prop :=
  ∀ L ≤ size n, ∀ X ≤ 5*scale n, |bare n L X J| ≤
    (size n:ℝ)/(128*E*har (5*scale n))

theorem large_count (hn : 40000000<n) (hj : J ⊆ Icc 1 Y)
    (hb : (1:ℚ) ≤ E * ∑ q ∈ J, Local.b n q) (hy : 1≤Y)
    (hs : 64*E*Y^2 ≤ size n) (hc : cancellation n E J) :
    2 ≤ OMA.S_oeis_a262954.a n := by
  by_contra! h
  obtain ⟨l,hl,i,hi,he⟩ := force_bare hn hj hb hy hs (by omega)
  exact he.not_ge (hc l hl i hi)

theorem first (hn : 40000000<n) (hc : cancellation n 1 {1}) :
    2 ≤ OMA.S_oeis_a262954.a n :=
  large_count (Y:=1) hn (by simp) (by simp) le_rfl (by simpa using size_min hn) hc

open Sift (cutoff cutoff_le)
theorem improve (j : ℕ) :
    ∃ J : Finset ℕ, Icc 1 (cutoff j) ⊆ J ∧ J ⊆ Icc 1 ((cutoff j)^65260) ∧
      ∀ n, 40000000<n → 64*2^(120*j+1)*((cutoff j)^65260)^2 ≤ size n →
        cancellation n (2^(120*j+1)) J → 2 ≤ OMA.S_oeis_a262954.a n := by
  obtain ⟨J,hj,ha,hb⟩ := short_positive j
  refine ⟨J,hj,ha,fun n hn hs hc => large_count hn ha ?_ ?_ hs hc⟩
  · exact_mod_cast hb n
  · exact Nat.one_le_pow _ _ (cutoff_le j).le

end
end A262954.BoxSum
