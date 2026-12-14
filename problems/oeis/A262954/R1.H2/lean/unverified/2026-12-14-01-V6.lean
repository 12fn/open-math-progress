import V5
open OMA.S_oeis_a262954
namespace A262954.Shorten
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open Moments (seen)
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b X Y Z M N U V d s t L : ℕ} {S T : Finset ℕ}

theorem pass (hy : Ready Y r) (hr : r ≤ U) (hu : U < V) (hv : V ≤ U^2) (hv' : V ≤ r^23)
    (hs : 32*r^2 ≤ (sift n p U S).card) (hf : ¬Excess n p r S) :
    (sift n p U S).card ≤ 5*(sift n p V S).card := by
  have hh := lt_of_not_ge fun h => hf ⟨U,V,hr,hu,hv,hv',hs,h⟩
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at hh
  rw [← mul_sum] at hh
  have hb := mul_le_mul_of_nonneg_left (band_budget hy hr hv p)
    (Nat.cast_nonneg (α:=ℝ) (sift n p U S).card)
  have he : ((sift n p U S).card:ℝ) ≤ 5*(sift n p V S).card := by
    linarith only [removed n p U V S,hh,hb]
  exact_mod_cast he

theorem bands (hy : Ready Y r) (hr : 1 < r)
    (hs : 100000*r^2 ≤ (sift n p r S).card) (hf : ¬Excess n p r S) :
    (sift n p r S).card ≤ 3125*(sift n p (r^23) S).card := by
  have ha (i j : ℕ) (hi : 0 < i) (hj : i < j) (hij : j ≤ i*2) (hj' : j ≤ 23)
      (ht : 32*r^2 ≤ (sift n p (r^i) S).card) :=
    pass hy (Nat.le_self_pow hi.ne' _) (Nat.pow_lt_pow_right hr hj)
      ((Nat.pow_le_pow_right hy.pos hij).trans_eq (pow_mul _ _ _))
      (Nat.pow_le_pow_right hy.pos hj') ht hf
  have h₁ := ha 1 2 (by decide) (by decide) (by decide) (by decide) (by rw [pow_one];omega)
  rw [pow_one] at h₁
  have h₂ := ha 2 4 (by decide) (by decide) (by decide) (by decide) (by omega)
  have h₃ := ha 4 8 (by decide) (by decide) (by decide) (by decide) (by omega)
  have h₄ := ha 8 16 (by decide) (by decide) (by decide) (by decide) (by omega)
  have h₅ := ha 16 23 (by decide) (by decide) (by decide) (by decide) (by omega)
  omega

theorem Strip.force (g : Strip n r p a m) (hw : (2*r^12)^4 ≤ n)
    (hm : 8*n+1 ≤ r^49) (hy : Ready Y r) (hr : 1 < r) (hf : ¬GoalAt n) :
    Excess n p r (line a m (r^3)) := by
  by_contra he
  have h₀ := g.initial hw hy
  have h₁ := bands hy hr h₀ he
  obtain ⟨T,ht,hc,hh⟩ := misses_subset (sift n p (r^23) (line a m (r^3))) hf
  have hp : 0 < r^2 := pow_pos hy.pos _
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨hu,hv⟩ := mem_filter.mp (ht hi)
  exact hh i hi (g.success hw hm hu hv)

#print axioms Strip.force

end
end A262954.Shorten
