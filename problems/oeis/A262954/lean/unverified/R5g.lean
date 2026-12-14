import R5f
open OMA.S_oeis_a262954
namespace A262954
namespace LiveSum
open Finset Sift SplitSieve
open Straight hiding pool scale
open RedLog (mu pool mem_pool pool_sub factors negRate rate)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M D : ℕ} {A B S T d e : Finset ℕ}
open Moments (ordered initials initials_mem separate)
variable {R : Finset (Finset ℕ)} {L : ℝ}
open RedLog (Ready size span bottom size_ge good_range)

def batch (n j : ℕ) := live n (size j) (span j)

theorem plentiful (hj : Ready j) (g : RedLog.Range n (size j) (span j) 17) :
    (span j:ℝ) ≤ 20*(batch n j).card*(j:ℝ)^2 := by
  have hh := live_high n (by have := hj.fine.1; omega) hj.large g.length
  have hu := hh.trans (mul_le_mul_of_nonneg_left hj.mass (Nat.cast_nonneg _))
  change (0.09:ℝ)*span j ≤ (batch n j).card*(j:ℝ)^2 at hu
  linarith only [hu,Nat.cast_nonneg (α:=ℝ) (span j)]

theorem cube_le (hj : Ready j) : j^3 ≤ size j :=
  le_trans (Nat.pow_le_pow_right (by have := hj.big; omega) (by decide : 3 ≤ 17)) hj.pow

theorem batch_count (hj : Ready j) (g : RedLog.Range n (size j) (span j) 17) :
    (j:ℝ) ≤ 20*(batch n j).card := by
  have hp : 0 < j := by have := hj.big; omega
  have he : (j:ℝ)^3 ≤ span j := by
    exact_mod_cast (cube_le hj).trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (j:ℝ)^2)
  rw [← pow_succ']
  exact he.trans (plentiful hj g)

structure Prepared (j : ℕ) : Prop extends Ready j where
  floor : 40 ≤ (j:ℝ) * RedCut.floorWeight 17
  absorb : 17*2^17*6*20 ≤ (j:ℝ) * saving 17

theorem eventually_prepared : ∃ J, ∀ j ≥ J, Prepared j := by
  obtain ⟨N,hN⟩ := RedLog.ready_eventually
  have ha := RedCut.floor_pos (by decide : 0 < 17)
  have hb := saving_pos (by decide : 0 < 17)
  obtain ⟨X,hX⟩ := exists_nat_ge (40/RedCut.floorWeight 17)
  obtain ⟨Y,hY⟩ := exists_nat_ge (17*2^17*6*20/saving 17)
  refine ⟨N+X+Y,fun j hj => ⟨hN _ (by omega),?_,?_⟩⟩
  · exact (div_le_iff₀ ha).mp (hX.trans (by exact_mod_cast (show X ≤ j by omega)))
  · exact (div_le_iff₀ hb).mp (hY.trans (by exact_mod_cast (show Y ≤ j by omega)))

theorem ready (hj : Prepared j) (g : RedLog.Range n (size j) (span j) 17) :
    Setup n (span j) (size j) 17 := by
  refine ⟨g.fits,g.pos,g.fine,g.upper,?_⟩
  have he := mul_le_mul_of_nonneg_right (batch_count hj.toReady g)
    (RedCut.floor_pos (by decide : 0 < 17)).le
  unfold batch at he
  linarith only [hj.floor,he]


theorem negligible (hj : Prepared j) (g : RedLog.Range n (size j) (span j) 17) :
    singularBound (size j) (span j) 17 ≤ (batch n j).card * saving 17 := by
  have hz : 0 < size j := by have := hj.fine.1; omega
  rw [singularBound,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (17:ℝ)*(2^17 * (6*(20*(batch n j).card*(j:ℝ)^2))) := by
      push_cast
      gcongr
      exact plentiful hj.toReady g
    _ = (17*2^17*6*20:ℝ)*((batch n j).card*(j:ℝ)^2) := by ring
    _ ≤ ((j:ℝ)*saving 17)*((batch n j).card*(j:ℝ)^2) :=
      mul_le_mul_of_nonneg_right hj.absorb (by positivity)
    _ = (batch n j).card * saving 17 * (j:ℝ)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast cube_le hj.toReady)
        (mul_nonneg (Nat.cast_nonneg _) (saving_pos (by decide : 0 < 17)).le)

def Result (n j : ℕ) := ∀ S, RedCut.Covers n (size j) S →
  ∀ X, 0 < X → X ≤ 8*n+1 → (8*n+1)/(size j+1) ≤ X →
  ∃ k ∈ Icc 1 17, ∃ B ⊆ S, ∃ m < k, m+1+B.card=k ∧
    (batch n j).card * saving 17 ≤
      (-1:ℝ)^k * ∑ p ∈ good n (heads S B), column n (X/modulus B) m p
        (heads S B) (batch n j)

theorem forced (hj : Prepared j) (g : RedLog.Range n (size j) (span j) 17)
    (hf : ¬GoalAt n) : Result n j := by
  have hz : 3 ≤ size j := le_trans (by have := hj.big; omega) (size_ge j)
  exact fun S hs X hx hu he => regular_gap (ready hj g) hz
    (Nat.le_self_pow (by decide) _) (negligible hj g) hs hx hu he hf

theorem large_forced :
    ∃ J, ∀ n ≥ bottom J, ¬GoalAt n →
      ∃ j ≥ J, bottom j ≤ n ∧ n < bottom (j+1) ∧ Prepared j ∧ Result n j := by
  obtain ⟨J,hJ⟩ := eventually_prepared
  refine ⟨J,fun n hn hf => ?_⟩
  obtain ⟨j,hj,hl,hu⟩ := greedy_step bottom RedLog.bottom_ge hn
  exact ⟨j,hj,hl,hu,hJ j hj,forced (hJ j hj)
    (good_range (hJ j hj).toReady hl hu) hf⟩

end
end LiveSum


end A262954
