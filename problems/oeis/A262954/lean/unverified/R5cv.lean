import R5cu
open OMA.S_oeis_a262954
namespace A262954
namespace LastPair
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate factors)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V s t L : ℕ} {S T d e : Finset ℕ}
variable {x y z u v : ℝ}
open Moments (seen)
open Rows5 (chain)
set_option exponentiation.threshold 4096

open Progressions (initial reach Can)
open Formula (Fence OK poly keep)
open Straight (w)
open Covariance (aggregate dev sign)
variable {G : Finset (Finset ℕ)} {A : ℝ} {b₀ : ℕ → ℝ}

variable {E : Finset (Finset ℕ)} {h : Bool} {f : ℕ → ℝ}

open DivSum
def testSet (R : ℕ) := (range ((sf R).sqrt+1)).filter fun d => Simple d ∧ d ∣ sf R

theorem test_exact (hw : (2*H)^4 ≤ n) (hi : i < H) :
    (∃ y, P n (point n i) y) ↔ testSet (Sift.residual n i) = ∅ := by
  constructor
  · rintro ⟨y,hy⟩
    apply eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨_,hs,hd⟩ := mem_filter.mp ha
    obtain ⟨k,he,hb⟩ := sf_spec (res_pos n i)
    exact (no_seven_iff (squarefree_residue he).2).mpr (allowed_of_pair hy he hb)
      a hd (simple_mod hs)
  intro h
  by_contra hf
  obtain ⟨a,b,ha,_,_,hl,hd⟩ := (coupled_iff hw hi).mp hf
  have hp : 0 < sf (Sift.residual n i) :=
    Nat.pos_of_dvd_of_pos (sf_dvd (res_pos n i)) (res_pos n i)
  have hh : a*a ≤ sf (Sift.residual n i) := by
    exact (Nat.mul_le_mul_left a hl).trans (Nat.le_of_dvd hp hd)
  have hx : a ∈ testSet (Sift.residual n i) := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr hh)),ha,(dvd_mul_right a b).trans hd⟩
  simp [h] at hx

theorem test_goal (hw : (2*H)^4 ≤ n)
    (hh : 2 ≤ ((range H).filter fun i => testSet (Sift.residual n i) = ∅).card) : GoalAt n := by
  by_contra hf
  obtain ⟨T,ht,hl,ha⟩ := misses_subset
    ((range H).filter fun i => testSet (Sift.residual n i) = ∅) hf
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨hi',he⟩ := mem_filter.mp (ht hi)
  exact ha i hi ((test_exact hw (mem_range.mp hi')).mpr he)

end
end LastPair


end A262954
