import CurveMono

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

theorem pull_min {F G : ℕ → ℝ} (hd : D<Y) (hy : Y<X)
    (hc : ∀ i, D< i → i≤Y → F i=t) (ha : ∀ i, Y≤ i → i<X → F (i+1)≤F i)
    (he : F X=0) :
    ∃ s, Y≤ s ∧ s<X ∧
      t*(∑ d∈Ioc D s,G d) ≤ ∑ d∈Ioc D X,F d*G d := by
  obtain ⟨s,hs,hm⟩ := exists_min_image (Ico Y X) (fun s => ∑ d∈Ioc D s,G d)
    (nonempty_Ico.mpr hy)
  have hh (i : ℕ) (hi : Y≤ i) (hx : i≤X) :
      F i*(∑ d∈Ioc D i,G d)+(t-F i)*(∑ d∈Ioc D s,G d) ≤
        ∑ d∈Ioc D i,F d*G d := by
    induction i,hi using Nat.le_induction with
    | base =>
      rw [hc Y hd le_rfl,sub_self,zero_mul,add_zero,mul_sum]
      apply sum_le_sum
      intro i hi
      rw [hc i (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2]
    | succ i hi ih =>
      have hw := mul_le_mul_of_nonneg_left (hm i (mem_Ico.mpr ⟨hi,hx⟩))
        (sub_nonneg.mpr (ha i hi hx))
      rw [sum_Ioc_succ_top (hd.le.trans hi),sum_Ioc_succ_top (hd.le.trans hi)]
      linarith only [hw,ih (by omega)]
  refine ⟨s,(mem_Ico.mp hs).1,(mem_Ico.mp hs).2,?_⟩
  simpa only [he,zero_mul,sub_zero,zero_add] using hh X hy.le le_rfl

def plain (n b L D s : ℕ) :=
    ∑ d∈Ioc D s with d.Coprime (8*n+1), signOdd d*driftAt n b L d

theorem Ladder.pull (w : Ladder X A B Y) (hd : D<Y) (hy : Y<X) (n b L : ℕ) :
    ∃ s, Y≤ s ∧ s<X ∧ incline X A B * plain n b L D s ≤ far n b L X A B Y D := by
  let G (d : ℕ) := if d.Coprime (8*n+1) then signOdd d*driftAt n b L d else 0
  obtain ⟨s,hs,hx,h⟩ := pull_min (F:=bend X A B Y) (G:=G) hd hy
    (fun _ hi he => w.flat (by omega) he)
    (fun i hi _ => w.antitone (w.pos.trans_le hi) (Nat.le_succ i)) (w.bend_zero le_rfl)
  refine ⟨s,hs,hx,?_⟩
  rw [plain,sum_filter,far,sum_filter]
  apply h.trans_eq
  apply sum_congr rfl
  intro d _
  dsimp [G,brick]
  split <;> ring

end
end A262954.LogMean

