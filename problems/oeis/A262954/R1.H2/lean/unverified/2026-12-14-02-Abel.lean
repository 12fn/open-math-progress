import FinishBound
namespace A262954.BoxSum
open Finset DivSum Local Arc
open scoped Classical
noncomputable section
variable {n x d v H L X Y T R U a b : ℕ} {c B : ℝ} {f g : ℕ → ℝ}

def block (f : ℕ → ℝ) (a b : ℕ) := ∑ d ∈ Ioc a b, f d

theorem block_step (f : ℕ → ℝ) (h : a ≤ b) :
    block f a (b+1) = block f a b + f (b+1) := by
  rw [block,block,show Ioc a (b+1)=insert (b+1) (Ioc a b) by ext; simp;omega,
    sum_insert (by simp),add_comm]

theorem block_split (f : ℕ → ℝ) (ha : a ≤ b) (hb : b ≤ d) :
    block f a d = block f a b + block f b d := by
  unfold block
  have hd : Disjoint (Ioc a b) (Ioc b d) := disjoint_left.mpr fun i h k =>
    (mem_Ioc.mp k).1.not_ge (mem_Ioc.mp h).2
  rw [← sum_union hd,show Ioc a b ∪ Ioc b d=Ioc a d by ext; simp; omega]

theorem abel (h : a< b) (hn : 0 ≤ B)
    (hb : ∀ i, a < i → i ≤ b → |block f a i| ≤ B)
    (hg : ∀ i, a< i → i≤b → 0 ≤ g i)
    (ha : ∀ i, a< i → i< b → g (i+1) ≤ g i) :
    |block (fun d => g d * f d) a b| ≤ g (a+1)*B := by
  let F := block f a
  have he (i) (h₁ : a< i) (h₂ : i≤b) :
      |block (fun d => g d*f d) a i - g i * F i| ≤ (g (a+1)-g i)*B := by
    induction i,h₁ using Nat.le_induction with
    | base =>
      rw [block_step _ le_rfl,show F (a+1)=_ from block_step f le_rfl]
      simp [block]
    | succ i hi ih =>
      have ht := ha i hi h₂
      specialize ih (by omega)
      have hh := mul_le_mul_of_nonneg_left (hb i hi (by omega)) (sub_nonneg.mpr ht)
      have hc := abs_add_le (block (fun d => g d*f d) a i - g i * F i)
        ((g i-g (i+1))*F i)
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht)] at hc
      rw [block_step _ (by omega),show F (i+1)=F i+f (i+1) from block_step f (by omega),
        show block (fun d => g d*f d) a i + g (i+1)*f (i+1)-g (i+1)*(F i+f (i+1)) =
          block (fun d => g d*f d) a i - g i * F i + (g i-g (i+1))*F i by ring]
      exact hc.trans ((add_le_add ih hh).trans_eq (by ring))
  have hu := abs_sub_abs_le_abs_sub (block (fun d => g d*f d) a b) (g b*F b)
  have hh := mul_le_mul_of_nonneg_left (hb b h le_rfl) (hg b h le_rfl)
  rw [abs_mul,abs_of_nonneg (hg b h le_rfl)] at hu
  unfold F at *
  linarith only [hu,he b h le_rfl,hh]
end
end A262954.BoxSum
