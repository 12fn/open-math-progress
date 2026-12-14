import Geometric7
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
open BoxSum

def centered (c n : ℕ) (u : ℝ) (d : ℕ) :=
  (if d%2=1 ∧ ¬7∣d then coeff c n d else 0) - if d=1 then u else 0

theorem center_eq (h : 0<X) (w : ℕ → ℝ) (c n : ℕ) (u : ℝ) :
    BoxSum.block (fun d => w d * centered c n u d) 0 X =
      primeSum c n X w - u*w 1 := by
  have h₁ : 1 ∈ Ioc 0 X := mem_Ioc.mpr ⟨by omega,h⟩
  have he : (Ioc 0 X).filter (fun d => d%2=1 ∧ ¬7∣d) = reducedSet X := by
    ext d;rw [mem_filter,mem_Ioc,reduced_mem];tauto
  unfold centered BoxSum.block
  simp only [mul_sub,mul_ite,mul_zero,sum_sub_distrib,← sum_filter,he]
  have h₂ : (Ioc 0 X).filter (fun d => d=1) = {1} := by ext d;simp;grind
  rw [h₂,sum_singleton,mul_comm _ u,primeSum]
  congr 1
  exact sum_congr rfl fun d _ => mul_comm ..

def near (c n Y X : ℕ) (u ε : ℝ) :=
  ∀ i, Y≤ i → i≤X → |primeSum c n i (fun _ => 1) - u| ≤ ε

theorem compare (hy : 0<Y) (hx : Y≤X) (h : near c n Y X u ε) (w : ℕ → ℝ)
    (hf : ∀ i, 0< i → i≤Y → w i = w Y) (hw : ∀ i, 0≤w i) (ha : Antitone w) :
    |primeSum c n X w - u*w 1| ≤ w 1*ε := by
  have hb (i) (hi : Y≤ i) (ht : i≤X) : |BoxSum.block (centered c n u) 0 i| ≤ ε := by
    have hh := center_eq (hy.trans_le hi) (fun _ => 1) c n u
    simp only [one_mul,mul_one] at hh
    rw [hh];exact h i hi ht
  rw [← center_eq (hy.trans_le hx),hf 1 (by decide) hy]
  exact flat_abel hy hx hf hb (fun i _ _ => hw i) (fun i _ _ => ha (Nat.le_succ i))

end
end A262954.Wide
