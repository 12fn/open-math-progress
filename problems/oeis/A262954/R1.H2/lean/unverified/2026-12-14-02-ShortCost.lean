import SmallBend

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

open Taper (Choice)
open MainWeight (root)

def far (n b L X A B Y D : ℕ) :=
    ∑ d∈Ioc D X with d.Coprime (8*n+1), brick n b L X A B Y d

theorem far_diff (e : Choice n Z k) (w : Ladder X A B Y) (hx : X≤8*n+1)
    (b L D : ℕ) :
    |cleanError n b L X A B Y - far n b L X A B Y D| ≤ D*(2*(Z:ℝ)^5) := by
  let S := (Icc 1 X).filter (fun d => d.Coprime (8*n+1))
  let T := S.filter fun d => d≤D
  have ht : T ⊆ Icc 1 D := fun d hd =>
    mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1,(mem_filter.mp hd).2⟩
  have hs : T.card ≤ D := (card_le_card ht).trans (by simp)
  have hh : S.filter (fun d => ¬d≤D) = (Ioc D X).filter (fun d => d.Coprime (8*n+1)) := by
    ext d
    simp only [S,mem_filter,mem_Icc,mem_Ioc]
    omega
  have he : cleanError n b L X A B Y - far n b L X A B Y D =
      ∑ d∈T, brick n b L X A B Y d := by
    rw [far,← hh,sub_eq_iff_eq_add]
    exact (sum_filter_add_sum_filter_not S _ _).symm
  rw [he]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _d∈T, 2*(Z:ℝ)^5)
  · apply sum_le_sum
    intro d hd
    have h := mem_filter.mp (mem_filter.mp hd).1
    exact brick_cost e w hx h.1 h.2 b L
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)

theorem short_small (e : Choice n Z k) (hk : 13≤k) (b : ℕ) :
    (↑(Z^(k-6):ℕ):ℝ)*(2*(Z:ℝ)^5) ≤ cleanCount n b (Z^(k+1))/2 := by
  have hz := e.pos
  have hh := clean_lower e hk b
  rw [Nat.cast_pow,le_div_iff₀ (by norm_num)]
  apply le_of_mul_le_mul_left _ (by positivity : 0<2*(Z:ℝ))
  apply le_trans _ hh
  rw [show 2*(Z:ℝ)*(Z^(k-6)*(2*Z^5)*2)=8*Z^(k-6+6) by ring,
    show k-6+6=k by omega,pow_succ']
  have hv : (8:ℝ)≤Z := by exact_mod_cast (show 8≤Z by have := e.lo;omega)
  exact mul_le_mul_of_nonneg_right hv (by positivity)

end
end A262954.LogMean

