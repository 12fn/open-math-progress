import ConvBase

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

def box (X : ℕ) := Icc 1 X ×ˢ Icc 1 X

theorem factor_box (hn : n∈Icc 1 X) :
    n.divisorsAntidiagonal = (box X).filter fun z => z.1*z.2=n := by
  obtain ⟨h₀,h₁⟩ := mem_Icc.mp hn
  ext z
  rw [Nat.mem_divisorsAntidiagonal,mem_filter,box,mem_product,mem_Icc,mem_Icc]
  have he : z.1*z.2=n → ((1≤z.1 ∧ z.1≤X) ∧ (1≤z.2 ∧ z.2≤X)) := by
    intro h
    have hq : z.1∣n := h ▸ dvd_mul_right ..
    have hp : z.2∣n := h ▸ dvd_mul_left ..
    exact ⟨⟨Nat.pos_of_dvd_of_pos hq h₀,(Nat.le_of_dvd h₀ hq).trans h₁⟩,
      ⟨Nat.pos_of_dvd_of_pos hp h₀,(Nat.le_of_dvd h₀ hp).trans h₁⟩⟩
  exact ⟨fun h => ⟨he h.1,h.1⟩,fun h => ⟨h.2,by omega⟩⟩

theorem factor_slice (hd : d∈Icc 1 X) :
    (Icc 1 X).filter (fun e => d*e∈Icc 1 X) = Icc 1 (X/d) := by
  have h := (mem_Icc.mp hd).1
  ext i
  rw [mem_filter,mem_Icc,mem_Icc,mem_Icc,Nat.le_div_iff_mul_le h,mul_comm i d]
  have : i≤d*i := Nat.le_mul_of_pos_left i h
  omega

theorem conv_sum (f₁ f₂ : AF) (K : ℕ → ℝ) (X : ℕ) :
    ∑ n∈Icc 1 X,(f₁*f₂) n*K n =
    ∑ d∈Icc 1 X, ∑ e∈Icc 1 (X/d),f₁ d*f₂ e*K (d*e) := by
  let F (z : ℕ × ℕ) := f₁ z.1*f₂ z.2*K (z.1*z.2)
  have hh (n) (hn : n∈Icc 1 X) : (f₁*f₂) n*K n =
      ∑ z∈box X with z.1*z.2=n,F z := by
    rw [ArithmeticFunction.mul_apply,factor_box hn,sum_mul]
    exact sum_congr rfl fun z hz => by dsimp only [F];rw [(mem_filter.mp hz).2]
  rw [sum_congr rfl hh,sum_fiberwise_eq_sum_filter,box,sum_filter,sum_product]
  refine sum_congr rfl fun d hd => ?_
  rw [← factor_slice hd,sum_filter]

def tot (f : AF) (X : ℕ) := ∑ n∈Icc 1 X,f n
def avg (f : AF) (X : ℕ) := ∑ n∈Icc 1 X,f n/(n:ℝ)

theorem tot_conv (f₁ f₂ : AF) (X : ℕ) :
    tot (f₁*f₂) X = ∑ d∈Icc 1 X,f₁ d*tot f₂ (X/d) := by
  simpa only [tot,mul_one,mul_sum] using conv_sum f₁ f₂ (fun _ => 1) X

theorem avg_conv (f₁ f₂ : AF) (X : ℕ) :
    avg (f₁*f₂) X = ∑ d∈Icc 1 X,(f₁ d/d)*avg f₂ (X/d) := by
  unfold avg
  have hh := conv_sum f₁ f₂ (fun n => 1/(n:ℝ)) X
  simp only [mul_one_div] at hh
  rw [hh]
  apply sum_congr rfl
  intro d _
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by push_cast;ring

end
end A262954.LogMean

