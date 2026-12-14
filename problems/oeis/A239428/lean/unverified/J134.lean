import J133
namespace A239428.Boundary
open OMA.S_oeis_a239428 Finset Center Point Filter
open Triple (order)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r i p H N : ℕ} {U V : ℕ → ℝ} {c : ℝ}

def row (n b i : ℕ) := q (n-b-1-i)
def span (U : ℕ → ℝ) (b H : ℕ) := U (b+H)-U b
def residual (U : ℕ → ℝ) (b H i : ℕ) := i*span U b H - H*span U b i

def stress (U : ℕ → ℝ) (n b H : ℕ) :=
  ∑ i ∈ range H, (row n b i-row n b (i+1))*residual U b H (i+1)

theorem abel (s f : ℕ → ℝ) (h₀ : f 0 = 0) (h₁ : f H = 0) :
    (∑ i ∈ range H, (s i-s (i+1))*f (i+1)) =
    ∑ i ∈ range H, s i*(f (i+1)-f i) := by
  have he := sum_range_succ' (fun i => s i*f i) H
  rw [sum_range_succ,h₁,h₀,mul_zero,mul_zero,add_zero,add_zero] at he
  simp only [sub_mul,mul_sub,sum_sub_distrib,← he]

def mass (n b H : ℕ) := ∑ i ∈ range H, row n b i

def paired (U : ℕ → ℝ) (n b H : ℕ) :=
  ∑ i ∈ range H, row n b i * (U (b+i+1)-U (b+i))

theorem integrate (U : ℕ → ℝ) (n b H : ℕ) :
    stress U n b H = span U b H * mass n b H - H * paired U n b H := by
  unfold stress mass paired
  rw [abel _ _ (by simp [residual,span]) (by simp [residual]),mul_sum,mul_sum,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  simp only [residual,span,Nat.cast_add_one,← Nat.add_assoc]
  ring

end
end A239428.Boundary
