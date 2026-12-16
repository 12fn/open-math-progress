import CenterClose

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

theorem near.log_range (h : near M R Z) (hz : 8200≤Z) (hm : 0<M) :
    0≤log R ∧ log R≤log M ∧ log M-log R≤4096/(Z:ℝ)^4 := by
  have hl := h.half hz
  have hr : 0<R := by omega
  refine ⟨log_nonneg (by exact_mod_cast hr),log_le_log (by positivity)
    (Nat.cast_le.mpr h.1),?_⟩
  have he := log_le_sub_one_of_pos (show 0<(M:ℝ)/R by positivity)
  rw [log_div (by positivity) (by positivity)] at he
  apply he.trans
  have hz' : 0<Z := by omega
  rw [sub_le_iff_le_add',div_le_iff₀ (by positivity),add_mul,one_mul,div_mul_eq_mul_div,
    ← sub_le_iff_le_add',le_div_iff₀ (by positivity),sub_mul,sub_le_iff_le_add']
  have hh : M*Z^4≤R*Z^4+4096*R := by have := h.2;omega
  exact_mod_cast hh

theorem loss_small (e : Choice n Z k) (h : near (8*n+1) R Z) (g : near (8*n+1) U Z) :
    (R.divisors.card:ℝ)*loss U R ≤ 1 := by
  have hm : 0<8*n+1 := by omega
  obtain ⟨hr,hr',hr''⟩ := h.log_range e.lo hm
  obtain ⟨hu,hu',hu''⟩ := g.log_range e.lo hm
  have hc := choice_log e
  have hz := e.pos
  have ht : (8200:ℝ)≤Z := by exact_mod_cast e.lo
  have ha : |log R-log U|≤4096/(Z:ℝ)^4 := abs_le.mpr (by constructor <;> linarith)
  have hb : log U+log R ≤ 2*Z := by linarith
  have hd : (R.divisors.card:ℝ)≤Z := by exact_mod_cast e.divisors R h.1
  apply (mul_le_mul hd (mul_le_mul hb ha (abs_nonneg _) (by positivity))
    (mul_nonneg (add_nonneg hu hr) (abs_nonneg _)) (by positivity)).trans
  field_simp
  nlinarith

theorem clean_loss_small (e : Choice n Z k) (hk : 12≤k) (hb : b≤Z^(k+1)) :
    cleanLoss n b (Z^(k+1)) (origin n Z*Z^40*origin n Z) ≤ cleanCount n b (Z^(k+1)) := by
  rw [cleanLoss,cleanCount]
  apply le_trans (b:=∑ _i∈cleanLine n b (Z^(k+1)),(1:ℝ))
  · apply sum_le_sum
    intro i hi
    have hh := mem_range.mp (mem_filter.mp hi).1
    apply loss_small e (res_near e ?_) (origin_near e hk)
    unfold point phase
    split <;> omega
  simp

end
end A262954.LogMean

