import Spatial
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace Walk
open Filter Topology
variable {n : ℕ}

theorem vanishing : Tendsto p atTop (𝓝 0) := by
  have lim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul 2
  rw [mul_zero] at lim
  refine squeeze_zero (fun n => by unfold p; positivity) ?_ lim
  intro n
  have hm : 0 < m n := by unfold m; positivity
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+1)
  rw [pow_succ] at h
  have hh : (n:ℝ)+1 < (m n : ℝ)*2 := by exact_mod_cast h
  unfold p
  field_simp
  linarith

theorem length_limit : Tendsto (fun n => 1 - p n) atTop (𝓝 1) := by
  simpa using vanishing.const_sub 1

theorem gap (hn : 7 ≤ n) (s : Seed n) :
    av (steps (field hn s)) < Real.exp 1 - 1 - 1/2 := by
  rw [(stats hn s).2]
  have hp : 0 ≤ p n := by unfold p; positivity
  linarith [Real.exp_one_gt_d9]

-- The stop-at-first-peak rule and the maximizing-neighbor transition
-- certify the entire walk in the two possible cases.
def greedyLength (f : Cube n → ℝ) (x : Cube n) (l : ℝ) : Prop :=
  (peak f x ∧ l = 0) ∨
  (¬peak f x ∧ (∃ y, best f x y) ∧ (∀ y, best f x y → peak f y) ∧ l = 1)

theorem short (hn : 7 ≤ n) (s : Seed n) (x : Cube n) :
    greedyLength (field hn s) x (steps (field hn s) x) := by
  by_cases h : peak (field hn s) x
  · exact Or.inl ⟨h, by simp [steps,h]⟩
  · exact Or.inr ⟨h,(greedy hn s x h).1,(greedy hn s x h).2,by simp [steps,h]⟩

def good (F : Seed n → Cube n → ℝ) (q : ℝ) : Prop :=
  (∀ s x, 0 ≤ F s x) ∧
  (∀ s, Function.Injective (F s)) ∧
  (∀ x y (g : ℝ → ℝ), av (fun s => g (F s x)) = av (fun s => g (F s y))) ∧
  (∀ x y, adj x y → av (fun s => F s x) * av (fun s => F s y) <
                   av (fun s => F s x * F s y)) ∧
  (∀ s, av (F s) ^ 2 < edgeProduct (F s)) ∧
  (∀ s x, greedyLength (F s) x (steps (F s) x)) ∧
  (∀ s, fraction (F s) = q ∧ av (steps (F s)) = 1 - q ∧
    av (steps (F s)) < Real.exp 1 - 1 - 1/2)

theorem counterexample :
    Tendsto p atTop (𝓝 0) ∧ Tendsto (fun n => 1 - p n) atTop (𝓝 1) ∧
    ∀ n, 7 ≤ n → Nonempty (Seed n) ∧ ∃ F : Seed n → Cube n → ℝ, good F (p n) := by
  refine ⟨vanishing, length_limit, ?_⟩
  intro n hn
  have : NeZero n := ⟨by omega⟩
  exact ⟨inferInstance,field hn,nonneg hn,distinct hn,
    fun x y g => (law hn x g).trans (law hn y g).symm,
    fun _ _ h => positive hn h, spatial hn,short hn,
    fun s => ⟨(stats hn s).1,(stats hn s).2,gap hn s⟩⟩

#print axioms counterexample
#print axioms raw_edge
end Walk
