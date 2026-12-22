import Field
noncomputable section
namespace Walk
open Finset
variable {n : ℕ}
theorem av_prod {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    av f = av (fun i => av (fun j => f (i,j))) := by
  simp only [av, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_eq_mul_inv,
    ← sum_mul,mul_inv_rev]
  ring
theorem coin (a : ZMod 2) (g : ℝ → ℝ) :
    av (fun b => g (bit a b)) = (g 1 + g 0)/2 := by
  by_cases h : a = 0 <;> simp [av,bit,h,add_comm]
theorem law (hn : 7 ≤ n) (x : Cube n) (g : ℝ → ℝ) :
    av (fun s => g (field hn s x)) =
    av (fun u => (g (base hn u + 1) + g (base hn u + 0))/2) := by
  have : NeZero n := ⟨by omega⟩
  rw [av_prod, ← shift x (fun u => (g (base hn u + 1) + g (base hn u + 0))/2)]
  congr 1
  funext z
  rw [av_prod,add_comm z x]
  have h (i : Fin n) := coin (x i) (fun b => g (base hn (x+z) + b))
  simp only [field]
  simp_rw [h,av_const]

theorem first (hn : 7 ≤ n) (x : Cube n) :
    av (fun s => field hn s x) = av (base hn) + 1/2 := by
  refine (law hn x id).trans ?_
  have h (u : Cube n) : (id (base hn u + 1) + id (base hn u + 0))/2 = base hn u + 1/2 := by
    simp only [id]; ring
  simp_rw [h,av_add,av_const]

theorem coin_pair (a b : ZMod 2) (u v : ℝ) :
    av (fun c => (u + bit a c) * (v + bit b c)) =
    u*v + (1/2)*u + (1/2)*v + (if a=b then 1/2 else 0) := by
  have hh : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b := by decide
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0 <;> simp [av,bit,hb,eq_comm] <;> ring
  by_cases hb : b = 0
  · simp [av,bit,hb,ha]; ring
  simp [av,bit,hb,hh _ _ ha hb]
  ring

def agreement (n : ℕ) : ℝ := (1 - 1/n)/2
theorem match_mean (hn : 7 ≤ n) {x y : Cube n} (h : adj x y) :
    av (fun i => if x i = y i then (1:ℝ)/2 else 0) = agreement n := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨j,rfl⟩ := h
  have eq (i : Fin n) :
      (if x i = (x + unitAt j) i then (1:ℝ)/2 else 0) =
      1/2 + (-1/2) * (if i = j then 1 else 0) := by
    by_cases hi : i = j <;> simp [unitAt,hi]; ring
  simp_rw [eq,av_add,av_const,av_mul]
  simp [av,agreement]
  ring

theorem pair_inner (hn : 7 ≤ n) {x y : Cube n} (h : adj x y) (z : Cube n) :
    av (fun ib : Fin n × Bool => field hn (z,ib) x * field hn (z,ib) y) =
    base hn (x+z) * base hn (y+z) + (1/2)*base hn (x+z) + (1/2)*base hn (y+z) +
      agreement n := by
  have : NeZero n := ⟨by omega⟩
  rw [av_prod]
  simp only [field]
  simp_rw [coin_pair]
  rw [av_add, av_const, match_mean hn h]

theorem pair_lower (hn : 7 ≤ n) {x y : Cube n} (h : adj x y) :
    av (base hn) + agreement n ≤ av (fun s => field hn s x * field hn s y) := by
  rw [av_prod]
  simp_rw [pair_inner hn h, av_add, av_const, av_mul, add_comm x, add_comm y,
    shift x (base hn), shift y (base hn)]
  have hp : 0 ≤ av (fun z => base hn (z+x) * base hn (z+y)) := by
    rw [← av_const (α:=Cube n) 0]
    exact av_mono (fun _ => mul_nonneg (base_pos _ _) (base_pos _ _))
  linarith
theorem base_bound (hn : 7 ≤ n) : 0 ≤ av (base hn) ∧ av (base hn) ≤ 26/100 := by
  constructor
  · rw [← av_const (α:=Cube n) 0]
    exact av_mono (base_pos hn)
  have h : av (offset (n:=n)) ≤ 1/100 := by
    rw [← av_const (α:=Cube n) (1/100)]
    exact av_mono (fun x => (off_bounds x).2.le)
  have hp : p n ≤ 1/8 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast large hn)
  unfold base
  rw [av_add,av_mul,density]
  linarith

theorem positive (hn : 7 ≤ n) {x y : Cube n} (h : adj x y) :
    av (fun s => field hn s x) * av (fun s => field hn s y) <
    av (fun s => field hn s x * field hn s y) := by
  rw [first,first]
  apply lt_of_lt_of_le _ (pair_lower hn h)
  have hl : (1:ℝ)/n ≤ 1/7 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  obtain ⟨h1,h2⟩ := base_bound hn
  unfold agreement
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ 26/100 + av (base hn) by linarith)]
end Walk
