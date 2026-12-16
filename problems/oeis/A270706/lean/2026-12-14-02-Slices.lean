import High
namespace A270706
namespace Moment
open Finset Real
noncomputable section

def depth := 40
def magnify (t : ℕ) := t^(2^depth)
def level (t j : ℕ) := t^(400*2^j)
def order (j : ℕ) := 4*2^(39-j)
def piece (t j : ℕ) (v : Finset ℕ) := v ∩ Ioc (level t j) (level t (j+1))
def through (t j : ℕ) (v : Finset ℕ) := v ∩ Icc 1 (level t j)

lemma magnify_ge (t : ℕ) : t ≤ magnify t :=
  Nat.le_self_pow (by positivity) t

lemma level_top (t : ℕ) : level t depth = magnify t ^ 400 := by
  unfold level magnify; rw [←pow_mul,mul_comm]

lemma level_base (t : ℕ) : level t 0 = t^400 := by simp [level]
lemma level_mono {t : ℕ} (ht : 0 < t) (i : ℕ) :
    level t i ≤ level t (i+1) := by
  unfold level
  gcongr
  all_goals omega

lemma piece_sum {t : ℕ} (ht : 0 < t) (j : ℕ) (v : Finset ℕ) (f : ℕ → ℝ) :
    ∑ q ∈ through t (j+1) v, f q =
    ∑ q ∈ through t j v, f q + ∑ q ∈ piece t j v, f q := by
  have h := level_mono ht j
  have h0 : 0 < level t j := by unfold level; positivity
  have he : through t (j+1) v = through t j v ∪ piece t j v := by
    ext x; by_cases hw : x ∈ v <;> simp [through,piece,hw] <;> omega
  rw [he,sum_union]
  apply disjoint_left.mpr
  intro q
  simp [through,piece]; omega

lemma partition_abs {t : ℕ} (ht : 0 < t) {v : Finset ℕ}
    (hv : v ⊆ Ioc (t^400) (magnify t ^400)) {f : ℕ → ℝ} {a : ℝ}
    (h : ∀ j ∈ range depth, |∑ q ∈ piece t j v, f q| ≤ a) :
    |∑ q ∈ v, f q| ≤ 40*a := by
  have hh (k : ℕ) (hk : k ≤ depth) : |∑ q ∈ through t k v, f q| ≤ k*a := by
    induction k with
    | zero =>
      have he : through t 0 v = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨h1,h2⟩ := mem_inter.mp hx
        rw [level_base] at h2
        exact (mem_Ioc.mp (hv h1)).1.not_ge (mem_Icc.mp h2).2
      simp [he]
    | succ k ih =>
      rw [piece_sum ht,Nat.cast_succ,add_mul,one_mul]
      exact (abs_add_le ..).trans (add_le_add (ih (by omega)) (h k (mem_range.mpr hk)))
  have he : through t depth v = v := by
    rw [through,level_top,inter_eq_left]
    exact fun x hx => mem_Icc.mpr ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _)
      (mem_Ioc.mp (hv hx)).1),(mem_Ioc.mp (hv hx)).2⟩
  have := hh depth le_rfl
  rw [he,depth] at this
  norm_num at this
  exact this

lemma order_id {j : ℕ} (hj : j < depth) : 2^j*order j = 2*2^depth := by
  unfold order
  rw [mul_left_comm,←pow_add,show j+(39-j) = 39 by unfold depth at hj; omega]
  decide

lemma order_even (j : ℕ) : Even (order j) := by
  unfold order
  exact Even.mul_right (by decide : Even (4:ℕ)) _

lemma main_scale {j : ℕ} (hj : j < depth) (t : ℕ) :
    boost (level t j) ^ order j = (magnify t:ℝ)^20 := by
  unfold boost level magnify
  rw [Nat.cast_pow,Nat.cast_pow,←Real.rpow_mul_natCast (by positivity),
    ←Real.rpow_natCast_mul (by positivity),←pow_mul]
  rw [show ((400*2^j:ℕ):ℝ) * ((1/40:ℝ) * order j) = ((2^depth * 20:ℕ):ℝ) by
    have hh := congrArg (Nat.cast : ℕ → ℝ) (order_id hj)
    push_cast at hh ⊢
    linarith,Real.rpow_natCast]

lemma edge_scale {j : ℕ} (hj : j < depth) (t : ℕ) :
    (level t (j+1):ℝ) ^ (2*order j) = (magnify t:ℝ)^3200 := by
  unfold level magnify
  rw [Nat.cast_pow,Nat.cast_pow,←pow_mul,←pow_mul]
  congr 1
  rw [pow_succ]
  nlinarith [order_id hj]

end
end Moment
end A270706
