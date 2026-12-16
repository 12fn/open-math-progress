import Local14
namespace A239428.Basis
open OMA.S_oeis_a239428 A239428.Sift
open Finset Filter
open scoped Classical

def represents (k n : ℕ) := ∃ l : List ℕ, l.length = k ∧ l.sum = n ∧
  ∀ x ∈ l, (intervalCount x).Prime

theorem append {k n j m : ℕ} (h : represents k n) (h' : represents j m) :
    represents (k+j) (n+m) := by
  obtain ⟨l,hk,hn,h⟩ := h
  obtain ⟨r,hj,hm,h'⟩ := h'
  exact ⟨l++r,by simp [hk,hj],by simp [hn,hm],
    fun x hx => (List.mem_append.mp hx).elim (h x) (h' x)⟩

def P (k n : ℕ) := represents (2*k) (n+12*k)

theorem plus {k j n m : ℕ} (h : P k n) (h' : P j m) : P (k+j) (n+m) := by
  unfold P
  rw [mul_add,mul_add,show n+m+(12*k+12*j)=n+12*k+(m+12*j) by omega]
  exact append h h'

theorem base0 : P 1 0 := by
  exact ⟨[6,6],rfl,rfl,by simp;decide⟩

theorem base1 : P 1 1 := by
  exact ⟨[6,7],rfl,rfl,by intro x hx; simp at hx;rcases hx with rfl|rfl <;> decide⟩

theorem origin (k : ℕ) : P k 0 := by
  induction k with
  | zero => exact ⟨[],rfl,rfl,by simp⟩
  | succ k ih => exact plus ih base0

theorem shifted {n : ℕ} (ha : 5 < a n) : P 1 (n-12) := by
  obtain ⟨x,hx,hl⟩ : ∃ x ∈ reps n, 5 < x := by
    by_contra! h
    have hh : reps n ⊆ Icc 1 5 :=
      fun x hx => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hx).1).1,h x hx⟩
    exact ha.not_ge ((card_le_card hh).trans (by decide))
  obtain ⟨hx,h₁,h₂⟩ := mem_filter.mp hx
  have := mem_Icc.mp hx
  exact ⟨[x,n-x],rfl,by simp;omega,by
    intro y hy
    simp at hy
    rcases hy with rfl|rfl <;> assumption⟩

noncomputable def occupied (k n : ℕ) := (Ioc 0 n).filter (P k)

theorem mem_prefix {k n x : ℕ} : x ∈ occupied k n ↔ 0 < x ∧ x ≤ n ∧ P k x := by
  simp [occupied,and_assoc]

theorem large_prefix {Y n : ℕ} (hy : 7 ≤ Y) (hu : 4*Y^100 ≤ n) :
    (high (Y^100) 5).card ≤ (occupied 1 n).card := by
  have hl := Nat.le_self_pow (by decide : 100 ≠ 0) Y
  apply card_le_card_of_injOn (fun x => x-12)
  · intro x hx
    obtain ⟨h,h'⟩ := mem_filter.mp hx
    have := mem_Ioc.mp h
    exact mem_prefix.mpr ⟨by dsimp;omega,by dsimp;omega,shifted h'⟩
  · intro x hx y hy he
    have ha := mem_Ioc.mp (mem_filter.mp hx).1
    have hb := mem_Ioc.mp (mem_filter.mp hy).1
    dsimp at he
    omega

theorem cover_scale (B n : ℕ) (hn : 4*B^100 ≤ n) :
    ∃ Y ≥ B, 4*Y^100 ≤ n ∧ n < 4*(Y+1)^100 := by
  let T := (range (n+1)).filter fun y => 4*y^100 ≤ n
  have hb := Nat.le_self_pow (by decide : 100 ≠ 0) B
  have ht : B ∈ T := mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩
  have he := T.max'_mem ⟨B,ht⟩
  let Y := T.max' ⟨B,ht⟩
  refine ⟨Y,le_max' _ _ ht,(mem_filter.mp he).2,?_⟩
  by_contra! h
  have hh := Nat.le_self_pow (by decide : 100 ≠ 0) (Y+1)
  have hm : Y+1 ∈ T := mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩
  exact (Nat.lt_succ_self Y).not_ge (le_max' T _ hm)

set_option maxHeartbeats 500000 in
theorem basis_density (h : ¬Runs) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ n : ℕ, d*n ≤ (occupied 1 n).card := by
  obtain ⟨c,hc,hd⟩ := dense_of_no_runs h
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hd 5)
  let B := A+7
  let F : ℝ := 4*2^100
  let Z := 4*B^100
  have hf : 0 < F := by unfold F;positivity
  have hz : 0 < Z := by unfold Z B;positivity
  let d := min (min 1 (c/F)) (1/(Z:ℝ))
  have h₁ : d ≤ 1 := (min_le_left ..).trans (min_le_left ..)
  have h₂ : d ≤ c/F := (min_le_left ..).trans (min_le_right ..)
  have h₃ : d ≤ 1/(Z:ℝ) := min_le_right ..
  have h₀ : 0 < d := lt_min (lt_min one_pos (div_pos hc hf)) (div_pos one_pos (Nat.cast_pos.mpr hz))
  clear_value d
  refine ⟨d,h₀,h₁,?_⟩
  intro n
  rcases Nat.eq_zero_or_pos n with he | hn
  · simp [he]
  rcases le_or_gt Z n with hl|hl
  · obtain ⟨Y,hy,hu,hv⟩ := cover_scale B n hl
    have hY : 7 ≤ Y := by unfold B at hy;omega
    have ht : (n:ℝ) ≤ F*Y^100 := by
      have hh : n ≤ 4*(2*Y)^100 := hv.le.trans
        (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 100))
      rw [mul_pow,← mul_assoc] at hh
      unfold F
      exact_mod_cast hh
    calc
      _ ≤ d*(F*Y^100) := mul_le_mul_of_nonneg_left ht h₀.le
      _ ≤ c*Y^100 := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          ((le_div_iff₀ hf).mp h₂) (pow_nonneg (Nat.cast_nonneg Y) 100)
      _ ≤ _ := (hA Y (by unfold B at hy;omega)).trans (Nat.cast_le.mpr (large_prefix hY hu))
  · have he : 1 ∈ occupied 1 n := mem_prefix.mpr ⟨by decide,hn,base1⟩
    have hp : 1 ≤ (occupied 1 n).card := card_pos.mpr ⟨1,he⟩
    refine le_trans (b := (1:ℝ)) ?_ (by exact_mod_cast hp)
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hl.le : (n:ℝ) ≤ Z) h₀.le).trans
      ((le_div_iff₀ (Nat.cast_pos.mpr hz)).mp h₃)
end A239428.Basis
