
open Filter A239428.Sharp

def starts (b u : ℕ) := (Ioc b u).filter rise

theorem first_in_level {b t p : ℕ} (hbt : b ≤ t) (hb : intervalCount b < p)
    (ht : p ≤ intervalCount t) : ∃ y ∈ Ioc b t, intervalCount y = p ∧
      intervalCount (y-1) + 1 = p := by
  induction t, hbt using Nat.le_induction with
  | base => omega
  | succ t h ih =>
    by_cases hh : p ≤ intervalCount t
    · obtain ⟨y,hy,he⟩ := ih hh
      exact ⟨y, Ioc_subset_Ioc_right (Nat.le_succ _) hy, he⟩
    have ht' := step t
    exact ⟨t+1, mem_Ioc.mpr ⟨by omega, le_rfl⟩, by omega, by rw [Nat.add_sub_cancel]; omega⟩

theorem start_levels {b t : ℕ} (hbt : b ≤ t) :
    Nat.primeCounting (intervalCount t) ≤ Nat.primeCounting (intervalCount b) +
      (starts b t).card + 2 := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  refine le_trans (card_le_card (t := ((intervalCount b).primesLE ∪
    (starts b t).image intervalCount) ∪ {2,3}) ?_)
    ((card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _)) card_le_two))
  intro p hp
  obtain ⟨ht,hpr⟩ := Nat.mem_primesLE.mp hp
  by_cases h : p = 2 ∨ p = 3
  · exact mem_union.mpr (Or.inr (by simpa using h))
  apply mem_union_left
  rcases le_or_gt p (intervalCount b) with h' | h'
  · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨h', hpr⟩)
  obtain ⟨y,hy,hy',hy''⟩ := first_in_level hbt h' ht
  apply mem_union_right
  refine mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, ?_,hy'.symm ▸ hpr⟩,hy'⟩
  intro hq
  have h₁ := hpr.eq_two_or_odd
  have h₂ := hq.eq_two_or_odd
  have := hpr.two_le
  omega

theorem many_starts :
    ∀ᶠ n : ℕ in atTop, 0.02*C^2*n ≤ ((starts n (2*n)).card : ℝ) * Real.log n ^ 2 := by
  have hc := Cpos
  filter_upwards [uniform_levels, pow_log_small 2 (by positivity : 0 < 0.01*C^2)]
    with n hn he
  have h : (Nat.primeCounting (intervalCount (2*n)) : ℝ) ≤
      Nat.primeCounting (intervalCount n) + ((starts n (2*n)).card : ℝ) + 2 := by
    exact_mod_cast start_levels (show n ≤ 2*n by omega)
  linarith only [hn, he, mul_le_mul_of_nonneg_right h (sq_nonneg (Real.log n))]

theorem mixed_sum (b : ℕ) :
    (starts b (2*b)).card * (terminals b (2*b)).card ≤
      ∑ n ∈ Ico (2*b) (4*b), (mixed n).card := by
  let T := starts b (2*b) ×ˢ terminals b (2*b)
  let f := fun z : ℕ × ℕ => z.1 + z.2 - 1
  have h : Set.MapsTo f ↑T ↑(Ico (2*b) (4*b)) := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    have h₁ := mem_Ioc.mp (mem_filter.mp hx).1
    have h₂ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hy).1).1
    change x+y-1 ∈ Ico (2*b) (4*b)
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  rw [← card_product, card_eq_sum_card_fiberwise h]
  apply sum_le_sum
  intro n hn
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨x,y⟩ hxy
    obtain ⟨hg, he⟩ := mem_filter.mp hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hg
    obtain ⟨hl, hr⟩ := mem_filter.mp hx
    obtain ⟨hy',he'⟩ := mem_filter.mp hy
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hy'
    have := (mem_Ioc.mp h₁).1
    change x+y-1=n at he
    change x ∈ mixed n
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega), hr, ?_⟩
    rw [show n+2-x = y+1 by omega]
    exact ⟨by simpa using h₂,he'⟩
  · rintro ⟨x,y⟩ h₁ ⟨z,w⟩ h₂ he
    obtain ⟨ha, ha'⟩ := mem_filter.mp h₁
    obtain ⟨hb, hb'⟩ := mem_filter.mp h₂
    have h₃ := (mem_Ioc.mp (mem_filter.mp (mem_product.mp ha).1).1).1
    change x+y-1 = n at ha'
    change z+w-1 = n at hb'
    change x=z at he
    exact Prod.ext he (show y=w by omega)

theorem mixed_large (M : ℕ) :
    ∀ᶠ b : ℕ in atTop, 2*b*M < ∑ n ∈ Ico (2*b) (4*b), (mixed n).card := by
  have hc := Cpos
  let D := (0.02 * C^2)^2
  have hd : 0 < D := by unfold D; positivity
  filter_upwards [terminal_mass, many_starts, pow_log_small 4
    (by positivity : 0 < D/(2*M+1 : ℝ)), eventually_gt_atTop 1] with b hb hs hlog hb₁
  have hp : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb₁)
  have hx := mul_le_mul hs hb (by positivity) (by positivity)
  have hl : (2*M+1 : ℝ) * (Real.log b)^4 ≤ D*b := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm] at hlog
    exact hlog
  have ht : 2*(b:ℝ)*M < ((starts b (2*b)).card : ℝ)*(terminals b (2*b)).card := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ Real.log b ^ 4)
    have hh := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) b)
    unfold D at hh
    linarith only [hx, hh, (by positivity : 0 < (b:ℝ)*Real.log b^4)]
  exact lt_of_lt_of_le (by exact_mod_cast ht) (mixed_sum b)

theorem imbalance {l u : ℕ} (h : l ≤ u) :
    ((∑ n ∈ Ico l u, (like n).card : ℕ) : ℤ) -
       2 * ((∑ n ∈ Ico l u, (mixed n).card : ℕ) : ℤ) =
      (↑(ordered (u+1)).card - ↑(ordered u).card) -
      (↑(ordered (l+1)).card - ↑(ordered l).card) := by
  let d (n : ℕ) : ℤ := (ordered (n+1)).card - (ordered n).card
  rw [Nat.cast_sum, Nat.cast_sum, mul_sum, ← sum_sub_distrib]
  refine Eq.trans ?_ (sum_Ico_sub d h)
  apply sum_congr rfl
  intro n _
  rw [← second_diff]
  unfold d
  ring

theorem imbalance_bound {l u : ℕ} (h : l ≤ u) :
    ∑ n ∈ Ico l u, (like n).card ≤
      2 * (∑ n ∈ Ico l u, (mixed n).card) + u+1+l := by
  have hh (m : ℕ) : (ordered m).card ≤ m :=
    (card_filter_le _ _).trans (card_range _).le
  have := imbalance h
  have h₁ := hh (u+1)
  have h₂ := hh l
  omega

theorem averaged_edges (M : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∑ n ∈ Ico (2*b) (4*b), ((like n).card + M) <
      3 * (∑ n ∈ Ico (2*b) (4*b), (mixed n).card) := by
  filter_upwards [mixed_large (M+4), eventually_gt_atTop 0] with b hb h
  have h₁ := imbalance_bound (show 2*b ≤ 4*b by omega)
  rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.card_Ico, show 4*b-2*b=2*b by omega]
  rw [mul_add] at hb
  omega
