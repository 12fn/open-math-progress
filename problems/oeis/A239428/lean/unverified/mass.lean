
namespace A239428.Sharp
open OMA.S_oeis_a239428
open Nat hiding log
open Finset Filter Topology
open Real (log)
noncomputable section

def terminals (b u : ℕ) : Finset ℕ :=
  (good b u).filter fun y => ¬ (intervalCount (y+1)).Prime

theorem last_in_level {b t p : ℕ} (hbt : b ≤ t) (hb : intervalCount b < p)
    (ht : p < intervalCount t) : ∃ y ∈ Ioc b t, intervalCount y = p ∧
      intervalCount (y+1) = p+1 := by
  induction t, hbt using Nat.le_induction with
  | base => omega
  | succ t h ih =>
    by_cases hh : p < intervalCount t
    · obtain ⟨y,hy,he⟩ := ih hh
      exact ⟨y, Ioc_subset_Ioc_right (Nat.le_succ _) hy, he⟩
    have ht' := step t
    have he : b < t := by
      by_contra! hn
      rw [show t = b by omega] at hh ht' ht
      omega
    exact ⟨t, mem_Ioc.mpr ⟨he, Nat.le_succ _⟩, by omega, by omega⟩

theorem terminal_levels {b t : ℕ} (hbt : b ≤ t) :
    primeCounting (intervalCount t) ≤ primeCounting (intervalCount b) +
      (terminals b t).card + 2 := by
  rw [← primesLE_card_eq_primeCounting, ← primesLE_card_eq_primeCounting]
  refine le_trans (card_le_card (t := ((intervalCount b).primesLE ∪
    (terminals b t).image intervalCount) ∪ {2, intervalCount t}) ?_)
    ((card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _)) card_le_two))
  intro p hp
  obtain ⟨ht,hpr⟩ := mem_primesLE.mp hp
  by_cases h : p = 2 ∨ p = intervalCount t
  · exact mem_union.mpr (Or.inr (by simpa using h))
  apply mem_union_left
  rcases le_or_gt p (intervalCount b) with h' | h'
  · exact mem_union_left _ (mem_primesLE.mpr ⟨h', hpr⟩)
  obtain ⟨y,hy,hy',hy''⟩ := last_in_level hbt h' (by omega)
  apply mem_union_right
  refine mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_filter.mpr ⟨hy, hy'.symm ▸ hpr⟩, ?_⟩,hy'⟩
  rw [hy'']
  intro hq
  have h₁ := hpr.eq_two_or_odd
  have h₂ := hq.eq_two_or_odd
  have := hpr.two_le
  omega

theorem terminal_mass :
    ∀ᶠ n : ℕ in atTop, 0.02*C^2*n ≤ ((terminals n (2*n)).card : ℝ) * log n ^ 2 := by
  have hc := Cpos
  filter_upwards [uniform_levels, pow_log_small 2 (by positivity : 0 < 0.01*C^2)]
    with n hn he
  have h : (primeCounting (intervalCount (2*n)) : ℝ) ≤
      primeCounting (intervalCount n) + ((terminals n (2*n)).card : ℝ) + 2 := by
    exact_mod_cast terminal_levels (show n ≤ 2*n by omega)
  linarith only [hn, he, mul_le_mul_of_nonneg_right h (sq_nonneg (log n))]

theorem pairs_lost (b u n : ℕ) :
    (((terminals b u) ×ˢ (terminals b u)).filter fun z => z.1+z.2 = n).card ≤
      (lost n).card := by
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨x,y⟩ h
    obtain ⟨hxy, he⟩ := mem_filter.mp h
    change x+y = n at he
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨hyg,hyn⟩ := mem_filter.mp hy
    have hp := (mem_filter.mp hyg).2
    have := pos_of_good hp
    apply mem_lost.mpr
    change x < n ∧ _
    rw [show n-x = y by omega]
    exact ⟨by omega, (mem_filter.mp (mem_filter.mp hx).1).2, hp, hyn⟩
  · rintro ⟨x, y⟩ h ⟨x', y'⟩ h' he
    have h₁ : x+y=n := (mem_filter.mp h).2
    have h₂ : x'+y'=n := (mem_filter.mp h').2
    change x=x' at he
    exact Prod.ext he (show y=y' by omega)

theorem total_lost (b u : ℕ) :
    (terminals b u).card^2 ≤ ∑ n ∈ Ioc (2*b+1) (2*u), (lost n).card := by
  have h : Set.MapsTo (fun z : ℕ × ℕ => z.1+z.2) ↑(terminals b u ×ˢ terminals b u)
      ↑(Ioc (2*b+1) (2*u)) := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    have h₁ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hx).1).1
    have h₂ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hy).1).1
    exact mem_Ioc.mpr ⟨by dsimp; omega, by dsimp; omega⟩
  rw [sq, ← card_product, card_eq_sum_card_fiberwise h]
  exact sum_le_sum fun n _ => pairs_lost b u n

theorem lost_le (n : ℕ) : (lost n).card ≤ 2*a n := by
  rw [two_mul]
  refine le_trans (card_le_card (t := ordered n) sdiff_subset) ?_
  refine le_trans (card_le_card (t := reps n ∪ (reps n).image (n-·)) ?_)
    ((card_union_le ..).trans (Nat.add_le_add le_rfl card_image_le))
  intro k hk
  have hh := small_mem hk
  have := pos_of_good (mem_ordered.mp hk).2
  rcases le_total k (n-k) with hl | hl
  · rw [min_eq_left hl] at hh
    exact mem_union_left _ hh
  · rw [min_eq_right hl] at hh
    exact mem_union_right _ (mem_image.mpr ⟨n-k, hh, by omega⟩)

theorem mass_large (M : ℕ) :
    ∀ᶠ b : ℕ in atTop, 2*b*M < (terminals b (2*b)).card^2 := by
  have hc := Cpos
  let D := (0.02 * C^2)^2
  have hd : 0 < D := by unfold D; positivity
  filter_upwards [terminal_mass, pow_log_small 4
    (by positivity : 0 < D/(2*M+1 : ℝ)), eventually_gt_atTop 1] with b hb hlog hb₁
  have hp : 0 < log b := Real.log_pos (by exact_mod_cast hb₁)
  have hs := pow_le_pow_left₀ (by positivity) hb 2
  have hl : (2*M+1 : ℝ) * (log b)^4 ≤ D*b := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm] at hlog
    exact hlog
  have ht : 2*(b:ℝ)*M < ((terminals b (2*b)).card : ℝ)^2 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ log b ^ 4)
    have hh := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) b)
    unfold D at hh
    linarith only [hs, hh, (by positivity : 0 < (b:ℝ)*log b^4)]
  exact_mod_cast ht

theorem large_every_interval (M : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ n ∈ Ioc N (2*N), 2*M < (lost n).card ∧ M < a n := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (mass_large (2*M))
  filter_upwards [eventually_ge_atTop (2*B)] with N hN
  let b := N/2
  have h := (hB b (by unfold b; omega)).trans_le (total_lost b (2*b))
  have hex : ∃ n ∈ Ioc (2*b+1) (2*(2*b)), 2*M < (lost n).card := by
    by_contra! hh
    apply h.not_ge
    refine (sum_le_card_nsmul _ _ _ hh).trans ?_
    rw [smul_eq_mul, Nat.card_Ioc]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨n, hn, hl⟩ := hex
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
  have ha := lost_le n
  unfold b at h₁ h₂
  exact ⟨n, mem_Ioc.mpr ⟨by omega, by omega⟩, hl, by omega⟩
