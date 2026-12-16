import ShortCore
namespace A239428.Hue
open OMA.S_oeis_a239428 A239428.Edge A239428.Sharp A239428.Short
open Finset Filter
open _root_.Nat hiding log
open Real (log)

def colored (b t e : ℕ) := (good b t).filter (fun x => x%2 = e)
def twins (b t e : ℕ) :=
  (colored b t e).filter fun x => (2*x-1).Prime ∧ (2*x+1).Prime

theorem up_prime {y : ℕ} (hy : 0 < y) (h : intervalCount y + 1 = intervalCount (y+1)) :
    (2*y+1).Prime := by
  have := step_eq y hy
  split_ifs at this <;> omega

theorem left_prime {x : ℕ} (hx : 1 < x)
    (h : intervalCount (x-1) + 1 = intervalCount x) : (2*x-1).Prime := by
  have hh := up_prime (y := x-1) (by omega) (by rwa [Nat.sub_add_cancel (by omega)])
  rwa [show 2*(x-1)+1=2*x-1 by omega] at hh

theorem color_or_twins {b t p e : ℕ} (hb : 2 ≤ b) (hbt : b ≤ t)
    (hp : p.Prime) (hl : intervalCount b < p) (hu : p < intervalCount t) (he : e < 2) :
    ∃ z ∈ colored b t e ∪ twins b t (1-e), intervalCount z = p := by
  have mem {z : ℕ} (hz : b < z) (hz' : z ≤ t) (hz'' : intervalCount z = p) :
      z ∈ good b t := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hz,hz'⟩, hz''.symm ▸ hp⟩
  rcases show e=0 ∨ e=1 by omega with rfl | rfl
  · obtain ⟨x,hx,hf,hg⟩ := first_in_level hbt hl hu.le
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hx
    have hx' : x < t := by
      by_contra! h
      rw [show x=t by omega] at hf
      omega
    by_cases h : x%2 = 0
    · exact ⟨x, mem_union_left _ (mem_filter.mpr ⟨mem h₁ h₂ hf,h⟩),hf⟩
    by_cases h' : intervalCount (x+1) = p
    · exact ⟨x+1, mem_union_left _ (mem_filter.mpr ⟨mem (by omega) hx' h',by omega⟩),h'⟩
    have ha : ¬ (x+1).Prime := by
      intro hn
      have := hn.eq_two_or_odd
      omega
    have hh := step_eq x (by omega)
    rw [if_neg ha, hf] at hh
    have ht : (2*x+1).Prime := by split_ifs at hh <;> omega
    exact ⟨x,mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem h₁ h₂ hf,by omega⟩,
      left_prime (by omega) (hg.trans hf.symm),ht⟩),hf⟩
  · obtain ⟨x,hx,hf,hg⟩ := last_in_level hbt hl hu
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hx
    by_cases h : x%2 = 1
    · exact ⟨x, mem_union_left _ (mem_filter.mpr ⟨mem h₁ h₂ hf,h⟩),hf⟩
    by_cases h' : intervalCount (x-1) = p
    · have hx' : b < x-1 := by
        by_contra! h
        rw [show x-1=b by omega] at h'
        omega
      exact ⟨x-1, mem_union_left _ (mem_filter.mpr ⟨mem hx' (by omega) h',by omega⟩),h'⟩
    have ha : ¬ x.Prime := by
      intro hn
      have := hn.eq_two_or_odd
      omega
    have hh := step_eq (x-1) (by omega)
    rw [Nat.sub_add_cancel (by omega), if_neg ha, hf] at hh
    have ht : intervalCount (x-1)+1 = intervalCount x := by split_ifs at hh <;> omega
    exact ⟨x,mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem h₁ h₂ hf,by omega⟩,
      left_prime (by omega) ht,up_prime (by omega) (by omega)⟩),hf⟩

theorem color_bound {b t e : ℕ} (hb : 2 ≤ b) (hbt : b ≤ t) (he : e < 2) :
    primeCounting (intervalCount t) ≤ primeCounting (intervalCount b) +
      (colored b t e).card + (twins b t (1-e)).card + 1 := by
  rw [← primesLE_card_eq_primeCounting, ← primesLE_card_eq_primeCounting, add_assoc _ _ (twins ..).card]
  refine le_trans (card_le_card (t := ((intervalCount b).primesLE ∪
      (colored b t e ∪ twins b t (1-e)).image intervalCount) ∪ {intervalCount t}) ?_)
    ((card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans
      (Nat.add_le_add_left (card_image_le.trans (card_union_le ..)) _)) (by simp)))
  intro p hp
  obtain ⟨hpt,hp⟩ := mem_primesLE.mp hp
  rcases lt_or_eq_of_le hpt with h | h
  · apply mem_union_left
    rcases le_or_gt p (intervalCount b) with h' | h'
    · exact mem_union_left _ (mem_primesLE.mpr ⟨h',hp⟩)
    exact mem_union_right _ (mem_image.mpr (color_or_twins hb hbt hp h' h he))
  · exact mem_union_right _ (mem_singleton.mpr h)

theorem color_sum {b t e f : ℕ} :
    (colored b t e).card * (colored b t f).card ≤
      ∑ n ∈ (Ioc (2*b) (2*t)).filter (fun n => n%2 = (e+f)%2), 2*a n := by
  let I := (Ioc (2*b) (2*t)).filter (fun n => n%2 = (e+f)%2)
  let P := colored b t e ×ˢ colored b t f
  have h : Set.MapsTo (fun z : ℕ × ℕ => z.1 + z.2) ↑P ↑I := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    have h₁ := mem_Ioc.mp (mem_filter.mp hx).1
    have h₂ := mem_Ioc.mp (mem_filter.mp hy).1
    change x+y ∈ I
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩,by omega⟩
  rw [← card_product, card_eq_sum_card_fiberwise h]
  apply sum_le_sum
  intro n hn
  apply le_trans _ (fiber_le b t n)
  apply card_le_card
  intro z hz
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hy).1⟩,he⟩

theorem color_many {k e : ℕ} (hk : 0 < k) (he : e < 2) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)/8 ≤ (colored (k*n) ((k+1)*n) e).card * log n ^ 2 ∨
      (n:ℝ)/8 ≤ (twins (k*n) ((k+1)*n) (1-e)).card * log n ^ 2 := by
  filter_upwards [level_difference hk, pow_log_small 2 (show (0:ℝ) < 1/8 by norm_num),
    eventually_ge_atTop 2] with n hgap hlog hn
  let b := k*n
  let t := (k+1)*n
  have hh := color_bound (hn.trans (Nat.le_mul_of_pos_left n hk))
    (Nat.mul_le_mul_right n (Nat.le_succ _)) he
  have h' : (primeCounting (intervalCount t) : ℝ) ≤ primeCounting (intervalCount b) +
      ((colored b t e).card : ℝ) + (twins b t (1-e)).card + 1 := by exact_mod_cast hh
  unfold t b at h'
  by_contra! h
  linarith only [hgap,hlog,h.1,h.2,mul_le_mul_of_nonneg_right h' (sq_nonneg (log n))]

theorem color_product (M k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ e f : ℕ,
      (n:ℝ)/8 ≤ (colored (k*n) ((k+1)*n) e).card * log n ^ 2 →
      (n:ℝ)/8 ≤ (colored (k*n) ((k+1)*n) f).card * log n ^ 2 →
      ∃ m ∈ Ioc (2*(k*n)) (2*((k+1)*n)), m%2 = (e+f)%2 ∧ M < a m := by
  filter_upwards [pow_log_small 4 (show 0 < 1 / (64*(4*(M:ℝ)+1)) by positivity),
    eventually_gt_atTop 1] with n ht hn
  intro e f he hf
  let b := k*n
  let t := (k+1)*n
  let I := (Ioc (2*b) (2*t)).filter (fun m => m%2=(e+f)%2)
  have hl : 0 < log n := Real.log_pos (by exact_mod_cast hn)
  have hp := mul_le_mul he hf (by positivity) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at ht
  have hh : (n:ℝ)*(4*M) <
      (colored (k*n) ((k+1)*n) e).card * ((colored (k*n) ((k+1)*n) f).card : ℝ) := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ log n ^ 4)
    linarith only [hp, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) n),
      (by positivity : 0 < (n:ℝ) * log n ^ 4)]
  have he' : n*(4*M) < (colored b t e).card * (colored b t f).card := by
    unfold b t
    exact_mod_cast hh
  by_contra! hm
  have hsum : (∑ m ∈ I, 2*a m) ≤ n*(4*M) := calc
    _ ≤ ∑ _m ∈ I, 2*M := by
      apply sum_le_sum
      intro m h
      obtain ⟨hi,hf'⟩ := mem_filter.mp h
      exact Nat.mul_le_mul_left 2 (hm _ hi hf')
    _ ≤ (Ioc (2*b) (2*t)).card * (2*M) := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_filter_le ..)
    _ = _ := by
      rw [Nat.card_Ioc, show 2*t-2*b=2*n by unfold t b; rw [add_mul,one_mul]; omega]
      ring
  exact he'.not_ge (color_sum.trans hsum)

theorem odd_or_twins {k : ℕ} (hk : 0 < k) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop,
    (∃ m ∈ Ioc (2*(k*n)) (2*((k+1)*n)), m%2 = 1 ∧ M < a m) ∨
    (∃ e < 2, (n:ℝ)/8 ≤ (twins (k*n) ((k+1)*n) e).card * log n ^ 2) := by
  filter_upwards [color_many hk (show 0 < 2 by decide), color_many hk (show 1 < 2 by decide),
    color_product M k] with n he ho hp
  rcases he with he | he
  · rcases ho with ho | ho
    · exact Or.inl (hp 0 1 he ho)
    · exact Or.inr ⟨0,by decide,ho⟩
  · exact Or.inr ⟨1,by decide,he⟩

theorem even_large {k : ℕ} (hk : 0 < k) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ m ∈ Ioc (2*(k*n)) (2*((k+1)*n)), m%2 = 0 ∧ M < a m := by
  filter_upwards [color_many hk (show 0 < 2 by decide), color_product M k] with n he hp
  rcases he with he | he
  · exact hp 0 0 he he
  have h : (n:ℝ)/8 ≤ (colored (k*n) ((k+1)*n) 1).card * log n ^ 2 := by
    apply he.trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) (by positivity)
  exact hp 1 1 h h

theorem tail_block (h : ∀ n : ℕ, 9 < n → 0 < a n) (K D : ℕ) :
    ∃ b > K, ∀ n ∈ Icc b (b+D),
      ∃ x > K, ∃ y > K, x+y=n ∧ (intervalCount x).Prime ∧ (intervalCount y).Prime := by
  obtain ⟨t,ht,hg⟩ := long_gaps (K+D+10)
  refine ⟨t-D, by omega, ?_⟩
  intro n hn
  obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (reps n).card from h n (by omega))
  obtain ⟨hx,hp,hq⟩ := mem_filter.mp hx
  have hx' := mem_Icc.mp hx
  have hh : K < x := by
    by_contra! h'
    have he := hg (t-n+x) (by omega)
    rw [show t-(t-n+x)=n-x by omega] at he
    exact he hq
  exact ⟨x,hh,n-x,by omega,by omega,hp,hq⟩

theorem tail_mod (h : ∀ n : ℕ, 9 < n → 0 < a n) (K : ℕ) {d r : ℕ} (hr : r < d) :
    ∃ x > K, ∃ y > K, (x+y)%d=r ∧ (intervalCount x).Prime ∧ (intervalCount y).Prime := by
  obtain ⟨b,_,hb⟩ := tail_block h K (2*d)
  let n := r+d*(b/d+1)
  have hm := Nat.mul_div_le b d
  have ht := Nat.lt_mul_div_succ b (show 0 < d by omega)
  have hn : n ∈ Icc b (b+2*d) := by
    unfold n
    rw [mem_Icc]
    rw [mul_add,mul_one] at ht ⊢
    omega
  obtain ⟨x,hx,y,hy,he,hp,hq⟩ := hb n hn
  refine ⟨x,hx,y,hy,?_,hp,hq⟩
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

theorem both_parities (h : ∀ n : ℕ, 9 < n → 0 < a n) (K : ℕ) :
    ∃ x > K, ∃ y > K, x%2=0 ∧ y%2=1 ∧ (intervalCount x).Prime ∧ (intervalCount y).Prime := by
  obtain ⟨x,hx,y,hy,he,hp,hq⟩ := tail_mod h K (show 1 < 2 by decide)
  by_cases hh : x%2=0
  · exact ⟨x,hx,y,hy,hh,by omega,hp,hq⟩
  · exact ⟨y,hy,x,hx,by omega,by omega,hq,hp⟩
end A239428.Hue
