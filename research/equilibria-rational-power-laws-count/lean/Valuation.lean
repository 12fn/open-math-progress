import Mathlib

/-! Valuative extension for the original equations over an arbitrary valued field.
We use a multiplicative valuation. Integral means value at most one. -/

namespace Mixed
open Finset

variable {K Γ ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ)

lemma apart {x a b : K} (hab : v (a-b) = 1) (h : v (x-a) < 1) :
    v (x-b) = 1 := by
  have ht : v (x-a) < v (a-b) := by rwa [hab]
  calc
    _ = v ((x-a)+(a-b)) := by congr 1; ring
    _ = 1 := (v.map_add_eq_of_lt_right ht).trans hab

/-- Above the unit threshold for the squared distance the force multiplier
is small. Below it the multiplier times the squared distance is large. -/
structure Weights (x y : K) (a b h : ι → K) : Prop where
  far : ∀ i, 1 < v (x-a i)*v (y-b i) → v (h i) < 1
  near : ∀ i, v (x-a i)*v (y-b i) < 1 → 1 < v (h i)*(v (x-a i)*v (y-b i))
  unit : ∀ i, v (x-a i)*v (y-b i) = 1 → v (h i) = 1

variable {x y : K} {a b h : ι → K}

lemma Weights.swap (hw : Weights v x y a b h) : Weights v y x b a h := by
  constructor
  · intro i
    rw [mul_comm]
    exact hw.far i
  · intro i
    rw [mul_comm (v (y-b i))]
    exact hw.near i
  · intro i
    rw [mul_comm]
    exact hw.unit i

lemma power_weights (p q : ι → ℕ) (m r : ι → K)
    (hp : ∀ i, q i < p i) (hq : ∀ i, 0 < q i) (hm : ∀ i, v (m i) = 1)
    (hr : ∀ i, r i ≠ 0) (hd : ∀ i, r i ^ q i = (x-a i)*(y-b i)) :
    Weights v x y a b (fun i => m i / r i ^ p i) := by
  have dist (i : ι) : v (x-a i)*v (y-b i) = v (r i)^q i := by
    rw [← v.map_mul, ← hd i, v.map_pow]
  have pos (i : ι) : 0 < v (r i) := v.pos_iff.mpr (hr i)
  have posp (i : ι) : 0 < v (r i)^p i := pow_pos (pos i) _
  constructor
  · intro i
    rw [dist, one_lt_pow_iff_of_nonneg (pos i).le (hq i).ne', v.map_div,
      hm, v.map_pow, div_lt_iff₀ (posp i), one_mul]
    exact fun H => one_lt_pow₀ H (lt_trans (hq i) (hp i)).ne'
  · intro i
    rw [dist, v.map_div, hm, v.map_pow, div_mul_eq_mul_div, one_mul, one_lt_div₀ (posp i)]
    intro H
    have H' : v (r i) < 1 := lt_of_not_ge fun hn => H.not_ge (one_le_pow₀ hn)
    obtain ⟨d,hd'⟩ := Nat.exists_eq_add_of_lt (hp i)
    rw [hd', add_assoc, pow_add]
    exact mul_lt_of_lt_one_right (pow_pos (pos i) _)
      (pow_lt_one₀ (pos i).le H' (Nat.succ_ne_zero d))
  · intro i
    rw [dist, v.map_div, hm, v.map_pow]
    intro H
    have H' : v (r i) = 1 := by
      rcases lt_trichotomy (v (r i)) 1 with h | h | h
      · exact False.elim ((pow_lt_one₀ (pos i).le h (hq i).ne').ne H)
      · exact h
      · exact False.elim ((one_lt_pow₀ h (hq i).ne').ne H.symm)
    simp [H']

variable [Fintype ι]

lemma bounded_position (hw : Weights v x y a b h)
    (ha : ∀ i, v (a i) = 1) (hb : ∀ i, v (b i) = 1)
    (hsep : ∀ i j, i ≠ j → v (b i-b j) = 1)
    (fx : x = ∑ i, h i*(x-a i)) (fy : y = ∑ i, h i*(y-b i)) : v x ≤ 1 := by
  classical
  by_contra! hx
  have posx := lt_trans zero_lt_one hx
  have dx (i : ι) : v (x-a i) = v x := v.map_sub_eq_of_lt_left (by rwa [ha])
  have hit : ∃ i, v (y-b i) < 1 := by
    by_contra! hn
    have small : v (∑ i, h i*(x-a i)) < v x := by
      apply v.map_sum_lt posx.ne'
      intro i _
      have hi : v (h i) < 1 := by
        apply hw.far
        rw [dx]
        exact hx.trans_le (le_mul_of_one_le_right posx.le (hn i))
      rw [v.map_mul, dx, mul_comm]
      exact mul_lt_of_lt_one_right posx hi
    exact small.ne (congrArg v fx.symm)
  obtain ⟨i,hi⟩ := hit
  have others (j : ι) (hne : i ≠ j) : v (y-b j) = 1 := apart v (hsep i j hne) hi
  have small (j : ι) (hne : i ≠ j) : v (h j) < 1 := by
    apply hw.far
    rwa [dx, others j hne, mul_one]
  have hi' : v (h i) ≤ 1 := by
    have rest : v (∑ j ∈ univ.erase i, h j*(x-a j)) ≤ v x := by
      apply v.map_sum_le
      intro j hj
      rw [v.map_mul, dx, mul_comm]
      exact mul_le_of_le_one_right posx.le (small j (mem_erase.mp hj).1.symm).le
    have bound := v.map_sub_le (le_refl (v x)) rest
    have id : x - (∑ j ∈ univ.erase i, h j*(x-a j)) = h i*(x-a i) :=
      sub_eq_of_eq_add' (fx.trans (sum_erase_add univ _ (mem_univ i)).symm)
    rw [id, v.map_mul, dx] at bound
    exact le_of_not_gt fun H => (lt_mul_of_one_lt_left posx H).not_ge bound
  have sy : v (∑ j, h j*(y-b j)) < 1 := by
    apply v.map_sum_lt one_ne_zero
    intro j _
    rw [v.map_mul]
    by_cases hj : i = j
    · subst j
      exact (mul_le_of_le_one_left zero_le hi').trans_lt hi
    · rw [others j hj, mul_one]
      exact small j hj
  have hy : v y = 1 := (v.map_eq_of_sub_lt (x := b i) (by rwa [hb])).trans (hb i)
  exact sy.ne ((congrArg v fy.symm).trans hy)

/-- Pick a largest multiplier. If y is close to its site, the x force
summand strictly dominates all others. -/
lemma dominant (hw : Weights v x y a b h)
    (ha : ∀ i, v (a i) = 1) (hsa : ∀ i j, i ≠ j → v (a i-a j) = 1)
    (hsb : ∀ i j, i ≠ j → v (b i-b j) = 1)
    (fx : x = ∑ i, h i*(x-a i)) (hx : v x ≤ 1)
    (i : ι) (hmax : ∀ j, v (h j) ≤ v (h i)) (hi : v (y-b i) < 1) : False := by
  classical
  have dx (j : ι) : v (x-a j) ≤ 1 := v.map_sub_le hx (ha j).le
  have big : 1 < v (h i*(x-a i)) := by
    have huge := hw.near i ((mul_le_of_le_one_left zero_le (dx i)).trans_lt hi)
    rw [v.map_mul]
    rw [← mul_assoc] at huge
    exact huge.trans_le (mul_le_of_le_one_right zero_le hi.le)
  have eq : v (∑ j, h j*(x-a j)) = v (h i*(x-a i)) := by
    apply v.map_sum_eq_of_lt (mem_univ i)
    intro j hj
    have hne : j ≠ i := by simpa using hj
    rcases (dx j).lt_or_eq with hj' | hj'
    · have hit := apart v (hsa j i hne) hj'
      rw [v.map_mul, v.map_mul, hit, mul_one]
      rw [v.map_mul, hit, mul_one] at big
      exact (mul_le_mul_left (hmax j) _).trans_lt
        (mul_lt_of_lt_one_right (zero_lt_one.trans big) hj')
    · have unit := hw.unit j (by rw [hj', apart v (hsb i j hne.symm) hi, one_mul])
      rw [v.map_mul, unit, hj', one_mul]
      exact big
  exact big.not_ge (eq.symm.trans_le ((congrArg v fx.symm).trans_le hx))

theorem unit_distances (hw : Weights v x y a b h)
    (ha : ∀ i, v (a i) = 1) (hb : ∀ i, v (b i) = 1)
    (hsa : ∀ i j, i ≠ j → v (a i-a j) = 1) (hsb : ∀ i j, i ≠ j → v (b i-b j) = 1)
    (fx : x = ∑ i, h i*(x-a i)) (fy : y = ∑ i, h i*(y-b i))
    (hx : v x ≤ 1) (hy : v y ≤ 1) (k : ι) : v (x-a k)*v (y-b k) = 1 := by
  have dx (i : ι) := v.map_sub_le hx (ha i).le
  have dy (i : ι) := v.map_sub_le hy (hb i).le
  have bound (i : ι) : v (x-a i)*v (y-b i) ≤ 1 :=
    (mul_le_of_le_one_right zero_le (dy i)).trans (dx i)
  apply (bound k).eq_of_not_lt
  intro hsmall
  have hk := (hw.near k hsmall).trans_le (mul_le_of_le_one_right zero_le (bound k))
  obtain ⟨i,_,hmax⟩ := univ.exists_max_image (fun j => v (h j)) ⟨k,mem_univ k⟩
  have H (j : ι) : v (h j) ≤ v (h i) := hmax j (mem_univ j)
  rcases (dy i).lt_or_eq with hbi | hbi
  · exact dominant v hw ha hsa hsb fx hx i H hbi
  rcases (dx i).lt_or_eq with hai | hai
  · exact dominant v (hw.swap v) hb hsb hsa fy hy i H hai
  exact (hk.trans_le (H k)).ne' (hw.unit i (by rw [hai,hbi,one_mul]))

/-- A solution with all parameter factors of Δ units extends over the
valuation ring, including the inverses of every distance variable. -/
theorem extend_solution (p q : ι → ℕ) (m r : ι → K)
    (hp : ∀ i, q i < p i) (hq : ∀ i, 0 < q i)
    (hm : ∀ i, v (m i) = 1) (ha : ∀ i, v (a i) = 1) (hb : ∀ i, v (b i) = 1)
    (hsa : ∀ i j, i ≠ j → v (a i-a j) = 1) (hsb : ∀ i j, i ≠ j → v (b i-b j) = 1)
    (hr : ∀ i, r i ≠ 0) (hd : ∀ i, r i ^ q i = (x-a i)*(y-b i))
    (fx : x = ∑ i, m i / r i ^ p i * (x-a i))
    (fy : y = ∑ i, m i / r i ^ p i * (y-b i)) :
    v x ≤ 1 ∧ v y ≤ 1 ∧ ∀ i, v (r i) = 1 := by
  have hw := power_weights v p q m r hp hq hm hr hd
  have hx := bounded_position v hw ha hb hsb fx fy
  have hy := bounded_position v (hw.swap v) hb ha hsa fy fx
  refine ⟨hx,hy,fun i => ?_⟩
  have H := unit_distances v hw ha hb hsa hsb fx fy hx hy i
  rw [← v.map_mul, ← hd i, v.map_pow] at H
  rcases lt_trichotomy (v (r i)) 1 with h | h | h
  · exact False.elim ((pow_lt_one₀ zero_le h (hq i).ne').ne H)
  · exact h
  · exact False.elim ((one_lt_pow₀ h (hq i).ne').ne H.symm)

#print axioms extend_solution
end Mixed
