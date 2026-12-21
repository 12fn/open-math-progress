import Valuation

/-! Growth estimates needed for extension over a valuation ring.
The valuation is multiplicative and integral elements have value at most one. -/
namespace External
open Finset Mixed

variable {K Γ ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ)

/-- First use x as the dominant coordinate. Repeat with the rows exchanged. -/
structure Estimates (x y F G : K) (b : ι → K) (k : ℕ) : Prop where
  integral : v x ≤ 1 → v y ≤ 1 → v F ≤ 1
  upper : 1 < v x → v y ≤ v x → v F ≤ v x ^ (k+1)
  leading : 1 < v x → v y ≤ v x → v F < v x → v G < v x → False
  site : 1 < v x → v y ≤ v x → ∀ i, v (y-b i) < 1 → v x ^ k ≤ v G

variable {x y F G : K} {a b h : ι → K} {k : ℕ} [Fintype ι]

lemma no_pole (hw : Weights v x y a b h)
    (ha : ∀ i, v (a i) = 1) (hb : ∀ i, v (b i) = 1)
    (hsep : ∀ i j, i ≠ j → v (b i-b j) = 1)
    (fx : F = ∑ i, h i*(x-a i)) (fy : G = ∑ i, h i*(y-b i))
    (e : Estimates v x y F G b k) (hxy : v y ≤ v x) : v x ≤ 1 := by
  classical
  by_contra! hx
  have posx := lt_trans zero_lt_one hx
  have dx (i : ι) : v (x-a i) = v x := v.map_sub_eq_of_lt_left (by rwa [ha])
  have hit : ∃ i, v (y-b i) < 1 := by
    by_contra! hn
    have small (i : ι) : v (h i) < 1 := by
      apply hw.far
      rw [dx]
      exact hx.trans_le (le_mul_of_one_le_right posx.le (hn i))
    apply e.leading hx hxy
    · rw [fx]
      apply v.map_sum_lt posx.ne'
      intro i _
      rw [v.map_mul, dx, mul_comm]
      exact mul_lt_of_lt_one_right posx (small i)
    · rw [fy]
      apply v.map_sum_lt posx.ne'
      intro i _
      rw [v.map_mul]
      exact (mul_le_mul_right (v.map_sub_le hxy ((hb i).le.trans hx.le)) _).trans_lt
        (mul_lt_of_lt_one_left posx (small i))
  obtain ⟨i,hi⟩ := hit
  have others (j : ι) (hne : i ≠ j) : v (y-b j) = 1 := apart v (hsep i j hne) hi
  have small (j : ι) (hne : i ≠ j) : v (h j) < 1 := by
    apply hw.far
    rwa [dx, others j hne, mul_one]
  have big := one_le_pow₀ hx.le (n := k)
  have hi' : v (h i) ≤ v x ^ k := by
    have rest : v (∑ j ∈ univ.erase i, h j*(x-a j)) ≤ v x ^ (k+1) := by
      apply v.map_sum_le
      intro j hj
      rw [v.map_mul, dx, pow_succ]
      exact mul_le_mul_left ((small j (mem_erase.mp hj).1.symm).le.trans big) _
    have bound := v.map_sub_le (e.upper hx hxy) rest
    have id : F - (∑ j ∈ univ.erase i, h j*(x-a j)) = h i*(x-a i) :=
      sub_eq_of_eq_add' (fx.trans (sum_erase_add univ _ (mem_univ i)).symm)
    rw [id, v.map_mul, dx, pow_succ] at bound
    exact le_of_mul_le_mul_right bound posx
  have sy : v (∑ j, h j*(y-b j)) < v x ^ k := by
    apply v.map_sum_lt (pow_pos posx k).ne'
    intro j _
    rw [v.map_mul]
    by_cases hj : i = j
    · subst j
      exact (mul_le_mul_left hi' _).trans_lt (mul_lt_of_lt_one_right (pow_pos posx _) hi)
    · rw [others j hj, mul_one]
      exact (small j hj).trans_le big
  rw [← fy] at sy
  exact sy.not_ge (e.site hx hxy i hi)

/-- Pick a largest multiplier. If y is close to its site, the x force
summand strictly dominates all others. -/
lemma largest_term (hw : Weights v x y a b h)
    (ha : ∀ i, v (a i) = 1) (hsa : ∀ i j, i ≠ j → v (a i-a j) = 1)
    (hsb : ∀ i j, i ≠ j → v (b i-b j) = 1)
    (fx : F = ∑ i, h i*(x-a i)) (hx : v x ≤ 1) (hF : v F ≤ 1)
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
  exact big.not_ge (eq.symm.trans_le ((congrArg v fx.symm).trans_le hF))

theorem no_collision (hw : Weights v x y a b h)
    (ha : ∀ i, v (a i) = 1) (hb : ∀ i, v (b i) = 1)
    (hsa : ∀ i j, i ≠ j → v (a i-a j) = 1) (hsb : ∀ i j, i ≠ j → v (b i-b j) = 1)
    (fx : F = ∑ i, h i*(x-a i)) (fy : G = ∑ i, h i*(y-b i))
    (hx : v x ≤ 1) (hy : v y ≤ 1) (hF : v F ≤ 1) (hG : v G ≤ 1) (k : ι) : v (x-a k)*v (y-b k) = 1 := by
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
  · exact largest_term v hw ha hsa hsb fx hx hF i H hbi
  rcases (dx i).lt_or_eq with hai | hai
  · exact largest_term v (hw.swap v) hb hsb hsa fy hy hG i H hai
  exact (hk.trans_le (H k)).ne' (hw.unit i (by rw [hai,hbi,one_mul]))

/-- A solution with all parameter factors of Δ units extends over the
valuation ring, including the inverses of every distance variable. -/
theorem extend_solution (p q : ι → ℕ) (m r : ι → K)
    (hp : ∀ i, q i < p i) (hq : ∀ i, 0 < q i)
    (hm : ∀ i, v (m i) = 1) (ha : ∀ i, v (a i) = 1) (hb : ∀ i, v (b i) = 1)
    (hsa : ∀ i j, i ≠ j → v (a i-a j) = 1) (hsb : ∀ i j, i ≠ j → v (b i-b j) = 1)
    (ex : Estimates v x y F G b k) (ey : Estimates v y x G F a k)
    (hr : ∀ i, r i ≠ 0) (hd : ∀ i, r i ^ q i = (x-a i)*(y-b i))
    (fx : F = ∑ i, m i / r i ^ p i * (x-a i))
    (fy : G = ∑ i, m i / r i ^ p i * (y-b i)) :
    v x ≤ 1 ∧ v y ≤ 1 ∧ ∀ i, v (r i) = 1 := by
  have hw := power_weights v p q m r hp hq hm hr hd
  have h1 := no_pole v hw ha hb hsb fx fy ex
  have h2 := no_pole v (hw.swap v) hb ha hsa fy fx ey
  have hxy : v x ≤ 1 ∧ v y ≤ 1 := by
    rcases le_total (v y) (v x) with h|h
    · exact ⟨h1 h,h.trans (h1 h)⟩
    · exact ⟨h.trans (h2 h),h2 h⟩
  obtain ⟨hx,hy⟩ := hxy
  refine ⟨hx,hy,fun i => ?_⟩
  have H := no_collision v hw ha hb hsa hsb fx fy hx hy (ex.integral hx hy) (ey.integral hy hx) i
  rw [← v.map_mul, ← hd i, v.map_pow] at H
  rcases lt_trichotomy (v (r i)) 1 with h | h | h
  · exact False.elim ((pow_lt_one₀ zero_le h (hq i).ne').ne H)
  · exact h
  · exact False.elim ((one_lt_pow₀ h (hq i).ne').ne H.symm)

#print axioms extend_solution
end External
