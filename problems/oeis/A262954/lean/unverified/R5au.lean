import R5at
open OMA.S_oeis_a262954
namespace A262954
namespace Formula
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V : ℕ} {S T d : Finset ℕ}
variable {x y z u v t c W A η : ℝ} {h : Bool} {f : ℕ → ℝ}
variable {F : Pattern} {r₁ r₂ E₁ E₂ : ℝ}
open Linear (level)
variable {J : ℕ} {L : LocalWeights}
open Progressions (Plan Can Test reach initial factor quota prediction)

open Progressions (volume_hit volume_compare volume_same rate_le reach_div)
open Moments (seen signed rate_pos)
open Straight (w)
variable {C E : Finset (Finset ℕ)} {b₀ b₁ : ℕ → ℝ}

theorem Admits.weaken (ha : Admits h N A b₀) (hA : A ≤ x) (he : ∀ n, b₀ n ≤ b₁ n) :
    Admits h N x b₁ := by
  obtain ⟨C,hc⟩ := ha
  exact ⟨C,fun d hd => ⟨(hc.sizes d hd).1,(hc.sizes d hd).2.trans hA⟩,
    fun n => (hc.pos n).trans (he n),hc.onCube,fun n => (hc.onRate n).trans
      (mul_le_mul_of_nonneg_right (he n) (mul_pos (volume_pos ..) (B_pos ..)).le)⟩

def Has (h : Bool) (N : ℕ) (A r : ℝ) := Admits h N A (fun _ => r)

theorem Has.weaken (ha : Has h N A x) (hA : A ≤ t) (he : x ≤ y) : Has h N t y :=
  Admits.weaken ha hA (fun _ => he)

theorem Has.min (ha : Has h N A x) (hb : Has h N A y) : Has h N A (min x y) := by
  rcases le_total x y with hl|hl
  · rwa [min_eq_left hl]
  rwa [min_eq_right hl]

theorem Has.join (hp : N+1 ∈ primes (N+1))
    (ha : Has h N A x) (hb : Has (!h) N (A/↑(N+1)) y) :
    Has h (N+1) A (x+g (N+1)*y) := by
  have hy : 0 ≤ y := hb.choose_spec.pos 0
  exact (Admits.join hp ha hb).weaken le_rfl
    (fun n => add_le_add le_rfl (mul_le_mul_of_nonneg_right (rate_le hp n) hy))

theorem Has.skip (ha : Has h N A x) (hp : N+1 ∉ primes (N+1)) : Has h (N+1) A x :=
  Admits.skip ha hp

theorem zero_bound (A : ℝ) (N : ℕ) : Has false N A (1/B N) := by
  refine ⟨∅,by simp [OK],fun _ => div_nonneg zero_le_one (B_pos N).le,?_,?_⟩
  · intro f _ hf
    simp only [poly,sum_empty,sub_zero,dir,Bool.false_eq_true,if_false,neg_nonpos]
    exact prod_nonneg fun p _ => sub_nonneg.mpr (hf p)
  intro n
  simp only [poly,sum_empty,zero_sub,dir,Bool.false_eq_true,if_false,neg_neg]
  have := B_pos N
  exact le_of_eq (by field_simp)

theorem first (h : Bool) (N : ℕ) : Has h N (initial N) 0 := by
  refine ⟨(primes N).powerset,?_,fun _ => le_rfl,?_,?_⟩
  · intro d hd
    have hs := mem_powerset.mp hd
    refine ⟨hs,?_⟩
    rw [initial]
    exact_mod_cast prod_le_prod_of_subset_of_one_le hs (fun _ _ => Nat.zero_le _)
      (fun p hp _ => (mem_primes.mp hp).1.pos)
  · intro f _ _
    cases h <;> simp [poly_all,dir]
  intro n
  cases h <;> simp [poly_all,volume_eq,keep,dir]


open Progressions (initial_pos)
def Valid (Y N : ℕ) (c : ℝ) := ∀ (h : Bool) (W : ℝ), start h ≤ level c N W →
  Has h N (reach Y W) (allowance h c N W)

theorem Valid.first (Y : ℕ) (hc : 0 < c) : Valid Y Y c := by
  intro h W hx
  have hv := level_forces hc hx
  exact (Formula.first h Y).weaken (le_mul_of_one_le_right (initial_pos Y).le
    (Real.one_le_exp hv.le)) (pay_nn hc hx)

theorem Valid.skip (hn : Valid Y N c) (hp : N+1 ∉ primes (N+1)) :
    Valid Y (N+1) c := by
  intro h W hx
  simp only [Linear.level,B_skip hp] at hx
  simp only [allowance,Linear.level,B_skip hp]
  exact (hn h W hx).skip hp

theorem Valid.child (hn : Valid Y N c) (hc : 0 < c) (h : Bool) (w : ℝ)
    (hw : (start h:ℝ) ≤ level c N w + 25) :
    Has (!h) N (reach Y w) (charge h (level c N w) * (25/B N)) := by
  have ht := zero_bound (reach Y w) N
  have he : 1/25 * (25/B N) = 1/B N := by ring
  cases h
  · have ha : (start true:ℝ) ≤ level c N w := by
      norm_num [start] at hw ⊢
      linarith
    rw [charge,if_neg (by decide : ¬ false = true),charge_eq hc (level_forces hc ha)]
    exact hn true w ha
  rw [charge,if_pos rfl]
  split
  next hu =>
    have ha : (start false:ℝ) ≤ level c N w := by simpa [start] using hu
    rw [min_mul_of_nonneg _ _ (div_nonneg (by norm_num) (B_pos N).le),he,
      charge_eq hc (level_forces hc ha)]
    exact ht.min (hn false w ha)
  rw [he]
  exact ht

theorem Valid.step (hn : Valid Y N c) (hc : 0 < c)
    (hl : Real.log (N+1:ℕ) ≤ c*B N) : Valid Y (N+1) c := by
  by_cases hp : N+1 ∈ primes (N+1)
  · intro h W hx
    have hv := hx.trans (level_old hc hp hx)
    have hu := level_next hc hl W
    have hb := hn.child hc h _ (hv.trans hu)
    rw [reach_div (Nat.succ_pos N)] at hb
    exact (Has.join hp (hn h W hv) hb).weaken le_rfl (pay_step hc hp hx hu)
  exact hn.skip hp

theorem weighted (hy : 0 < Y) (hl : 100000*D ≤ Real.log Y) (hn : Y ≤ N) :
    Valid Y N (coeff Y) := by
  have hc := coeff_pos (by linarith [log_huge hl] : 0 < Real.log Y)
  induction N, hn using Nat.le_induction with
  | base => exact Valid.first Y hc
  | succ t ht ih => exact ih.step hc (scale_lo hy hl ht)

end
end Formula


end A262954
