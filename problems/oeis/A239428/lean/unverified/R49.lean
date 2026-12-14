import R48
namespace A239428.Harmonic
open A239428.Frequency A239428.Translates
open Finset Filter

def step (j : ℕ) := 2^(2*j)
def block (j : ℕ) := targets (step j)

theorem step_pos (j : ℕ) : 0 < step j := by unfold step; positivity

theorem step_tends : Tendsto step atTop atTop := by
  apply tendsto_atTop_mono (f := id) _ tendsto_id
  intro i
  have ht := Nat.lt_two_pow_self (n := 2*i)
  change i ≤ 2^(2*i)
  omega

theorem disjoint_blocks {i j : ℕ} (h : i < j) {x : ℕ} (hx : x ∈ block i)
    (hy : x ∈ block j) : False := by
  have ha : step i * 4 ≤ step j := by
    unfold step
    rw [show 4 = 2^2 by rfl,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₁ : x ≤ 6 * step i := (mem_Ioc.mp (mem_filter.mp hx).1).2
  have h₂ : 2*step j < x := (mem_Ioc.mp (mem_filter.mp hy).1).1
  omega

theorem grouped {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (hs : Summable f) :
    Summable (fun i => ∑ x ∈ block i, f x) := by
  let p : (Σ i, ↥(block i)) → ℕ := fun z => z.2.val
  have hi : Function.Injective p := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    change x.val=y.val at he
    have : i=j := by
      rcases lt_trichotomy i j with h|h|h
      · exact (disjoint_blocks h x.property (he.symm ▸ y.property)).elim
      · exact h
      · exact (disjoint_blocks h y.property (he ▸ x.property)).elim
    subst j
    congr 1
    exact Subtype.ext he
  have hh := ((summable_sigma_of_nonneg (f := f ∘ p) (fun _ => hf _)).mp
    (hs.comp_injective hi)).2
  simp only [Function.comp_apply,p,tsum_fintype] at hh
  simpa only [← Finset.attach_eq_univ,Finset.sum_attach] using hh

theorem many (M : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ n ∈ targets N, M < OMA.S_oeis_a239428.a n := by
  have hr : Tendsto (fun N => rank (Triple.order N)) atTop atTop :=
    tendsto_atTop_mono (f := Triple.order ∘ Triple.order) (fun i => Nat.le_succ (Triple.order (Triple.order i))) (Triple.order_tends.comp Triple.order_tends)
  filter_upwards [Triple.order_tends.eventually rank_small,hr.eventually
    (eventually_gt_atTop (2*M)),eventually_ge_atTop 1,Triple.order_tends.eventually
    (eventually_ge_atTop 1)] with N hk hr hn hh
  intro n ht
  have h₀ := (mem_filter.mp ht).2
  have h₁ := size_lower hn hk
  have h₂ := Nat.mul_lt_mul_of_pos_left hr
    (show 0 < 2048*(Triple.order N)^4 by positivity)
  by_contra! h
  linarith only [h₀,h₁,h₂,Nat.mul_le_mul_left (4096*(Triple.order N)^4) h]
end A239428.Harmonic
