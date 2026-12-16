import CoverBase4
namespace FourSquareRefinement.Sieve
open Finset BoxCount
variable {p : ℕ} [Fact p.Prime] {q Y : ℕ}

def top (p : ℕ) := 7*p/6
open scoped Classical in
noncomputable def factors (p : ℕ) : Finset ℕ :=
  (Icc 1 (top p)).filter (Eligible p)

omit [Fact p.Prime] in
lemma factor_iff : q ∈ factors p ↔ Eligible p q ∧ q≤top p := by
  classical
  rw [factors,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.1.pos,h.2⟩,h.1⟩⟩

lemma grid_cover : bad p ⊆ (factors p).biUnion (gridChart p) := by
  intro v hv
  obtain ⟨x,y,hl,hx,hy,hs⟩ := tightBad hv
  obtain ⟨q,hq,hd⟩ := normFactor x y hs
  have h₁ : 0 < x^2+y^2 := by
    by_contra! he
    have hz : x^2+y^2=0 := le_antisymm he (by positivity)
    exact hs ⟨0,by simp [hz]⟩
  have h₂ := Int.le_of_dvd h₁ hd
  have ht : q≤top p := by unfold top; omega
  obtain ⟨b,c,e,hX,hY,he⟩ := decompose hq.1 (generator_eq hq.2.1) hd
  have hq' : 0<(q:ℤ) := by exact_mod_cast hq.1.pos
  have hr : c^2+e^2≤(radius p q:ℤ) := by
    unfold radius
    rw [Int.natCast_ediv]
    apply (Int.le_ediv_iff_mul_le (by push_cast; positivity)).mpr
    push_cast
    linarith
  apply mem_biUnion.mpr
  refine ⟨q,factor_iff.mpr ⟨hq,ht⟩,?_⟩
  have hv' := in_grid hy b hX hY hr
  rwa [hx,mul_div_cancel_right₀ _ hy] at hv'

lemma grid_lower (hp : p%4=3) :
    (p:ℝ) ≤ 2*∑ q ∈ factors p, (3*(p:ℝ)/q+12) := by
  have hu : #(bad p) ≤ ∑ q ∈ factors p, #(gridChart p q) :=
    (card_le_card grid_cover).trans card_biUnion_le
  have hh := (manyBad hp).trans (Nat.mul_le_mul_left 2 hu)
  have hc : (p:ℝ) ≤ 2*∑ q ∈ factors p, (#(gridChart p q):ℝ) := by exact_mod_cast hh
  apply hc.trans
  exact mul_le_mul_of_nonneg_left (sum_le_sum (fun _ h => grid_size p (factor_iff.mp h).1.1.pos))
    (by norm_num)


end FourSquareRefinement.Sieve
