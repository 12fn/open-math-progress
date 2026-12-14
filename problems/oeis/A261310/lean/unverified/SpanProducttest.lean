import SliceMass
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def spanCharge (S : Finset ℕ) (b : ℕ) := ∏ j ∈ S, gapHeight S b j
def spanDen (S : Finset ℕ) (b : ℕ) := ∏ j ∈ S, gapDet S b j
def spanProd (S : Finset ℕ) (b : ℕ) := ∏ j ∈ S, spanMass S b j

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem selected_det (S : Finset ℕ) {j : ℕ} (hj : j ∈ events b n) :
    0 < gapDet S b j ∧ gapDet S b j*g j < gapHeight S b j * spanMass S b j := by
  obtain ⟨⟨hl,hr⟩,_⟩ := mem_events.mp hj
  obtain ⟨hi,hij⟩ := previousAt_bound S hl
  obtain ⟨h1,h2,_⟩ := h.gap_equations hi hij hr
  refine ⟨h1,?_⟩
  dsimp only [gapDet,gapHeight,spanMass]
  have hd : denom (previousAt S b j) ≤ heightAfter (previousAt S b j) := Nat.le_add_right _ _
  rw [mul_add]
  have hh := Nat.mul_le_mul_right (drift (previousAt S b j + 1) j) hd
  have := denom_strict (previousAt S b j)
  omega

theorem spanDen_pos {S : Finset ℕ} (hs : S ⊆ events b n) :
    0 < spanDen S b := prod_pos fun _ hj => (h.selected_det _ (hs hj)).1

theorem span_product {S : Finset ℕ} (hs : S ⊆ events b n) :
    spanDen S b * (∏ j ∈ S, g j) ≤ spanCharge S b * spanProd S b := by
  have hv := prod_le_prod' (s:=S) (fun j hj => (h.selected_det S (hs hj)).2.le)
  rw [prod_mul_distrib,prod_mul_distrib] at hv
  exact hv

theorem span_product_strict {S : Finset ℕ} (hs : S ⊆ events b n) (he : S.Nonempty) :
    spanDen S b * (∏ j ∈ S, g j) < spanCharge S b * spanProd S b := by
  unfold spanDen spanCharge spanProd
  rw [←prod_mul_distrib,←prod_mul_distrib]
  exact prod_lt_prod_of_nonempty
    (fun i hi => Nat.mul_pos (h.selected_det S (hs hi)).1 (g_positive i))
    (fun i hi => (h.selected_det S (hs hi)).2) he

end Cycle

def splitBound (b n : ℕ) :=
  let m := logScale b
  let D := rareD b m
  let E := highRatio b n (4*m)
  (D+1)^K b n * (spanCharge E b * spanProd E b) ≤
    spanDen E b * (D^K b n * ((X b)^4 * restrictedWait b n m))

theorem Cycle.rare_of_split {b n : ℕ} (h : Cycle b n) (hs : splitBound b n) : rareBound b n := by
  let m := logScale b
  let E := highRatio b n (4*m)
  have he : E ⊆ events b n := filter_subset _ _
  apply Nat.le_of_mul_le_mul_left _ (h.spanDen_pos he)
  unfold rareBound
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ (h.span_product he)).trans hs

theorem of_split_bound (hf : ∀ b n, NarrowCycle b n → ¬adjustedBound b n → splitBound b n) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime :=
  of_rare fun b n h hn => h.chain.rare_of_split (hf b n h hn)

end ZeroSpacing

