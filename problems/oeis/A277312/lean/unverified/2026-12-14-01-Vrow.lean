import Ubudget
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def jump (R : ℕ) := 2^(60*R)
def repeatCount (R : ℕ) := 2^(10*R)
def rowQ (g t : ℕ) := g*t+1
def rowP (m g t : ℕ) := (g*m-carmichael m)*t+m

def RowHit (P : ℕ → ℕ → Prop) (m g t : ℕ) :=
  let q := rowQ g t
  let p := rowP m g t
  q.Prime ∧ p.Prime ∧ m*q < p^2 ∧ m*q - carmichael (m*q) = p ∧ P p (m*q)

open scoped Classical in
noncomputable def runHits (P : ℕ → ℕ → Prop) (R m g i : ℕ) :=
  (Ico (i*jump R) ((i+1)*jump R)).filter (RowHit P m g)

noncomputable def earlyHits (P : ℕ → ℕ → Prop) (R Y m g : ℕ) :=
  (Icc 1 (Y / (m*g*jump R))).biUnion fun i =>
    (firstTerms (repeatCount R) (runHits P R m g i)).image (rowP m g)

noncomputable def runOut (P : ℕ → ℕ → Prop) (R Y : ℕ) :=
  (Icc 1 Y ×ˢ Icc 1 Y).biUnion fun x : ℕ × ℕ => earlyHits P R Y x.1 x.2

lemma earlyHits_card (P : ℕ → ℕ → Prop) (R Y m g : ℕ) :
    (earlyHits P R Y m g).card * (m*g*jump R) ≤ Y * repeatCount R := by
  have hh : (earlyHits P R Y m g).card ≤ Y/(m*g*jump R) * repeatCount R := by
    refine card_biUnion_le.trans ?_
    refine (sum_le_sum (g:=fun _ => repeatCount R)
      (fun i _ => card_image_le.trans (firstTerms_le _ _))).trans_eq ?_
    simp [Nat.card_Icc]
  apply (Nat.mul_le_mul_right _ hh).trans
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)

lemma runOut_sum (P : ℕ → ℕ → Prop) (R Y : ℕ) :
    ((runOut P R Y).card:ℝ)*jump R ≤ Y*repeatCount R*(1+Real.log Y)^2 := by
  refine (mul_le_mul_of_nonneg_right (union_sum_real _ _) (Nat.cast_nonneg _)).trans ?_
  rw [sum_mul]
  refine le_trans (b:=∑ x ∈ Icc 1 Y ×ˢ Icc 1 Y, (Y:ℝ)*repeatCount R*
    ((x.1:ℝ)⁻¹*(x.2:ℝ)⁻¹)) ?_ ?_
  · refine sum_le_sum fun x hx => ?_
    obtain ⟨ha,hw⟩ := mem_product.mp hx
    have ha0 : 0 < x.1 := (mem_Icc.mp ha).1
    have hw0 : 0 < x.2 := (mem_Icc.mp hw).1
    rw [← mul_inv,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_assoc,mul_comm (jump R:ℝ)]
    exact_mod_cast earlyHits_card P R Y x.1 x.2
  rw [← mul_sum,sum_product]
  simp only [← mul_sum,← sum_mul]
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (inv_interval Y) (inv_interval Y) (by positivity) (by positivity))
    (by positivity)
#print axioms runOut_sum
end OMA.A277312
