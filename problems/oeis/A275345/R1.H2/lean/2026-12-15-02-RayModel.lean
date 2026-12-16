import RayTail
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


def massAt (s r : Multiset ℕ) (B v : ℝ) (i : ℕ) :=
  rayLead s v i * unitPart (rayRate r B i)

def derivAt (s r : Multiset ℕ) (B v : ℝ) (i : ℕ) :=
  (sigPolyVal s (i+1):ℝ)*((((i+1:ℕ):ℝ)+1)*v^(i+1))*unitPart (rayRate r B i)

def rayMass (s r : Multiset ℕ) (B v : ℝ) (j : ℕ) :=
  ∑ i ∈ Finset.range j, massAt s r B v i

def rayD (s r : Multiset ℕ) (B v : ℝ) (j : ℕ) :=
  ∑ i ∈ Finset.range j, derivAt s r B v i

variable {l : Filter ℕ} {s r : Multiset ℕ} {B v z : ℝ} {u : ℕ → ℝ} {j p m : ℕ} [Fact p.Prime]

lemma ray_model (hl : l ≤ atTop) (hb : Clean p m B) (hz : B < z) (hu : z < 1)
    (hc : ∀ i < j, Clean p m (rayRate r B i))
    (ht : ∀ i < j, rayRate r B i = 1 ∨ rayRate r B i < z) (s : Multiset ℕ) (v : ℝ) :
    Model p m l z v (rayPoly s r B j) (rayMass s r B v j-1) (rayD s r B v j) := by
  have hlin : Model p m l z v (fun n x => 1-x*B^n) 1 0 := by
    have hh := Model.rate hl hb (r := z) (.inr hz) v
    rw [unitPart,if_neg (hz.trans hu).ne] at hh
    simpa using (Model.const p m l z v 1).sub ((Model.power p m l z v 0).mul hh)
  have hsum : Model p m l z v (fun n x => ∑ i ∈ Finset.range j, rayTerm s r B n x i)
      (rayMass s r B v j) (rayD s r B v j) := by
    apply Model.sum (F := fun i n x => rayTerm s r B n x i) (a := massAt s r B v)
      (b := derivAt s r B v)
    intro i hi
    have hx := Finset.mem_range.mp hi
    have hh := Model.rate hl (hc i hx) (ht i hx) v
    have h0 := (Model.const p m l z v (sigPolyVal s (i+1) : ℝ)).mul
        (Model.power p m l z v (i+1))
    simpa only [zero_mul,add_zero,zero_add,mul_zero,massAt,derivAt,rayLead,rayTerm]
      using h0.mul hh
  unfold rayPoly
  simpa only [zero_mul,zero_add,one_mul,sub_zero] using
    (hlin.mul hsum).sub (Model.const p m l z v 1)

lemma ray_positive (hv : 0 ≤ v) (he : rayMass s r B v j = 1) :
    0 < v ∧ 0 < rayD s r B v j := by
  have hl : rayMass s r B v j ≤ rayD s r B v j * v := by
    rw [rayMass,rayD,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [massAt,rayLead,derivAt,pow_succ v (i+1)]
    have hn : 0 ≤ unitPart (rayRate r B i) := by unfold unitPart;split <;> norm_num
    have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) (sigPolyVal s (i+1)))
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) (i+1)) (mul_nonneg (pow_nonneg hv (i+1))
        (mul_nonneg hn hv)))
    linarith
  have hd : 0 < rayD s r B v j * v := by linarith
  have hv' := lt_of_le_of_ne hv (fun hh => by rw [← hh,mul_zero] at hd;exact hd.false)
  exact ⟨hv',pos_of_mul_pos_left hd hv⟩

lemma rayD_fixed {N : ℕ} (hN : ∀ i ≥ N, rayRate r B i < 1) (hj : N ≤ j) :
    rayD s r B v j = rayD s r B v N := by
  symm
  apply Finset.sum_subset (Finset.range_mono hj)
  intro i hi hn
  rw [Finset.mem_range,not_lt] at hn
  rw [derivAt,unitPart,if_neg (hN i hn).ne,mul_zero]

end
end Granvik
