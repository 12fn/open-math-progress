import Check14
namespace OMA.A274721.Interpolation.Combination
noncomputable section
open Polynomial
variable {n d h s r k l D : ℕ} {c : GaussianInt} {P Q : ℂ[X]}

def IntegralAt (n d : ℕ) (P : ℂ[X]) : Prop :=
  ∀ c : GaussianInt, c ≠ 0 → ∃ u : GaussianInt, ι u = ι c ^ d * P.eval (delta n c)

theorem integral_zero (n d : ℕ) : IntegralAt n d 0 := by
  intro c _
  exact ⟨0,by simp⟩

theorem integral_const (n d : ℕ) (z : GaussianInt) : IntegralAt n d (C (ι z)) := by
  intro c _
  exact ⟨c^d*z, by simp⟩

theorem IntegralAt.add (hp : IntegralAt n d P) (hq : IntegralAt n d Q) :
    IntegralAt n d (P+Q) := by
  intro c hc
  obtain ⟨a,ha⟩ := hp c hc
  obtain ⟨b,hb⟩ := hq c hc
  exact ⟨a+b,by rw [map_add,ha,hb,eval_add,mul_add]⟩

theorem IntegralAt.mul (hp : IntegralAt n d P) (hq : IntegralAt n h Q) :
    IntegralAt n (d+h) (P*Q) := by
  intro c hc
  obtain ⟨a,ha⟩ := hp c hc
  obtain ⟨b,hb⟩ := hq c hc
  exact ⟨a*b,by rw [map_mul,ha,hb,eval_mul,pow_add];ring⟩

theorem IntegralAt.scale (z : GaussianInt) (hp : IntegralAt n d P) :
    IntegralAt n d (C (ι z)*P) := by
  simpa using (integral_const n 0 z).mul hp

theorem IntegralAt.raise (hp : IntegralAt n d P) (hd : d ≤ h) :
    IntegralAt n h P := by
  simpa [Nat.sub_add_cancel hd] using (integral_const n (h-d) 1).mul hp

theorem integral_sum {τ : Type} (t : Finset τ) (V : τ → ℂ[X])
    (hv : ∀ i ∈ t, IntegralAt n d (V i)) :
    IntegralAt n d (∑ i ∈ t, V i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using integral_zero n d
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (hv _ (Finset.mem_insert_self _ _)).add (ih fun j hj => hv _ (Finset.mem_insert_of_mem hj))

theorem integral_of_divisor {z : GaussianInt} (hz : z ≠ 0)
    (f : GaussianInt → GaussianInt)
    (he : ∀ c, c ≠ 0 → ι (f c) = ι c ^ d * P.eval (delta n c))
    (hd : ∀ c, c ≠ 0 → z ∣ f c) : IntegralAt n d (C (ι z)⁻¹ * P) := by
  intro c hc
  obtain ⟨u,hu⟩ := hd c hc
  have hm := he c hc
  rw [hu,map_mul] at hm
  have ne : ι z ≠ 0 := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr hz
  exact ⟨u,by rw [eval_mul,eval_C,← mul_assoc,mul_comm (ι c ^ d),mul_assoc,← hm,
    inv_mul_cancel_left₀ ne]⟩

end
end OMA.A274721.Interpolation.Combination
