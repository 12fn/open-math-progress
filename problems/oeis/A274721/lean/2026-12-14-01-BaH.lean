import BaG
namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}
open OMA.A274721.Near (bin norm_short poly poly_deg poly_eval poly_inj)
def integral (Q K : ℕ) (c : GaussianInt) : Matrix (Rows Q) (Col K) GaussianInt :=
  Matrix.of fun r i => match i with
    | .inl h => ((E r).choose h.val : GaussianInt)
    | .inr h => numerator c r * ((E r).choose h.val : GaussianInt)

def grid (n Q K : ℕ) (c : GaussianInt) : Matrix (Rows Q) (Col K) ℂ :=
  Matrix.of fun r i => match i with
    | .inl h => bin (E r) h.val
    | .inr h => osc n c r * bin (E r) h.val

def scaleCol (Q : ℕ) (c : GaussianInt) : Col K → ℂ := Sum.elim (fun _ => 1) (fun _ => ι (den Q c))

theorem integral_scale {c : GaussianInt} (sc : (J^n*c).im = -1) (hk : n = 128*Q)
    (r : Rows Q) (i : Col K) :
    ι (integral Q K c r i) = scaleCol Q c i * grid n Q K c r i := by
  cases i <;> simp [integral,grid,scaleCol,bin,map_natCast,num_id sc hk,mul_assoc]

theorem grid_inj {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hk : 0 < K ∧ K+72=36*Q) (hn : n = 128*Q)
    (x : Col K → ℂ) (hx : (grid n Q K c).mulVec x = 0) : x = 0 := by
  let a : Fin K → ℂ := fun i => x (.inl i)
  let b : Fin K → ℂ := fun i => x (.inr i)
  have rel : ∀ r : Rows Q, (poly a).eval (E r : ℂ) +
      osc n c r * (poly b).eval (E r : ℂ) = 0 := by
    intro r
    rw [poly_eval,poly_eval,Finset.mul_sum]
    have e := congrFun hx r
    simpa only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,grid,
      Matrix.of_apply,mul_assoc,Pi.zero_apply] using e
  obtain ⟨ha,hb⟩ := no_relation sc hk.2 (poly_deg a (by omega)) (poly_deg b (by omega)) rel
  funext j
  cases j with
  | inl i => exact congrFun (poly_inj a ha) i
  | inr i => exact congrFun (poly_inj b hb) i


theorem scale_ne (Q : ℕ) {c : GaussianInt} (sc : (J^n*c).im = -1) (i : Col K) :
    scaleCol Q c i ≠ 0 := by
  cases i with
  | inl => exact one_ne_zero
  | inr =>
    change ι (den Q _) ≠ 0
    simp only [den,map_mul,map_pow]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ pi_ne) (pow_ne_zero _ pibar_ne))
      (pow_ne_zero _ ((map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr
        (norm_short sc)))

theorem integral_inj {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hk : 0 < K ∧ K+72=36*Q) (hn : n = 128*Q)
    (x : Col K → ℂ) (hx : ((integral Q K c).map ι).mulVec x = 0) :
    x = 0 := by
  have a := grid_inj sc hk hn (fun i => scaleCol Q c i * x i) (by
    funext r
    have e := congrFun hx r
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,integral_scale sc hn] at e
    simp only [Matrix.mulVec,dotProduct]
    refine Eq.trans (Finset.sum_congr rfl ?_) e
    intro i _
    ring)
  funext i
  exact (mul_eq_zero.mp (congrFun a i)).resolve_left (scale_ne Q sc i)


end
end OMA.A274721.Bands
