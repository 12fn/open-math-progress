import Dual
namespace Pent
noncomputable section

def reflect (a : Square) : Square := ⟨-a.x, a.y, a.c, -a.s⟩
def turn (a : Square) : Square :=
  ⟨(-a.x+r*a.y)/G, (-r*a.x-a.y)/G, (-a.c-r*a.s)/G, (r*a.c-a.s)/G⟩

lemma reflectF (a : Square) (u v : ℝ) : F (reflect a) u v = F a (-u) v := by
  simp only [F, reflect, spanQ]
  rw [show u*a.c - v*(-a.s) = -(-u*a.c - v*a.s) by ring, abs_neg,
      show u*(-a.s)+v*a.c = -u*a.s+v*a.c by ring]
  ring

lemma reflectLen (a : Square) : sideLen (reflect a) = sideLen a := by
  simp [sideLen, reflect]

lemma reflectIn {a : Square} (ha : Inside a) : Inside (reflect a) := by
  constructor <;> rw [reflectF] <;> try simp only [neg_zero, neg_neg]
  · exact ha.base
  · exact ha.right
  · exact ha.left
  · exact ha.roofR
  · exact ha.roofL

lemma turnF (a : Square) (u v : ℝ) :
    G*F (turn a) u v = F a (-u-r*v) (r*u-v) := by
  have h := Gp
  simp only [F, turn, spanQ]
  rw [mul_add G (_ + _) (_ + _), mul_add G (|_|) (|_|),
      ← abs_of_pos h, ← abs_mul, ← abs_mul, abs_of_pos h]
  congr 1
  · field_simp
    ring
  · congr 1
    · congr 1
      field_simp
      ring
    · congr 1
      field_simp
      ring

lemma turnLen (a : Square) : sideLen (turn a) = sideLen a := by
  have h := Gp
  simp only [sideLen, turn]
  congr 2
  field_simp
  rw [G2]
  ring

lemma turnIn {a : Square} (ha : Inside a) : Inside (turn a) := by
  have pos := rp
  have rpp : 0 ≤ r+p := by linarith [p0]
  constructor <;> apply le_of_mul_le_mul_left _ Gp <;> rw [turnF]
  · simp only [neg_zero, mul_zero, mul_neg, mul_one, zero_sub, neg_neg]
    exact ha.roofR
  · rw [show -(-1)-r*(-p) = G*1 by linarith [GE],
        show r*(-1)- -p = G*(-p) by linarith [mir], scale a 1 (-p) G Gp.le]
    exact mul_le_mul_of_nonneg_left ha.right Gp.le
  · rw [show -1-r*(-p) = (r+p)*(-r) by linarith [pEq],
        show r*1- -p = (r+p)*1 by ring, scale a (-r) 1 (r+p) rpp]
    calc
      _ ≤ (r+p)*T := mul_le_mul_of_nonneg_left ha.roofL rpp
      _ = G*D := by unfold T D; ring
  · rw [show -(-r)-r*1 = G^2*0 by ring,
        show r*(-r)-1 = G^2*(-1) by linarith [G2], scale a 0 (-1) (G^2) (sq_nonneg _)]
    calc
      _ ≤ G^2*R := mul_le_mul_of_nonneg_left ha.base (sq_nonneg _)
      _ = G*T := by unfold T; ring
  · rw [show -r-r*1 = 2*r*(-1) by ring,
        show r*r-1 = 2*r*(-p) by linarith [pEq], scale a (-1) (-p) (2*r) (by positivity)]
    calc
      _ ≤ 2*r*D := mul_le_mul_of_nonneg_left ha.left (by positivity)
      _ = G*T := by
        unfold D T
        linarith only [congrArg (· * R) pEq, congrArg (· * R) G2]

lemma turnSep {a b : Square} {u v : ℝ} (hs : Sep a b u v) :
    Sep (turn b) (turn a) (u-r*v) (r*u+v) := by
  unfold Sep at hs ⊢
  apply le_of_mul_le_mul_left _ Gp
  have e : ∀ q : ℝ, G^2*q = (1+r^2)*q := fun q => by rw [G2]
  rw [mul_add, turnF, turnF, mul_zero,
    show -(u-r*v)-r*(r*u+v) = G^2*(-u) by rw [e]; ring,
    show r*(u-r*v)-(r*u+v) = G^2*(-v) by rw [e]; ring,
    show -(-(u-r*v))-r*(-(r*u+v)) = G^2*u by rw [e]; ring,
    show r*(-(u-r*v))- -(r*u+v) = G^2*v by rw [e]; ring,
    scale b _ _ _ (sq_nonneg G), scale a _ _ _ (sq_nonneg G), add_comm, ← mul_add]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg G) hs

end
end Pent
