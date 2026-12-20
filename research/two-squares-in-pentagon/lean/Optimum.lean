import Pentagon
import Upper
namespace Pent
noncomputable section

def attainable : Set ℝ := {s | ∃ a b : Square, 0 < sideLen a ∧ 0 < sideLen b ∧
  tile a ⊆ unitPentagon ∧ tile b ⊆ unitPentagon ∧
  Disjoint (interior (tile a)) (interior (tile b)) ∧ s = sideLen a + sideLen b}

def stack (y w : ℝ) : Square := ⟨0,y+w-R,w,0⟩

lemma size {y w : ℝ} (hw : 0 ≤ w) : sideLen (stack y w) = 2*w := by
  simp [sideLen,stack,Real.sqrt_sq hw]

lemma fits {y w : ℝ} (hy : 0 ≤ y) (hw : 0 ≤ w) (hw' : w ≤ 1/2)
    (h : y+(2+r)*w ≤ R+T) : tile (stack y w) ⊆ unitPentagon := by
  rw [board_eq, inBoard]
  have hp := mul_nonneg p0 hw
  have hr := mul_nonneg rp.le hw
  have hpy := mul_nonneg p0 hy
  constructor <;> simp [F, spanQ, stack, abs_of_nonneg hw, abs_of_nonneg hp, abs_of_nonneg hr,
    side] <;> linarith

lemma disjointStack {w : ℝ} (hw : 0 ≤ w) :
    Disjoint (interior (tile (stack 0 (1/2)))) (interior (tile (stack 1 w))) := by
  have h : tile (stack 0 (1/2)) ⊆ Prod.snd ⁻¹' Set.Iic (1-R) := by
    intro q hq
    have e := wall hq 0 1
    norm_num [F,spanQ,stack] at e
    change q.2 ≤ 1-R
    linarith
  have h' := interior_mono h
  rw [← isOpenMap_snd.preimage_interior_eq_interior_preimage continuous_snd, interior_Iic] at h'
  refine Set.disjoint_left.mpr ?_
  intro q hq k
  have e : q.2 < 1-R := h' hq
  have f := wall (interior_subset k) 0 (-1)
  simp [F,spanQ,stack,abs_of_nonneg hw] at f
  linarith

lemma achieve : M ∈ attainable := by
  let w := (M-1)/2
  have hw : 0 < w := by unfold w; linarith [digits.1]
  have hw' : w ≤ 1/2 := by unfold w; linarith [digits.2]
  have e : 1+(2+r)*w = R+T := by unfold w; linarith [ME]
  have h : 0+(2+r)*(1/2) ≤ R+T := by
    have h₁ : 1.39 ≤ M := by linarith [digits.1]
    linarith only [ME, mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 2+r by linarith [rp]),rhi]
  have f : 0 ≤ (1:ℝ)/2 := by norm_num
  refine ⟨stack 0 (1/2),stack 1 w, ?_,?_,fits le_rfl f le_rfl h,
    fits zero_le_one hw.le hw' e.le,disjointStack hw.le, ?_⟩
  · rw [size f]; norm_num
  · rw [size hw.le]; positivity
  · rw [size f, size hw.le]; unfold w; ring

theorem optimum : IsGreatest attainable M := by
  refine ⟨achieve, ?_⟩
  rintro _ ⟨a,b,ha,hb,ia,ib,hd,rfl⟩
  rw [board_eq,inBoard] at ia ib
  exact upper ⟨ia,ib,separate ha hb hd⟩

theorem exact_result :
    IsGreatest attainable ((5+r^2)/(2*r*(2+r))) ∧
    1.39525645615498 < M ∧ M < 1.39525645615499 := by
  have e : M = (5+r^2)/(2*r*(2+r)) := by
    have h := rp
    apply (eq_div_iff (by positivity : 2*r*(2+r) ≠ 0)).mpr
    have g := htEq
    unfold G at g
    linarith only [g, congrArg (· * r) ME]
  exact ⟨e ▸ optimum, digits⟩

#print axioms Pent.optimum
#print axioms Pent.exact_result
end
end Pent
