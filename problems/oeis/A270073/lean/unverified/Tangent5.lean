import SplitMap5
namespace FourSquareRefinement.SplitConic

variable {F : Type} [Field F] {a h B x y t : F}
def slope (a B h : F) := (B-2*a*h)/(h^2+a^2)
def height (a B h : F) := a+h*slope a B h

lemma tangent (hd : h^2+a^2≠0) (B x : F) :
    (height a B h*x)^2=quad (a^2) B x (slope a B h*x) := by
  have e : slope a B h*(h^2+a^2)=B-2*a*h := div_mul_cancel₀ _ hd
  unfold height quad
  linear_combination x^2*slope a B h*e

lemma tangent_param (h2 : (2:F)≠0) (ha : a≠0) (hd : ∀ h : F, h^2+a^2≠0) :
    t^2=quad (a^2) B x y ↔
    ∃ h : F, y=slope a B h*x ∧ t^2=(height a B h*x)^2 := by
  constructor
  · intro he
    suffices hh : ∃ h, y=slope a B h*x by
      obtain ⟨h,rfl⟩ := hh
      exact ⟨h,rfl,he.trans (tangent (hd h) _ _).symm⟩
    by_cases hy : y=0
    · refine ⟨B/(2*a),?_⟩
      simp [hy,slope,mul_div_cancel₀ _ (mul_ne_zero h2 ha)]
    let h := (t-a*x)/y
    have ht : t=a*x+h*y := by rw [show h*y=t-a*x from div_mul_cancel₀ _ hy]; ring
    refine ⟨h,?_⟩
    rw [slope,div_mul_eq_mul_div,eq_div_iff (hd h)]
    apply mul_left_cancel₀ hy
    rw [ht] at he
    unfold quad at he
    linear_combination he
  rintro ⟨h,rfl,he⟩
  exact he.trans (tangent (hd h) _ _)

end FourSquareRefinement.SplitConic
