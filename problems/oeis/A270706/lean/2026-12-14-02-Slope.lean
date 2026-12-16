import Mathlib
namespace A270706
namespace Curve
noncomputable section

def g₁ (σ a b : ℝ) := 4*((a+σ)*(a^2+a*b+b^2)+b^3)
def g₂ (σ a b c : ℝ) := 4*((a+σ)*(a+b+c)+b^2+b*c+c^2)
def g₃ (σ a b c d : ℝ) := 4*(a+b+c+d+σ)

lemma g₁_bound {σ X a b : ℝ} (hs : -1 ≤ σ ∧ σ ≤ 1)
    (ha : 1 ≤ a ∧ a ≤ X) (hb : 1 ≤ b ∧ b ≤ X) :
    0 ≤ g₁ σ a b ∧ g₁ σ a b ≤ 28*X^3 := by
  have h1 : 0 ≤ a+σ := by linarith
  have h2 : a+σ ≤ 2*X := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hx : 0 ≤ X := by linarith
  unfold g₁
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ 4*((2*X)*(X^2+X*X+X^2)+X^3) := by gcongr <;> linarith
    _ = _ := by ring

lemma g₂_bound {σ X a b c : ℝ} (hs : -1 ≤ σ ∧ σ ≤ 1)
    (ha : 1 ≤ a ∧ a ≤ X) (hb : 1 ≤ b ∧ b ≤ X) (hc : 1 ≤ c ∧ c ≤ X) :
    0 ≤ g₂ σ a b c ∧ g₂ σ a b c ≤ 36*X^2 := by
  have h1 : 0 ≤ a+σ := by linarith
  have h2 : a+σ ≤ 2*X := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hx : 0 ≤ X := by linarith
  unfold g₂
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ 4*((2*X)*(X+X+X)+X^2+X*X+X^2) := by gcongr <;> linarith
    _ = _ := by ring

lemma g₃_bound {σ X a b c d : ℝ} (hs : -1 ≤ σ ∧ σ ≤ 1)
    (ha : 1 ≤ a ∧ a ≤ X) (hb : 1 ≤ b ∧ b ≤ X) (hc : 1 ≤ c ∧ c ≤ X)
    (hd : 1 ≤ d ∧ d ≤ X) :
    0 < g₃ σ a b c d ∧ g₃ σ a b c d ≤ 20*X := by
  unfold g₃; constructor <;> linarith

structure Pt (N X σ : ℝ) where
  x : ℝ
  y : ℝ
  bounds : 1 ≤ x ∧ x ≤ X
  minY : 4*X^2 ≤ y
  eqn : y^2 + 4*x^3*(x+σ) = N

variable {N X σ : ℝ} (a b c d : Pt N X σ)

def slope₁ := g₁ σ a.x b.x / (a.y+b.y)
def slope₂ := (g₂ σ a.x b.x c.x + slope₁ a b * slope₁ b c) / (a.y+c.y)
def slope₃ := (g₃ σ a.x b.x c.x d.x + slope₁ a b * slope₂ b c d +
  slope₂ a b c * slope₁ c d) / (a.y+d.y)

lemma Pt.pos : 0 < a.y := by
  have hx := a.bounds
  nlinarith [a.minY]

lemma slope₁_eq : (b.x-a.x)*slope₁ a b = a.y-b.y := by
  have h := a.pos
  have h' := b.pos
  unfold slope₁ g₁
  field_simp
  linear_combination b.eqn - a.eqn

lemma slope₂_eq : (c.x-a.x)*slope₂ a b c = slope₁ b c - slope₁ a b := by
  have hj (i j : Pt N X σ) : (i.y+j.y)*slope₁ i j = g₁ σ i.x j.x := by
    have h := i.pos
    have h' := j.pos
    rw [slope₁,mul_div_cancel₀ _ (by positivity)]
  have h := a.pos
  have h' := c.pos
  rw [slope₂,←mul_div_assoc,div_eq_iff (by positivity)]
  unfold g₂
  have h1 := hj a b
  have h2 := hj b c
  unfold g₁ at h1 h2
  linear_combination h1 - h2 + slope₁ b c * slope₁_eq a b + slope₁ a b * slope₁_eq b c

lemma slope₃_eq : (d.x-a.x)*slope₃ a b c d = slope₂ b c d - slope₂ a b c := by
  have hj (i j k : Pt N X σ) : (i.y+k.y)*slope₂ i j k =
      g₂ σ i.x j.x k.x + slope₁ i j * slope₁ j k := by
    have h := i.pos
    have h' := k.pos
    rw [slope₂,mul_div_cancel₀ _ (by positivity)]
  have h := a.pos
  have h' := d.pos
  rw [slope₃,←mul_div_assoc,div_eq_iff (by positivity)]
  have h1 := hj a b c
  have h2 := hj b c d
  unfold g₂ at h1 h2
  unfold g₃
  linear_combination h1 - h2 + slope₂ b c d * slope₁_eq a b +
    slope₂ a b c * slope₁_eq c d + slope₁ a b * slope₂_eq b c d + slope₁ c d * slope₂_eq a b c

end
end Curve
end A270706
