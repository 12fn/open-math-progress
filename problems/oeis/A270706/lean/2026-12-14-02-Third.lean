import Slope
namespace A270706
namespace Curve
noncomputable section
variable {N X σ : ℝ} (a b c d : Pt N X σ)

lemma slope₁_bounds (hs : -1 ≤ σ ∧ σ ≤ 1) :
    0 ≤ slope₁ a b ∧ slope₁ a b ≤ 4*X := by
  obtain ⟨h1,h2⟩ := g₁_bound hs a.bounds b.bounds
  have h := a.pos
  have h' := b.pos
  have hx : 0 ≤ X := by linarith [a.bounds]
  rw [slope₁]
  refine ⟨div_nonneg h1 (by positivity),(div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right (add_le_add a.minY b.minY) hx,
    show 0 ≤ X^3 by positivity]

lemma slope₂_bounds (hs : -1 ≤ σ ∧ σ ≤ 1) :
    0 ≤ slope₂ a b c ∧ slope₂ a b c ≤ 7 := by
  obtain ⟨h1,h2⟩ := g₂_bound hs a.bounds b.bounds c.bounds
  obtain ⟨ha,ha'⟩ := slope₁_bounds a b hs
  obtain ⟨hb,hb'⟩ := slope₁_bounds b c hs
  have h := a.pos
  have h' := c.pos
  have hx : 0 ≤ X := by linarith [a.bounds]
  rw [slope₂]
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [mul_le_mul ha' hb' hb (by positivity),a.minY,c.minY]

lemma slope₃_bounds (hs : -1 ≤ σ ∧ σ ≤ 1) :
    0 < slope₃ a b c d ∧ slope₃ a b c d ≤ 10/X := by
  obtain ⟨h1,h2⟩ := g₃_bound hs a.bounds b.bounds c.bounds d.bounds
  obtain ⟨ha,ha'⟩ := slope₁_bounds a b hs
  obtain ⟨hb,hb'⟩ := slope₁_bounds c d hs
  obtain ⟨hc,hc'⟩ := slope₂_bounds a b c hs
  obtain ⟨hd,hd'⟩ := slope₂_bounds b c d hs
  have h := a.pos
  have h' := d.pos
  have hx : 0 < X := by linarith [a.bounds]
  rw [slope₃]
  refine ⟨by positivity,(div_le_div_iff₀ (by positivity) hx).mpr ?_⟩
  have he := add_le_add (add_le_add h2 (mul_le_mul ha' hd' hd (by positivity)))
    (mul_le_mul hc' hb' hb (by norm_num))
  nlinarith [mul_le_mul_of_nonneg_right he hx.le,a.minY,d.minY]

def whole (x : ℝ) := ∃ z : ℤ, (z:ℝ) = x

lemma whole.sub {x y : ℝ} (h : whole x) (g : whole y) : whole (x-y) := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  exact ⟨i-j,by push_cast; rfl⟩

lemma whole.mul {x y : ℝ} (h : whole x) (g : whole y) : whole (x*y) := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  exact ⟨i*j,by push_cast; rfl⟩

def lattice := whole a.x ∧ whole a.y

def det₂ := (b.x-a.x)*(c.x-a.x)*(c.x-b.x)
def det₃ := (b.x-a.x)*(c.x-a.x)*(c.x-b.x)*(d.x-a.x)*(d.x-b.x)*(d.x-c.x)

lemma clear₂ (ha : lattice a) (hb : lattice b) (hc : lattice c) :
    whole (det₂ a b c * slope₂ a b c) := by
  rw [show det₂ a b c * slope₂ a b c =
    (b.x-a.x)*(b.y-c.y)-(c.x-b.x)*(a.y-b.y) by
      rw [←slope₁_eq b c,←slope₁_eq a b]
      unfold det₂
      linear_combination (b.x-a.x)*(c.x-b.x) * slope₂_eq a b c]
  exact ((hb.1.sub ha.1).mul (hb.2.sub hc.2)).sub ((hc.1.sub hb.1).mul (ha.2.sub hb.2))

lemma clear₃ (ha : lattice a) (hb : lattice b) (hc : lattice c) (hd : lattice d) :
    whole (det₃ a b c d * slope₃ a b c d) := by
  have e : det₃ a b c d * slope₃ a b c d =
      (b.x-a.x)*(c.x-a.x)*(det₂ b c d*slope₂ b c d) -
      (d.x-b.x)*(d.x-c.x)*(det₂ a b c*slope₂ a b c) := by
    unfold det₂ det₃
    linear_combination (b.x-a.x)*(c.x-a.x)*(c.x-b.x)*(d.x-b.x)*(d.x-c.x) * slope₃_eq a b c d
  rw [e]
  exact (((hb.1.sub ha.1).mul (hc.1.sub ha.1)).mul (clear₂ b c d hb hc hd)).sub
    (((hd.1.sub hb.1).mul (hd.1.sub hc.1)).mul (clear₂ a b c ha hb hc))

end
end Curve
end A270706
