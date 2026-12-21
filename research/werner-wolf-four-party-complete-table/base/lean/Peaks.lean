import Support
namespace Bell
noncomputable section

private lemma bounds {l r h : ℝ} (lo : l ≤ r) (hi : r ≤ h) (hl : 0 ≤ l) :
    l^2 ≤ r^2 ∧ r^2 ≤ h^2 ∧ l^3 ≤ r^3 ∧ r^3 ≤ h^3 := by
  have hr := hl.trans lo
  exact ⟨pow_le_pow_left₀ hl lo _,pow_le_pow_left₀ hr hi _,
    pow_le_pow_left₀ hl lo _,pow_le_pow_left₀ hr hi _⟩

private lemma iv {l h : ℝ} (f : ℝ → ℝ) (hc : Continuous f)
    (hl : l ≤ h) (ha : 0 ≤ f l) (hb : f h ≤ 0) :
    ∃ r ∈ Set.Icc l h, f r = 0 :=
  intermediate_value_Icc' hl hc.continuousOn ⟨hb,ha⟩

def a22 (x : ℝ) := 5-15*x+3*x^2+15*x^3
def b22 (x : ℝ) := 9+9*x-9*x^2-9*x^3
def f22 (r : ℝ) := -5-5*r+51*r^2-45*r^3
def I22 := Set.Icc (-0.24637 : ℝ) (-0.24635)

theorem root22 : ∃ r ∈ I22, f22 r = 0 := by
  apply iv f22 (by unfold f22; fun_prop) <;> norm_num [f22]

theorem peak22 {r : ℝ} (hr : r ∈ I22) (e : f22 r = 0) : Peak a22 b22 r := by
  obtain ⟨lo,hi⟩ := hr
  obtain ⟨l2,h2,l3,h3⟩ := bounds (neg_le_neg hi) (neg_le_neg lo) (by norm_num)
  let p := 15-6*r-45*r^2
  let q := 9-18*r-27*r^2
  refine ⟨by linarith, by linarith, ?_⟩
  intro x hx hy ax bx
  apply support (p := p) (q := q) (by unfold p; linarith) (by unfold q; linarith)
    (by unfold a22; linarith) (by unfold b22; linarith) ax bx
  · unfold a22 b22 p q
    unfold f22 at e
    linear_combination (-324-324*r+972*r^2+1620*r^3+648*r^4) * e
  · let t := 9*p-15*q
    let s := 9*p-3*q+2*r*t
    have ht : 0 ≤ s+t*x := by
      apply linePos hx hy (by norm_num) <;> unfold s t p q <;> linarith only [lo,hi,l2,h2,l3,h3]
    unfold a22 b22
    have lt := mul_nonneg (sq_nonneg (r-x)) ht
    unfold s t p q at lt
    unfold p q
    linear_combination lt

def a279 (x : ℝ) := 17-3*x-9*x^2+3*x^3
def f279 (r : ℝ) := 1-6*r+3*r^2
def I279 := Set.Icc (0.18349 : ℝ) 0.18351

theorem root279 : ∃ r ∈ I279, f279 r = 0 := by
  apply iv f279 (by unfold f279; fun_prop) <;> norm_num [f279]

theorem peak279 {r : ℝ} (hr : r ∈ I279) (e : f279 r = 0) : Peak a279 b22 r := by
  obtain ⟨lo,hi⟩ := hr
  obtain ⟨l2,h2,l3,h3⟩ := bounds lo hi (by norm_num)
  let p := 3+18*r-9*r^2
  let q := 9-18*r-27*r^2
  refine ⟨by linarith, by linarith, ?_⟩
  intro x hx hy ax bx
  apply support (p := p) (q := q) (by unfold p; linarith) (by unfold q; linarith)
    (by unfold a279; linarith) (by unfold b22; linarith) ax bx
  · unfold a279 b22 p q
    unfold f279 at e
    linear_combination (-1296-972*r+3888*r^2+4536*r^3-972*r^5) * e
  · let t := 9*p-3*q
    let s := 9*p+9*q+2*r*t
    have ht : 0 ≤ s+t*x := by
      apply linePos hx hy (by norm_num) <;> unfold s t p q <;> linarith only [lo,hi,l2,h2,l3,h3]
    have lt := mul_nonneg (sq_nonneg (r-x)) ht
    unfold s t p q at lt
    unfold a279 b22 p q
    linear_combination lt

def a319 (x : ℝ) := 1+3*x+3*x^2+x^3
def b319 (x : ℝ) := 25-9*x-21*x^2+5*x^3
def f319 (r : ℝ) := 4-17*r-49*r^2+31*r^3-5*r^4
def I319 := Set.Icc (0.16488 : ℝ) 0.16490

theorem root319 : ∃ r ∈ I319, f319 r = 0 := by
  apply iv f319 (by unfold f319; fun_prop) <;> norm_num [f319]

private lemma tail {x r : ℝ} (half : 1/2 ≤ x) (hi : x ≤ 1)
    (ax : 0 ≤ a319 x) (bx : 0 ≤ b319 x)
    (ar : 1.58 ≤ a319 r) (br : 22.96 ≤ b319 r) :
    score a319 b319 x ≤ score a319 b319 r := by
  have bound : 6*a319 x+3*b319 x ≤ 72 := by
    unfold a319 b319
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hi)]
  have c : Real.sqrt (8*a319 x) + Real.sqrt (8*b319 x) ≤ 17 := by
    apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
    have i := Real.sq_sqrt (show 0 ≤ 8*a319 x by positivity)
    have j := Real.sq_sqrt (show 0 ≤ 8*b319 x by positivity)
    linarith only [i,j,bound,sq_nonneg (2*Real.sqrt (8*a319 x)-Real.sqrt (8*b319 x))]
  have d : 3.5 ≤ Real.sqrt (8*a319 r) := by
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    rw [Real.sq_sqrt (by linarith : 0 ≤ 8*a319 r)]
    linarith
  have e : 13.5 ≤ Real.sqrt (8*b319 r) := by
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    rw [Real.sq_sqrt (by linarith : 0 ≤ 8*b319 r)]
    linarith
  unfold score
  linarith only [c,d,e]

theorem peak319 {r : ℝ} (hr : r ∈ I319) (e : f319 r = 0) : Peak a319 b319 r := by
  obtain ⟨lo,hi⟩ := hr
  obtain ⟨l2,h2,l3,h3⟩ := bounds lo hi (by norm_num)
  let p := 3+6*r+3*r^2
  let q := 9+42*r-15*r^2
  refine ⟨by linarith, by linarith, ?_⟩
  intro x hx hy ax bx
  rcases le_total (1/2) x with h|h
  · exact tail h hy ax bx (by unfold a319; linarith) (by unfold b319; linarith)
  apply support (p := p) (q := q) (by unfold p; linarith) (by unfold q; linarith)
    (by unfold a319; linarith) (by unfold b319; linarith) ax bx
  · unfold a319 b319 p q
    unfold f319 at e
    linear_combination (36+108*r+108*r^2+36*r^3) * e
  · let t := -5*p-q
    let s := 21*p-3*q+2*r*t
    have ht : 0 ≤ s+t*x := by
      apply linePos hx h (by norm_num) <;> unfold s t p q <;> linarith only [lo,hi,l2,h2,l3,h3]
    have lt := mul_nonneg (sq_nonneg (r-x)) ht
    unfold s t p q at lt
    unfold a319 b319 p q
    linear_combination lt

def a360 (x : ℝ) := 4+12*x-16*x^3
def b360 (x : ℝ) := 16-12*x^2+4*x^3
def f360 (r : ℝ) := 1-3*r-r^2+5*r^3
def I360 := Set.Icc (0.37380 : ℝ) 0.37382

theorem root360 : ∃ r ∈ I360, f360 r = 0 := by
  apply iv f360 (by unfold f360; fun_prop) <;> norm_num [f360]

theorem peak360 {r : ℝ} (hr : r ∈ I360) (e : f360 r = 0) : Peak a360 b360 r := by
  obtain ⟨lo,hi⟩ := hr
  obtain ⟨l2,h2,l3,h3⟩ := bounds lo hi (by norm_num)
  let p := 12-48*r^2
  let q := 24*r-12*r^2
  refine ⟨by linarith, by linarith, ?_⟩
  intro x hx hy ax bx
  apply support (p := p) (q := q) (by unfold p; linarith) (by unfold q; linarith)
    (by unfold a360; linarith) (by unfold b360; linarith) ax bx
  · unfold a360 b360 p q
    unfold f360 at e
    linear_combination (2304+6912*r+576*r^2-6912*r^3+2304*r^4) * e
  · let t := -4*p+16*q
    let s := 12*p+2*r*t
    have ht : 0 ≤ s+t*x := by
      apply linePos hx hy (by norm_num) <;> unfold s t p q <;> linarith only [lo,hi,l2,h2,l3,h3]
    have lt := mul_nonneg (sq_nonneg (r-x)) ht
    unfold s t p q at lt
    unfold a360 b360 p q
    linear_combination lt
end
end Bell
