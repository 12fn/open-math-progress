import DInputs
open Real
namespace HeightSwitch.Uniform
noncomputable section
open _root_.HeightSwitch.Bounds

def bias0 (s : ℝ) := shiftQ s - 5/2*s

structure State (s : ℝ) (n h : ℕ) : Prop where
  sharp : Sharp s (width n) (h+2)
  ref : |bias0 s| ≤ 8
  close : |scaled s n h| ≤ 1
  lo : 1 ≤ h
  hi : h < n

def centerVal (s a r : ℝ) := exp (-(a^2*s))/exp (-s)*central a r s (bias0 s)
def bound (s a : ℝ) := sharpWeight a/exp (-s)*(base a)^114

lemma sample_error {s m L a r e : ℝ}
    (h : Sharp s m L) (hw : |bias0 s| ≤ 8) (hd : |(L^2-s*m)-bias0 s| ≤ m⁻¹)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hm' : (base a)^21 ≤ m) (he : |e| ≤ (3*a^2)^4) :
    m * |normalizeAt s m*((sample m⁻¹ e (qarg m (a*L+r))+
        sample m⁻¹ e (qarg m (a*L-r)))/2-localApprox s m L a r)-centerVal s a r| ≤ bound s a := by
  have hm : 0 < m := by linarith [h.mmin]
  let z := a^2*s
  let b := bArg a r (L^2-s*m)
  let c := 2*a*L*r/m
  let D := 4*z*r^2
  let T := tArg a r (L^2-s*m)
  have hc : c^2 = m⁻¹*(D+m⁻¹*T) := by
    dsimp [c,D,T,z,tArg]
    field_simp
    ring
  obtain ⟨R,hR,hr'⟩ := accurate_pair (inputs ha hr h.sl h.sr h.near hw hd hm' he) hc
  have hp : qarg m (a*L+r) = z+b*m⁻¹+c := by
    unfold qarg
    dsimp [z,b,c,bArg]
    field_simp
    ring
  have hq : qarg m (a*L-r) = z+b*m⁻¹-c := by
    unfold qarg
    dsimp [z,b,c,bArg]
    field_simp
    ring
  have hlocal : localApprox s m L a r = localX z m⁻¹ b D := by
    unfold localApprox drift localTerm localX
    dsimp [D,b,z,bArg]
    ring
  rw [hp,hq,hlocal,hr',add_sub_cancel_left]
  have heq : normalizeAt s m * (exp (-z)*(m⁻¹)^2*R) - centerVal s a r =
      exp (-z)/exp (-s)*(R-central a r s (bias0 s)) := by
    unfold normalizeAt centerVal z
    field_simp
  rw [heq,abs_mul,abs_of_pos (by positivity : 0 < exp (-z)/exp (-s))]
  have hh : exp (-z)/exp (-s) ≤ sharpWeight a/exp (-s) := by
    gcongr
    exact h.weight
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hh hR (abs_nonneg _)
    (by unfold sharpWeight; positivity)) hm.le).trans ?_
  unfold bound
  apply le_of_eq
  field_simp

lemma pair_error {n k l : ℕ} {s L a r : ℝ}
    (h : Sharp s (width n) L) (hw : |bias0 s| ≤ 8) (hd : |(L^2-s*width n)-bias0 s| ≤ (width n)⁻¹)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hr' : 2 ≤ a ∨ r = 0) (hm : (base a)^21 ≤ width n)
    (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    width n * |normalizeAt s (width n)*((kernel n k+kernel n l)/2-
      localApprox s (width n) L a r)-centerVal s a r| ≤ bound s a := by
  have ha' : 36*(3*a^2) ≤ width n := by
    have hb := base_bound ha
    have hv := pow_le_pow_right₀ (by linarith : 1 ≤ base a) (by decide : 2 ≤ 21)
    unfold base at hb hv hm
    nlinarith only [hb,hv,hm]
  have hc : 3 ≤ 3*a^2 := by nlinarith
  have hp : 3 ≤ (3*a^2)^2 := by nlinarith
  have hs : 3 ≤ (3*a^2)^4 := by rw [show 4 = 2*2 by rfl, pow_mul]; nlinarith only [hp]
  have e1 := sample_error h hw hd ha hr hm (e := -(3*a^2)^4/20-1) (by rw [abs_le]; constructor <;> linarith)
  have e2 := sample_error h hw hd ha hr hm (e := (3*a^2)^2) (by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_right₀ (by linarith) (by decide))
  rw [← hk,← hl] at e1 e2
  have ht := real_pair_sandwich h rfl ha ha' hr hr' hk hl
  have hn := width_pos n
  have hu : 0 ≤ normalizeAt s (width n) := by unfold normalizeAt; positivity
  have aux {u v y t b : ℝ} (h₁ : width n*|normalizeAt s (width n)*(u-t)-b| ≤ bound s a)
      (h₂ : width n*|normalizeAt s (width n)*(v-t)-b| ≤ bound s a)
      (h₃ : u ≤ y ∧ y ≤ v) :
      width n*|normalizeAt s (width n)*(y-t)-b| ≤ bound s a := by
    rw [← abs_of_pos hn,← abs_mul,abs_le,abs_of_pos hn] at h₁ h₂ ⊢
    constructor <;> linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃.1 (mul_nonneg hn.le hu),
      mul_le_mul_of_nonneg_left h₃.2 (mul_nonneg hn.le hu)]
  exact ht.elim (aux e1 e2) (aux e2 e1)
end
end HeightSwitch.Uniform
