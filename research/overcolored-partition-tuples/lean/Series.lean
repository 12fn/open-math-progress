import Product
import Extract
noncomputable section
namespace OC
open PowerSeries

/-! Equation (1.2) with all powers made nonnegative before division. -/
abbrev ZS := PowerSeries ℤ
def euler : ZS := mk fun n => coeff n (∏ j ∈ Finset.range n, (1-(X:ZS)^(j+1)))
def f2 : ZS := expand 2 (by decide +kernel) euler
def f4 : ZS := expand 2 (by decide +kernel) f2
def num (r s k : ℕ) : ZS := f2^(3*(s*k)) * f4^(r*k)
def den (r s k : ℕ) : ZS := euler^(2*(s*k)) * f2^(2*(r*k)) * f4^(s*k)
def B (r s k : ℕ) : ZS := num r s k * invOfUnit (den r s k) 1
def bbar (r s k n : ℕ) : ℤ := coeff n (B r s k)

def red := PowerSeries.map (Int.castRingHom F)
lemma redEuler : red euler = f := by
  ext n
  have eq : red (∏ j ∈ Finset.range n, (1-(X:ZS)^(j+1))) = fac n := by
    induction n with
    | zero => simp [fac]
    | succ m ih => rw [Finset.prod_range_succ,map_mul,ih,map_sub,map_one,map_pow,fsucc]; simp [red]
  rw [f,coeff_mk, ← eq,red,coeff_map, coeff_map,euler,coeff_mk]
lemma denconst (r s k : ℕ) : constantCoeff (den r s k) = 1 := by
  have h : constantCoeff euler = 1 := by
    rw [← coeff_zero_eq_constantCoeff,euler,coeff_mk]
    simp
  simp [den,f4,f2,constantCoeff_expand,h]
lemma cancelB (r s k : ℕ) :
    red (B r s k) * (A*U)^(r*k) = U^(s*k) := by
  have h : B r s k * den r s k = num r s k := by
    rw [B,mul_assoc,mul_comm (invOfUnit _ _),mul_invOfUnit _ _ (denconst r s k),mul_one]
  have he : red f2 = E f := by rw [f2, ← redEuler,red,map_expand]; rfl
  have hg : red f4 = E (E f) := by rw [f4, ← he,red,map_expand]; rfl
  have g : (E f)^2 = A*U*E (E f) := by
    rw [← step,← map_mul,gauss,map_pow]
  have nn : red (den r s k) ≠ 0 := by
    apply nz
    rw [← coeff_zero_eq_constantCoeff,red,coeff_map,coeff_zero_eq_constantCoeff,denconst,map_one]
  apply mul_right_cancel₀ nn
  rw [mul_right_comm,← map_mul,h]
  rw [num,den,map_mul,map_pow,map_pow,he,hg,map_mul,map_mul,map_pow,map_pow,
      map_pow,redEuler,he,hg,pow_mul (E f) 3,pow_mul f 2,pow_mul (E f) 2,← gauss, g,
      show E f ^ 3 = (E f)^2 * E f by ring, g]
  simp only [mul_pow]
  ring

lemma D5 (g : S) : D (g^5) = 0 := by
  rw [Dpow, Nat.cast_ofNat]
  grind only

lemma Pass.shift {w c : S} (h : Pass w c) (v : S) : Pass (w*v^25) c := by
  obtain ⟨g,hg,hg'⟩ := h
  refine ⟨g*v^5,?_,?_⟩
  · have h25 : D (v^25) = 0 := by rw [show 25=5*5 by rfl,pow_mul,D5]
    simp only [Dmul,h25,mul_zero,add_zero,mul_pow, ← pow_mul, show 5*5=25 by rfl]
    rw [← sub_mul,hg]
  · simp only [Dmul,D5,mul_zero,add_zero,hg',mul_assoc]

/-- Lift the polynomial calculation back to the exact product by a 25th power. -/
lemma test {r s k m b : ℕ} {c : S} (j l : ℕ)
    (hm : m+r*k=25*j) (hb : b+r*k=s*k+25*l)
    (hp : Pass (A^m * U^b) c) : Pass (red (B r s k)) c := by
  have e : red (B r s k) = A^m * U^b * ((A^j*U^l)⁻¹)^25 := by
    apply mul_right_cancel₀ (pow_ne_zero (r*k) (mul_ne_zero (nz ca) (nz cu)))
    rw [cancelB,mul_right_comm,mul_pow A U,mul_mul_mul_comm (A^m),← pow_add,← pow_add,
        hm,hb,pow_add U (s*k),mul_comm 25 j,mul_comm 25 l,pow_mul A j,pow_mul U l,
        mul_left_comm _ (U^(s*k)),mul_assoc, ← mul_pow, ← mul_pow,
        PowerSeries.mul_inv_cancel _ (by simp [ca,cu]),one_pow,mul_one]
  rw [e]
  exact hp.shift _

lemma conclusion {r s k : ℕ} {c : S} (p : Pass (red (B r s k)) c)
    (n t : ℕ) (ht : (t:F)^3 ≠ constantCoeff c * (t:F))
    (hc : ∀ x : S, c*x = C (constantCoeff c) * x) :
    bbar r s k (25*n+5*t) ≡ 0 [ZMOD 5] := by
  obtain ⟨g,h1,h2⟩ := p
  let i := 5*n+t
  have h5 : (5:F) = 0 := by decide +kernel
  have hi : (i:F) = t := by simp [i,h5]
  have hg : coeff i g = 0 := by
    have q := congrArg (coeff i) h2
    rw [hc,coeff_C_mul,coeffD,coeffD,coeffD,hi] at q
    apply (mul_eq_zero.mp (show ((t:F)^3-constantCoeff c*t)*coeff i g = 0 by
      linear_combination q)).resolve_left (sub_ne_zero.mpr ht)
  have q := congrArg (coeff (5*i)) h1
  rw [map_sub,coeffD,Nat.cast_mul,Nat.cast_ofNat,h5,zero_mul,zero_mul,sub_zero,
      fifth,coeff_expand_mul,hg,red,coeff_map] at q
  rw [bbar,show 25*n+5*t=5*i by unfold i; ring,Int.modEq_zero_iff_dvd]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp q
end OC
