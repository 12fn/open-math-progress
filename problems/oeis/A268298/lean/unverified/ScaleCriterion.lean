import ScaledSum
open Finset OMA.S_oeis_a268298
namespace A268298

lemma mass_twice_lt {P b d : ℕ} (h : 9*d^2 ≤ P) (hb : b+3 ≤ d) :
    2*tailMass P b < mag P d := by
  have h1 := mass_lt (d:=d-2) (b:=b) (P:=P) (by
    exact (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left (Nat.sub_le _ _) 2)).trans h) (by omega)
  have h2 := mag_step8 (P:=P) (j:=d-2) (by omega) (by
    exact (Nat.mul_le_mul (by decide : 8 ≤ 9)
      (Nat.pow_le_pow_left (by omega : d-2+1 ≤ d) 2)).trans h)
  have h3 := mag_step8 (P:=P) (j:=d-1) (by omega) (by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)];omega)
  rw [show d-2+1=d-1 by omega] at h2
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at h3
  omega

lemma region_lower {t b D R x y : ℕ} (h3 : ¬3 ∣ R) (ht : 0 < t) (ht3 : 3 ∣ t)
    (hd : rateLimit (t*R) R < D) (he : x*y=R) (hx : b+3 ≤ x*D) (hy : 9*x ≤ t*y) :
    2*tailMass (t*(R*D^2)) b < 2*|∑ z ∈ scaledRegion t b D R, scaledG t D z| := by
  have hr : R ≠ 0 := by intro h;apply h3;rw [h];exact dvd_zero _
  have hP : t*(R*D^2) = x*D*(t*(y*D)) := by rw [← he];ring
  have hy' : 9*(x*D) ≤ t*(y*D) := by
    rw [← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul_right D hy
  have hz : (x,y) ∈ scaledRegion t b D R := mem_filter.mpr
    ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨he,hr⟩,lt_min (by dsimp;omega) (by dsimp;omega)⟩
  have hs := scaled_sum h3 ht ht3 hd hz
  apply lt_of_lt_of_le _ hs
  have h : 9*(x*D)^2 ≤ t*(R*D^2) := by rw [hP];nlinarith
  have h1 := mass_twice_lt h hx
  rw [mag_prod (by omega : 0 < x*D) hP] at h1
  rw [scaledG]
  dsimp only
  rw [G_F (by omega) (by omega)]
  simpa [F,abs_mul] using h1

theorem scale_criterion {k b D R x y : ℕ} (h3 : ¬3 ∣ R*D^2)
    (hd : rateLimit (3^(k+1)*R) R < D) (he : x*y=R) (hx : b+3 ≤ x*D)
    (hy : 9*x ≤ 3^(k+1)*y) (hc : commonScale (3^(k+1)) (R*D^2) b D) :
    a (3^k*(R*D^2)) ≠ 1 := by
  intro h
  have hh := region_lower (fun hd' => h3 (dvd_mul_of_dvd_left hd' _)) (by positivity)
    (dvd_pow_self 3 (by omega : k+1 ≠ 0)) hd he hx hy
  have hb : 9*b^2 ≤ 3^(k+1)*(R*D^2) := by
    apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : b ≤ x*D) 2))
    rw [← he]
    nlinarith only [Nat.mul_le_mul_right (x*D^2) hy]
  have hu := above_bound h3 hb h
  rw [above_scaled (by omega) hc] at hu
  omega
#print axioms scale_criterion
