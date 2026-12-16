import Pick
namespace FourSquareRefinement.Cornacchia

lemma productSmall {X Y M R : ℤ} (hM : 0<M) (h : 4*Y^2*R < M^2) (hx : X^2 ≤ R) :
    2*|X*Y| < M := by
  have ht := mul_le_mul_of_nonneg_left hx (show 0 ≤ 4*Y^2 by positivity)
  nlinarith [sq_abs (X*Y)]

lemma parallel {U V X Y R M k : ℤ} (hM : 0<M) (hR : 0 ≤ R)
    (hb : 4*Y^2*R < M^2) (hx : X^2 ≤ R) (hu : U^2 ≤ R)
    (hy : |V| ≤ |Y|) (hm : M ∣ X-k*Y) (hn : M ∣ U-k*V) :
    X*V=U*Y := by
  have hp := productSmall hM hb hu
  have hv : V^2 ≤ Y^2 := by
    rw [← sq_abs V,← sq_abs Y]
    gcongr
  have hq := productSmall (Y:=V) hM (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by decide : (0:ℤ) ≤ 4)) hR) hb) hx
  have hd : M ∣ X*V-U*Y := by
    rw [show X*V-U*Y=(X-k*Y)*V-(U-k*V)*Y by ring]
    exact dvd_sub (dvd_mul_of_dvd_left hm _) (dvd_mul_of_dvd_left hn _)
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  have ht := abs_sub (X*V) (U*Y)
  have hl : |X*V-U*Y| < M := by linarith
  have hlt : |X*V-U*Y| < |M| := by rwa [abs_of_pos hM]
  simp only [Int.abs_eq_natAbs,Int.ofNat_lt] at hlt
  exact hlt

lemma returned {X Y R M k : ℤ} (hM : 0<M) (hR : 0 ≤ R) (hm : R < M^2)
    (hb : 4*Y^2*R < M^2) (hx : X^2 ≤ R) (hy : Y≠0) (hd : M ∣ X-k*Y) :
    let p := pick R M k
    p.2≠0 ∧ M ∣ p.1-k*p.2 ∧ |p.2| ≤ |Y| ∧ X*p.2=p.1*Y := by
  obtain ⟨hu,hv,hn,hmin⟩ := spec k hR hM hm
  have hl := hmin X Y hx hy hd
  exact ⟨hv,hn,hl,parallel hM hR hb hx hu hl hd hn⟩

end FourSquareRefinement.Cornacchia
