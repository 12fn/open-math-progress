import salvage
set_option maxHeartbeats 0
namespace A066023Investigation
lemma prime_root_congruence {p n m : ℕ} (hp : p.Prime)
    (hnroot : p ∣ n^7+1) (hne : ¬ p ∣ n+1) (hmroot : p ∣ m^7+1) :
    ∃ i : Fin 7, (p:ℤ) ∣ (m:ℤ)+(-(n:ℤ))^i.val := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨i,hi⟩ := prime_root_residue hp hnroot hne hmroot
  refine ⟨i,?_⟩
  have heq : (m : ZMod p) = -((- (n : ZMod p))^i.val) := by
    apply ZMod.val_injective
    simpa [residue] using hi
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  push_cast
  rw [heq]
  ring

def cycloInt (n : ℤ) := n^6-n^5+n^4-n^3+n^2-n+1

lemma cyclo_bounds {n : ℤ} (hn : 2 ≤ n) :
    n^5 < cycloInt n ∧ n^4+n^3 ≤ n^5 ∧ n^6+n^3 < 2*cycloInt n ∧
    cycloInt n < n^6 ∧ n^3 < cycloInt n ∧ n+1 < cycloInt n := by
  have hn0 : 0 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := power_chain hn1
  have hA : 0 ≤ n^5*(n-2) := mul_nonneg (by positivity) (by omega)
  have hB : 0 ≤ n^3*(n-1) := mul_nonneg (by positivity) (by omega)
  have hC : 0 ≤ n*(n-1) := mul_nonneg hn0 (by omega)
  have hD : 0 ≤ n^3*(n^2-n-1) := by
    apply mul_nonneg (by positivity)
    nlinarith
  have hE : 0 ≤ n^3*(2*n-3) := mul_nonneg (by positivity) (by omega)
  have hG : 0 ≤ n^4*(n-1) := mul_nonneg (by positivity) (by omega)
  have hH : 0 ≤ n^2*(n-1) := mul_nonneg (by positivity) (by omega)
  dsimp [cycloInt]
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith


lemma no_interior_prime_cyclo {n m p : ℕ} (hn : 1 < n)
    (hp : p.Prime) (hF : (p:ℤ)=cycloInt n) (hl : n < m) (hu : m < n^3) :
    ¬ n^7+1 ∣ m^7+1 := by
  intro hroot
  have hnz : 2 ≤ (n:ℤ) := by omega
  have hlz : (n:ℤ) < (m:ℤ) := by exact_mod_cast hl
  have huz : (m:ℤ) < (n:ℤ)^3 := by exact_mod_cast hu
  obtain ⟨h5,h45,h6,hF6,h3,h1⟩ := cyclo_bounds hnz
  rw [← hF] at h5 h6 hF6 h3 h1
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := power_chain (by omega : 1 ≤ (n:ℤ))
  have hpD : p ∣ n^7+1 := by
    have hz : (p:ℤ) ∣ (n:ℤ)^7+1 := by
      refine ⟨(n:ℤ)+1,?_⟩
      rw [hF]
      dsimp [cycloInt]
      ring
    exact_mod_cast hz
  have hpN : ¬ p ∣ n+1 := by
    intro hh
    have hb := Nat.le_of_dvd (by omega : 0 < n+1) hh
    have hbz : (p:ℤ) ≤ (n:ℤ)+1 := by exact_mod_cast hb
    omega
  obtain ⟨i,hi⟩ := prime_root_congruence hp hpD hpN (hpD.trans hroot)
  fin_cases i
  · norm_num [neg_pow] at hi
    have := Int.le_of_dvd (by omega : 0 < (m:ℤ)+1) hi
    nlinarith
  · norm_num [neg_pow] at hi
    have := Int.le_of_dvd (by omega : 0 < (m:ℤ)-(n:ℤ)) hi
    nlinarith
  · norm_num [neg_pow] at hi
    have := Int.le_of_dvd (by nlinarith : 0 < (m:ℤ)+(n:ℤ)^2) hi
    nlinarith
  · norm_num [neg_pow] at hi
    have hi' := dvd_neg.mpr hi
    have := Int.le_of_dvd (by nlinarith : 0 < -((m:ℤ)-(n:ℤ)^3)) hi'
    nlinarith
  · norm_num [neg_pow] at hi
    have := Int.le_of_dvd (by nlinarith : 0 < (m:ℤ)+(n:ℤ)^4) hi
    nlinarith
  · norm_num [neg_pow] at hi
    have hi' := dvd_neg.mpr hi
    have := Int.le_of_dvd (by nlinarith : 0 < -((m:ℤ)-(n:ℤ)^5)) hi'
    nlinarith
  · norm_num [neg_pow] at hi
    have hi' : (p:ℤ) ∣ (m:ℤ)+(n:ℤ)^6-p := dvd_sub hi (dvd_refl _)
    have := Int.le_of_dvd (by nlinarith : 0 < (m:ℤ)+(n:ℤ)^6-p) hi'
    nlinarith

lemma cube_of_prime_cyclo {n p : ℕ} (hn : 1 < n)
    (hp : p.Prime) (hF : (p:ℤ)=cycloInt n) : OMA.S_oeis_a066023.a n=n^3 :=
  cube_of_no_interior hn (fun _ hl hu => no_interior_prime_cyclo hn hp hF hl hu)
end A066023Investigation
#print axioms A066023Investigation.cube_of_prime_cyclo
