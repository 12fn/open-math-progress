import sieve_weights

open Finset Real
namespace A234429

lemma separate_large_primes (x : ℕ) (S : Finset ℕ)
    (hs : ∀ p∈S, p.Prime ∧ x<p ∧ p≤x^2) :
    (∑ p∈S, x^2/p) ≤ x^2 := by
  let N := x^2
  let E := S.sigma (fun p => Icc 1 (N/p))
  let val := fun s : (i : ℕ) × ℕ => s.1*s.2
  have hbound {u : (i : ℕ) × ℕ} (hu : u∈E) : val u ∈ Icc 1 N := by
    obtain ⟨hp,hi⟩ := mem_sigma.mp hu
    obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨Nat.mul_pos (hs _ hp).1.pos hi1,(Nat.le_div_iff_mul_le
      (hs _ hp).1.pos).mp hi2 |>.trans_eq' (Nat.mul_comm ..)⟩
  have hinj : Set.InjOn val E := by
    rintro ⟨p,i⟩ hpi ⟨q,j⟩ hqj hEq
    obtain ⟨hp,hi⟩ := mem_sigma.mp hpi
    obtain ⟨hq,hj⟩ := mem_sigma.mp hqj
    obtain ⟨pp,hxp,_⟩ := hs p hp
    obtain ⟨qp,hxq,_⟩ := hs q hq
    change p*i=q*j at hEq
    have hN : p*i ≤ N := (mem_Icc.mp (hbound hpi)).2
    have hv : q ∣ p*i := hEq ▸ dvd_mul_right _ _
    have he : p=q := by
      rcases qp.dvd_mul.mp hv with h|h
      · exact ((Nat.prime_dvd_prime_iff_eq qp pp).mp h).symm
      · have hqle := Nat.le_of_dvd (mem_Icc.mp hi).1 h
        have hbig : N<p*q := by
          change x^2<p*q
          nlinarith [Nat.mul_le_mul hxp hxq]
        exact False.elim (by nlinarith [Nat.mul_le_mul_left p hqle])
    subst q
    have eij : i=j := Nat.eq_of_mul_eq_mul_left pp.pos hEq
    subst j
    rfl
  have h := Finset.card_le_card_of_injOn (s := E) (t := Icc 1 N) val (fun _ => hbound) hinj
  simpa [E,N,Finset.card_sigma] using h

lemma square_interval_reciprocals (x : ℕ) (hx : 0<x) (S : Finset ℕ)
    (hs : ∀ p∈S, p.Prime ∧ x<p ∧ p≤x^2) :
    (∑ p∈S, (p:ℝ)⁻¹) ≤ 2 := by
  let N := x^2
  have hN : (0:ℝ)<N := by dsimp [N]; positivity
  have h := separate_large_primes x S hs
  have hlow (p : ℕ) (hp : p∈S) : (N:ℝ)*(p:ℝ)⁻¹ ≤ 2*((N/p:ℕ):ℝ) := by
    obtain ⟨hpr,_,hpN⟩ := hs p hp
    have hq : 1≤N/p := Nat.div_pos hpN hpr.pos
    have hnat : N≤ (2*(N/p))*p := calc
      _ ≤ p*(N/p+1) := (Nat.lt_mul_div_succ N hpr.pos).le
      _ ≤ p*(2*(N/p)) := Nat.mul_le_mul_left p (by omega)
      _ = _ := by ring
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (by exact_mod_cast hpr.pos : 0<(p:ℝ))).2
    exact_mod_cast hnat
  have hle : (N:ℝ)*(∑ p∈S, (p:ℝ)⁻¹) ≤ 2*(N:ℝ) := calc
    _ = ∑ p∈S, (N:ℝ)*(p:ℝ)⁻¹ := Finset.mul_sum ..
    _ ≤ ∑ p∈S, 2*((N/p:ℕ):ℝ) := sum_le_sum hlow
    _ = 2*((∑ p∈S, (N/p:ℕ)):ℕ) := by push_cast; rw [Finset.mul_sum]
    _ ≤ _ := by exact_mod_cast Nat.mul_le_mul_left 2 h
  exact le_of_mul_le_mul_left (hle.trans_eq (mul_comm ..)) hN

lemma interval_weight_control (S : Finset ℕ) (hp : ∀ p∈S, 2≤p) (c : ℝ)
    (hc : ∑ p∈S, (p:ℝ)⁻¹≤c) :
    (∏ p∈S, (1+2*(p:ℝ)⁻¹)) ≤ exp (2*c) ∧
    (exp (2*c))⁻¹ ≤ ∏ p∈S, (1-(p:ℝ)⁻¹) := by
  have hu : (∏ p∈S, (1+2*(p:ℝ)⁻¹)) ≤ exp (2*c) := calc
    _ ≤ ∏ p∈S, exp (2*(p:ℝ)⁻¹) := prod_le_prod (fun _ _ => by positivity)
          (fun p _ => by linarith [add_one_le_exp (2*(p:ℝ)⁻¹)])
    _ = exp (2*(∑ p∈S, (p:ℝ)⁻¹)) := by rw [Finset.mul_sum,Real.exp_sum]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  refine ⟨hu,?_⟩
  have hfac (p : ℕ) (hs : p∈S) : (1:ℝ)≤(1+2*(p:ℝ)⁻¹)*(1-(p:ℝ)⁻¹) := by
    have hP : 2≤(p:ℝ) := by exact_mod_cast hp p hs
    have hpos : 0<(p:ℝ) := by linarith
    field_simp
    nlinarith
  have hlo (p : ℕ) (hs : p∈S) : 0≤1-(p:ℝ)⁻¹ := by
    have hP : 2≤(p:ℝ) := by exact_mod_cast hp p hs
    exact sub_nonneg.mpr ((inv_le_one₀ (by linarith)).2 (by linarith))
  have he : (1:ℝ)≤(exp (2*c))*(∏ p∈S, (1-(p:ℝ)⁻¹)) := calc
    _ = ∏ _p∈S, (1:ℝ) := by simp
    _ ≤ _ := prod_le_prod (fun _ _ => by norm_num) hfac
    _ = _ := Finset.prod_mul_distrib
    _ ≤ _ := mul_le_mul_of_nonneg_right hu (Finset.prod_nonneg hlo)
  rw [inv_eq_one_div,div_le_iff₀ (exp_pos _),mul_comm]
  exact he
end A234429
