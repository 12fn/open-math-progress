import FactorGap
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


variable {p a b i j : ℕ} [Fact p.Prime] {Q R : ℤ[X]}

lemma weigh_poly (p : ℕ) (h : Q ≠ 0) : ∃ n, Weighs p Q n := by
  let B := fun n => ∃ i, Q.coeff i ≠ 0 ∧ p*padicValInt p (Q.coeff i)+i = n
  have hex : ∃ n, B n := ⟨_,Q.natDegree,leadingCoeff_ne_zero.mpr h,rfl⟩
  classical
  exact ⟨Nat.find hex,fun i hi => Nat.find_min' hex ⟨i,hi,rfl⟩,Nat.find_spec hex⟩

lemma Weighs.unique (h : Weighs p Q a) (k : Weighs p Q b) : a=b := by
  obtain ⟨i,hi,he⟩ := h.2
  obtain ⟨j,hj,hf⟩ := k.2
  exact le_antisymm ((h.1 j hj).trans hf.le) ((k.1 i hi).trans he.le)

lemma Weighs.product (h : Weighs p Q a) (k : Weighs p R b) : Weighs p (Q*R) (a+b) := by
  obtain ⟨i,hi,_⟩ := h.2
  obtain ⟨j,hj,_⟩ := k.2
  have hq : Q ≠ 0 := by intro he; simp [he] at hi
  have hr : R ≠ 0 := by intro he; simp [he] at hj
  obtain ⟨n,hn⟩ := weigh_poly p (mul_ne_zero hq hr)
  have hp := (Fact.out : p.Prime).pos
  have h1 : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hc : 0 < 1/(p : ℝ) := by positivity
  have hcl : 1/(p : ℝ) < 1 := by rw [one_div]; exact inv_lt_one_of_one_lt₀ h1
  have he := hn.norm_eq
  rw [gaussNorm_mul (local_ultra hp) hc,h.norm_eq,k.norm_eq,← pow_add] at he
  exact (pow_right_strictAnti₀ hc hcl).injective he ▸ hn

lemma Weighs.rightmost (h : Weighs p Q a) :
    ∃ i, Q.coeff i ≠ 0 ∧ p*padicValInt p (Q.coeff i)+i = a ∧
      ∀ k, i < k → Q.coeff k ≠ 0 → a < p*padicValInt p (Q.coeff k)+k := by
  let T := (Finset.range (a+1)).filter fun i =>
    Q.coeff i ≠ 0 ∧ p*padicValInt p (Q.coeff i)+i = a
  have mem (i : ℕ) : i ∈ T ↔ Q.coeff i ≠ 0 ∧ p*padicValInt p (Q.coeff i)+i = a := by
    rw [show T = _ from rfl, Finset.mem_filter,Finset.mem_range]
    exact ⟨And.right,fun hh => ⟨by omega,hh⟩⟩
  obtain ⟨j,hj,he⟩ := h.2
  have ht : T.Nonempty := ⟨j,(mem j).mpr ⟨hj,he⟩⟩
  obtain ⟨hi,hv⟩ := (mem _).mp (T.max'_mem ht)
  refine ⟨_,hi,hv,fun k hk hn => lt_of_le_of_ne (h.1 _ hn) fun hz => ?_⟩
  exact hk.not_ge (T.le_max' k ((mem _).mpr ⟨hn,hz.symm⟩))

lemma Weighs.off_term (h : Weighs p Q a) (k : Weighs p R b)
    (hj : p*padicValInt p (R.coeff j)+j = b)
    (hmax : ∀ l, j < l → R.coeff l ≠ 0 → b < p*padicValInt p (R.coeff l)+l)
    {x y : ℕ} (he : x+y = a+j) (hne : (x,y) ≠ (a,j)) :
    (p:ℤ)^(padicValInt p (R.coeff j)+1) ∣ Q.coeff x * R.coeff y := by
  by_cases hx : Q.coeff x = 0
  · simp [hx]
  by_cases hy : R.coeff y = 0
  · simp [hy]
  rw [ord_power (mul_ne_zero hx hy),padicValInt.mul hx hy]
  have ht : p*padicValInt p (R.coeff j) < p*(padicValInt p (Q.coeff x)+padicValInt p (R.coeff y)) := by
    rw [mul_add]
    have h1 := h.1 _ hx
    have h2 := k.1 _ hy
    rcases lt_trichotomy j y with hl|hl|hl
    · have := hmax y hl hy; omega
    · exfalso; exact hne (Prod.ext (by simp;omega) hl.symm)
    · omega
  exact Nat.lt_of_mul_lt_mul_left ht


lemma Weighs.last_term (h : Weighs p Q a) (k : Weighs p R b)
    (hl : ¬ (p : ℤ) ∣ Q.coeff a) :
    ∃ i, a ≤ i ∧ (Q*R).coeff i ≠ 0 ∧ p*padicValInt p ((Q*R).coeff i)+i = a+b := by
  obtain ⟨j,hj,he,hm⟩ := k.rightmost
  have hv : ¬ (p:ℤ)^(padicValInt p (R.coeff j)+1) ∣ (Q*R).coeff (a+j) := by
    have hmem : (a,j) ∈ Finset.HasAntidiagonal.antidiagonal (a+j) :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
    rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have hq : Q.coeff a ≠ 0 := by intro hz; exact hl (hz ▸ dvd_zero _)
    rw [dvd_add_left (by
      refine Finset.dvd_sum ?_
      rintro ⟨x,y⟩ hxy
      obtain ⟨hne,hin⟩ := Finset.mem_erase.mp hxy
      exact h.off_term k he hm (Finset.HasAntidiagonal.mem_antidiagonal.mp hin) hne)]
    change ¬ (p : ℤ)^(padicValInt p (R.coeff j)+1) ∣ Q.coeff a * R.coeff j
    rw [ord_power (mul_ne_zero hq hj),padicValInt.mul hq hj,padicValInt.eq_zero_of_not_dvd hl]
    omega
  have hn : (Q*R).coeff (a+j) ≠ 0 := by
    intro hz; rw [hz] at hv; exact hv (dvd_zero _)
  rw [ord_power hn] at hv
  refine ⟨a+j,Nat.le_add_right _ _,hn, le_antisymm ?_ ((h.product k).1 _ hn)⟩
  have hh := Nat.mul_le_mul_left p
    (show padicValInt p ((Q*R).coeff (a+j)) ≤ padicValInt p (R.coeff j) by omega)
  omega

def LowTerms (p : ℕ) (A : ℤ[X]) :=
  ∃ n, Weighs p A n ∧ ∀ i, p ≤ i → A.coeff i ≠ 0 → n < p*padicValInt p (A.coeff i)+i

lemma Weighs.low_factor (h : Weighs p Q a) (hl : ¬ (p : ℤ) ∣ Q.coeff a)
    (hd : Q ∣ R) (hk : LowTerms p R) : a < p := by
  obtain ⟨U,rfl⟩ := hd
  obtain ⟨n,hn,hm⟩ := hk
  have hu : U ≠ 0 := by
    obtain ⟨j,hj,_⟩ := hn.2
    intro hz; simp [hz] at hj
  obtain ⟨b,hb⟩ := weigh_poly p hu
  obtain ⟨i,hi,hne,he⟩ := h.last_term hb hl
  have := hn.unique (h.product hb)
  by_contra! ha
  have := hm i (by omega) hne
  omega

end
end Granvik
