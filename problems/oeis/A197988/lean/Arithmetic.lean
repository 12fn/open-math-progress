import Basic

namespace OMA.S_oeis_a197988
open PowerSeries

def linearSeries : PowerSeries ℚ := PowerSeries.mk fun n => (n:ℚ)
def cubicSeries : PowerSeries ℚ := PowerSeries.mk fun n => (n:ℚ)^3
def epsilonSeries : PowerSeries ℚ := PowerSeries.mk fun n =>
  if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

lemma linearSeries_gf : linearSeries * (1-X)^2 = X := by
  rw [show (1-(X:PowerSeries ℚ))^2 = 1-X-X+X^2 by ring, mul_add, mul_sub, mul_sub, mul_one]
  ext n
  have h1 : coeff n (linearSeries * X) =
      if 1≤n then coeff (n-1) linearSeries else 0 := by
    simpa using coeff_mul_X_pow' linearSeries 1 n
  simp only [map_add,map_sub,h1,coeff_mul_X_pow',coeff_X,linearSeries,coeff_mk]
  cases n with
  | zero => norm_num
  | succ n =>
    cases n with
    | zero => norm_num
    | succ n => simp

lemma cubicSeries_gf : cubicSeries * (1-X)^4 = X + 4*X^2 + X^3 := by
  have hpoly : (1-(X:PowerSeries ℚ))^4 = 1 - 4*X + 6*X^2 - 4*X^3 + X^4 := by ring
  rw [hpoly]
  have hdist : cubicSeries * (1-4*X+6*X^2-4*X^3+X^4) =
      cubicSeries - (4:ℕ) • (cubicSeries*X^1) + (6:ℕ) • (cubicSeries*X^2) -
        (4:ℕ) • (cubicSeries*X^3) + cubicSeries*X^4 := by simp only [nsmul_eq_mul]; ring
  rw [hdist, show (4:PowerSeries ℚ)*X^2 = (4:ℕ) • (X:PowerSeries ℚ)^2 by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]]
  ext n
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', cubicSeries, coeff_mk,
    coeff_X, coeff_X_pow]
  rcases n with _ | _ | _ | _ | n
  all_goals try norm_num

  simp [show n+4 ≠ 1 by omega, show n+4 ≠ 2 by omega, show n+4 ≠ 3 by omega,
    Nat.cast_add, Nat.cast_ofNat]
  ring

lemma epsilonSeries_gf : epsilonSeries * (1-X^3) = X-X^2 := by
  rw [mul_sub, mul_one]
  ext n
  simp only [map_sub, coeff_mul_X_pow', epsilonSeries, coeff_mk, coeff_X, coeff_X_pow]
  rcases n with _ | _ | _ | n
  all_goals try norm_num
  have hn : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases hn with hn | hn | hn <;> simp [Nat.add_mod, hn]

def evenSeries : PowerSeries ℚ := PowerSeries.mk fun n =>
  if n=0 then 0 else if n%2=0 then (n:ℚ)-1 else 0

def multiplesSeries : PowerSeries ℚ := PowerSeries.mk fun n =>
  if n=0 then 0 else if n%3=0 then 1 else 0

lemma evenSeries_gf : evenSeries * (1-X^2)^2 = X^2+X^4 := by
  rw [show evenSeries*(1-X^2)^2 = evenSeries - (2:ℕ) • (evenSeries*X^2) +
      evenSeries*X^4 by simp only [nsmul_eq_mul]; ring]
  ext n
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', evenSeries, coeff_mk, coeff_X_pow]
  rcases n with _ | _ | _ | _ | _ | n
  all_goals try norm_num
  have hn : n%2=0 ∨ n%2=1 := by omega
  rcases hn with hn | hn <;> simp [Nat.add_mod, hn] <;> ring

lemma multiplesSeries_gf : multiplesSeries * (1-X^3) = X^3 := by
  rw [mul_sub, mul_one]
  ext n
  simp only [map_sub, coeff_mul_X_pow', multiplesSeries, coeff_mk, coeff_X_pow]
  rcases n with _ | _ | _ | _ | n
  all_goals try norm_num
  have hn : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases hn with hn | hn | hn <;> simp [Nat.add_mod, hn]

def markedSeries : PowerSeries ℚ := PowerSeries.mk fun n =>
  (2*(n:ℚ)^3 + (if n%3=1 then 1 else if n%3=2 then -1 else 0))/3

noncomputable def reflectionSeries : PowerSeries ℚ := linearSeries+evenSeries-multiplesSeries

lemma markedSeries_gf : markedSeries * ((1-X)^4*(1+X+X^2)) =
    X*(X^4+2*X^3+6*X^2+2*X+1) := by
  have hc := cubicSeries_gf
  have he := epsilonSeries_gf
  have hm : 3*markedSeries = 2*cubicSeries+epsilonSeries := by
    rw [show (3:PowerSeries ℚ)*markedSeries = (3:ℕ) • markedSeries by
      simp only [nsmul_eq_mul, Nat.cast_ofNat],
      show (2:PowerSeries ℚ)*cubicSeries = (2:ℕ) • cubicSeries by
        simp only [nsmul_eq_mul, Nat.cast_ofNat]]
    ext n
    simp only [map_nsmul, map_add, markedSeries, cubicSeries, epsilonSeries, coeff_mk]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  apply mul_left_cancel₀ (a := (3:PowerSeries ℚ)) (by
    intro h
    have hh := congrArg (constantCoeff (R:=ℚ)) h
    norm_num [map_ofNat] at hh)
  linear_combination ((1-X)^4*(1+X+X^2))*hm +
    (2*(1+X+X^2))*hc + (1-X)^3*he

lemma reflectionSeries_gf : reflectionSeries * ((1-X)^2*(1+X)^2*(1+X+X^2)) =
    X*(2*X^5+3*X^4+4*X^3+4*X^2+4*X+1) := by
  have hi := linearSeries_gf
  have he := evenSeries_gf
  have hm := multiplesSeries_gf
  unfold reflectionSeries
  linear_combination ((1+X)^2*(1+X+X^2))*hi + (1+X+X^2)*he -
    ((1-X)*(1+X)^2)*hm

lemma target_gf_of_explicit_fixed_counts (S : PowerSeries ℚ)
    (h : 6*S = markedSeries+3*reflectionSeries+2*linearSeries) :
    S*((1-X)^4*(1+X)^2*(1+X+X^2)) =
      (X^7+X^5+X^4+2*X^3+2*X+1)*X := by
  have hm := markedSeries_gf
  have hr := reflectionSeries_gf
  have hi := linearSeries_gf
  apply mul_left_cancel₀ (a := (6:PowerSeries ℚ)) (by
    intro h
    have hh := congrArg (constantCoeff (R:=ℚ)) h
    norm_num [map_ofNat] at hh)
  linear_combination ((1-X)^4*(1+X)^2*(1+X+X^2))*h +
    (1+X)^2*hm + (3*(1-X)^2)*hr +
    (2*(1-X)^2*(1+X)^2*(1+X+X^2))*hi

def markedCount (n : ℕ) : ℕ := (2*n^3+1)/3

def reflectionCount (n : ℕ) : ℕ :=
  if n=0 then 0 else n-(if n%3=0 then 1 else 0)+(if n%2=0 then n-1 else 0)

lemma coeff_markedSeries (n : ℕ) : coeff n markedSeries = (markedCount n : ℚ) := by
  have hr : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  have hd : (((2*n^3+1)%3:ℕ):ℚ) + 3*((markedCount n):ℚ) = 2*(n:ℚ)^3+1 := by
    unfold markedCount
    exact_mod_cast (Nat.mod_add_div (2*n^3+1) 3)
  simp only [markedSeries, coeff_mk]
  rcases hr with hr | hr | hr
  all_goals
    have hm : (2*n^3+1)%3 = (2*(n%3)^3+1)%3 := by
      simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    rw [hm] at hd
    norm_num [hr] at hd ⊢
    linarith

lemma coeff_reflectionSeries (n : ℕ) : coeff n reflectionSeries = (reflectionCount n : ℚ) := by
  simp only [reflectionSeries, map_add, map_sub, linearSeries, evenSeries, multiplesSeries, coeff_mk]
  by_cases hn : n=0
  · simp [hn, reflectionCount]
  · have hle : 1≤n := by omega
    by_cases h2 : n%2=0 <;> by_cases h3 : n%3=0 <;>
      simp [reflectionCount, hn, h2, h3, Nat.cast_sub hle] <;> ring

lemma coeff_nat_mul (c n : ℕ) (S : PowerSeries ℚ) :
    coeff n ((c:PowerSeries ℚ)*S) = (c:ℚ)*coeff n S := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

lemma main_of_integer_counts
    (hc : ∀ n : ℕ, 0<n → 6*Nat.card (Classes (boundary n)) =
      markedCount n + 3*reflectionCount n + 2*n) :
    (∀ n : ℕ, 0<n → Finite (Classes (boundary n))) ∧
      series*((1-X)^4*(1+X)^2*(1+X+X^2)) =
        (X^7+X^5+X^4+2*X^3+2*X+1)*X := by
  constructor
  · intro n hn
    have h := hc n hn
    have hp : 0 < Nat.card (Classes (boundary n)) := by omega
    exact (Nat.card_pos_iff.mp hp).2
  · apply target_gf_of_explicit_fixed_counts
    ext n
    simp only [map_add]
    simp only [← map_ofNat C, coeff_C_mul]
    rw [coeff_markedSeries, coeff_reflectionSeries]
    simp only [series, linearSeries, coeff_mk, Nat.cast_ofNat]
    by_cases hn : n=0
    · simp [hn, markedCount, reflectionCount]
    · simp only [if_neg hn]
      exact_mod_cast hc n (Nat.pos_of_ne_zero hn)

lemma explicit_fixed_counts_of_target_gf (S : PowerSeries ℚ)
    (h : S*((1-X)^4*(1+X)^2*(1+X+X^2)) =
      (X^7+X^5+X^4+2*X^3+2*X+1)*X) :
    6*S = markedSeries+3*reflectionSeries+2*linearSeries := by
  have hn : ((1-X)^4*(1+X)^2*(1+X+X^2) : PowerSeries ℚ) ≠ 0 := by
    intro he
    have he' := congrArg (constantCoeff (R:=ℚ)) he
    norm_num at he'
  apply mul_right_cancel₀ hn
  have hm := markedSeries_gf
  have hr := reflectionSeries_gf
  have hi := linearSeries_gf
  linear_combination 6*h - (1+X)^2*hm - (3*(1-X)^2)*hr -
    (2*(1-X)^2*(1+X)^2*(1+X+X^2))*hi

lemma integer_counts_of_target_gf
    (h : series*((1-X)^4*(1+X)^2*(1+X+X^2)) =
      (X^7+X^5+X^4+2*X^3+2*X+1)*X) :
    ∀ n : ℕ, 0<n → 6*Nat.card (Classes (boundary n)) =
      markedCount n + 3*reflectionCount n + 2*n := by
  intro n hn
  have hc := congrArg (coeff n (R:=ℚ)) (explicit_fixed_counts_of_target_gf series h)
  simp only [map_add, ← map_ofNat C, coeff_C_mul] at hc
  rw [coeff_markedSeries, coeff_reflectionSeries] at hc
  simp only [series, linearSeries, coeff_mk, if_neg (Nat.ne_of_gt hn)] at hc
  exact_mod_cast hc

lemma main_iff_integer_counts :
    ((∀ n : ℕ, 0<n → Finite (Classes (boundary n))) ∧
      series*((1-X)^4*(1+X)^2*(1+X+X^2)) =
        (X^7+X^5+X^4+2*X^3+2*X+1)*X) ↔
    (∀ n : ℕ, 0<n → 6*Nat.card (Classes (boundary n)) =
      markedCount n + 3*reflectionCount n + 2*n) :=
  ⟨fun h => integer_counts_of_target_gf h.2, main_of_integer_counts⟩

end OMA.S_oeis_a197988
