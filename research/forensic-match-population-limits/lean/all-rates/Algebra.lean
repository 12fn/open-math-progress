import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Deterministic parts of the all-rate haplotype comparison.
  The probabilistic model, moment certificate and extraction of the
  coefficients are in proof.md. This file checks the quadratic bound,
  comparison of the resulting sums and removal of the pure terms. -/

namespace Haplotype

def lin (n : ℕ) (x : ℝ) := n * x^(n-1)
def rem2 (n : ℕ) (x : ℝ) := (x+1)^n - x^n - lin n x
def quad (n : ℕ) (x z : ℝ) := x^n + lin n x * z + rem2 n x * z^2

lemma lin_succ (n : ℕ) (x : ℝ) :
    lin (n+1) x = x^n + x * lin n x := by
  cases n with
  | zero => simp [lin]
  | succ m => simp only [lin, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]; ring

lemma rem_succ (n : ℕ) (x : ℝ) :
    rem2 (n+1) x = (x+1) * rem2 n x + lin n x := by
  unfold rem2
  rw [lin_succ, pow_succ, pow_succ]
  ring

lemma rem_pos (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rem2 n x := by
  induction n with
  | zero => simp [rem2, lin]
  | succ n ih =>
    rw [rem_succ]
    exact add_nonneg (mul_nonneg (by linarith) ih) (by unfold lin; positivity)

theorem quadratic (n : ℕ) {x z : ℝ} (hx : 0 ≤ x) (hz : -x ≤ z) (hu : z ≤ 1) :
    (x+z)^n ≤ quad n x z := by
  induction n with
  | zero => simp [quad, rem2, lin]
  | succ n ih =>
    calc
      _ = (x+z) * (x+z)^n := pow_succ' _ _
      _ ≤ (x+z) * quad n x z := mul_le_mul_of_nonneg_left ih (by linarith)
      _ ≤ quad (n+1) x z := by
        have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg z)) (rem_pos n hx)
        unfold quad
        rw [rem_succ, lin_succ, pow_succ x n]
        linarith only [h]

def U (c : ℝ) (L k : ℕ) : ℝ :=
  let y := (2:ℝ)^(L-k)
  if k = 0 then 4^L - 4
  else 4*c*(y^2-1) + 6*c^2*y^2*(2^k-2)

noncomputable def M (c r : ℝ) (L k : ℕ) : ℝ :=
  let y := (2:ℝ)^(L-k)
  if k = 0 then 4*c*(y-1)+3*(y-2)
  else if k = 1 then 4*c*(y-1)
  else 17/2*c*(y-1)+3*y*c^2*((2:ℝ)^k-1-(k:ℝ)+(if k=2 then 6*r^2 else (2:ℝ)^k-2-(k:ℝ)))

lemma y_lb {i : ℕ} (h : 1 ≤ i) : (2:ℝ) ≤ 2^i :=
  calc (2:ℝ) = 2^1 := by norm_num
       _ ≤ 2^i := pow_le_pow_right₀ (by norm_num) h

lemma linear {c y : ℝ} (hc : 0 < c) (hy : 2 ≤ y) :
    17/2*c*(y-1) < 4*c*(y^2-1) := by
  have h := mul_pos hc (mul_pos (show 0 < y-1 by linarith)
    (show 0 < 4*(y+1)-17/2 by linarith))
  linarith only [h]

lemma higher {c y t k : ℝ} (hc : 0 < c) (hy : 1 ≤ y) (ht : 2 ≤ t) (hk : 3 ≤ k) :
    3*y*c^2*(t-1-k+(t-2-k)) < 6*c^2*y^2*(t-2) := by
  have hp : 0 < y*c^2 := by have : 0 < y := by linarith
                            positivity
  have aux : 3*(t-1-k+(t-2-k)) < 6*y*(t-2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr ht)]
  linarith only [mul_lt_mul_of_pos_left aux hp]

lemma coeff {c r : ℝ} {L k : ℕ} (hc : 0 < c) (hc' : c ≤ 1/4)
    (hr : 0 < r) (hr' : r < 1) (hL : 3 ≤ L) (hk : k ≤ L) :
    M c r L k < U c L k := by
  by_cases h0 : k=0
  · subst k
    simp only [M, U, ↓reduceIte, Nat.sub_zero]
    have hy : (4:ℝ) ≤ 2^L := calc
      (4:ℝ) = 2^2 := by norm_num
      _ ≤ 2^L := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [show (4:ℝ)^L = (2^L)^2 by rw [← pow_mul, Nat.mul_comm L, pow_mul]; norm_num]
    nlinarith [mul_nonneg (show 0 ≤ 1-4*c by linarith)
      (show 0 ≤ (2:ℝ)^L-1 by linarith)]
  by_cases h1 : k=1
  · subst k
    simp only [M,U,if_neg h0,pow_one,sub_self,mul_zero,add_zero]
    have hy := y_lb (show 1 ≤ L-1 by omega)
    exact mul_lt_mul_of_pos_left (by nlinarith) (by positivity)
  by_cases h2 : k=2
  · subst k
    simp only [M,U,if_neg h0,if_neg h1,↓reduceIte,Nat.cast_ofNat]
    have hy := y_lb (show 1 ≤ L-2 by omega)
    apply add_lt_add (linear hc hy)
    have aux : (3:ℝ)*(2^2-1-2+6*r^2) < 6*2^(L-2)*(2^2-2) := by nlinarith
    have hp : 0 < (2:ℝ)^(L-2)*c^2 := by positivity
    linarith only [mul_lt_mul_of_pos_left aux hp]
  simp only [M,U,if_neg h0,if_neg h1,if_neg h2]
  apply add_lt_add_of_le_of_lt
  · by_cases he : L=k
    · subst k
      norm_num
    exact (linear hc (y_lb (by omega))).le
  · exact higher hc (one_le_pow₀ (by norm_num)) (y_lb (by omega))
      (by exact_mod_cast (show 3 ≤ k by omega))

def total (x : ℝ) (L : ℕ) (C : ℕ → ℝ) :=
  ∑ k ∈ Finset.range (L+1), (L.choose k:ℝ) * x^(L-k) * C k

theorem sums {c r x : ℝ} {L : ℕ} (hc : 0 < c) (hc' : c ≤ 1/4)
    (hr : 0 < r) (hr' : r < 1) (hx : x = r*c/(1-r)) (hL : 2 ≤ L) :
    total x L (M c r L) < total x L (U c L) := by
  have xp : 0 < x := by rw [hx]; exact div_pos (by positivity) (by linarith)
  by_cases h2 : L = 2
  · subst L
    have hxc : r^2*c ≤ x := by
      rw [hx, le_div_iff₀ (by linarith : 0 < 1-r)]
      have aux : r^2*(1-r) ≤ r := by nlinarith [pow_pos hr 3]
      linarith only [mul_le_mul_of_nonneg_right aux hc.le]
    norm_num [total,Finset.sum_range_succ,M,U,Nat.choose]
    have positive : 0 < c^2 * (9 - 2*r^2) :=
      mul_pos (by positivity) (by nlinarith)
    linarith only [positive, mul_le_mul_of_nonneg_left hxc hc.le,
      mul_le_mul_of_nonneg_right hc' (sq_nonneg x), sq_nonneg x]
  have h : ∀ k ∈ Finset.range (L+1), (L.choose k:ℝ)*x^(L-k)*M c r L k <
      (L.choose k:ℝ)*x^(L-k)*U c L k := by
    intro k hk
    have hk' : k ≤ L := by rw [Finset.mem_range] at hk; omega
    have hn := Nat.choose_pos hk'
    exact mul_lt_mul_of_pos_left (coeff hc hc' hr hr' (by omega) hk') (by positivity)
  exact Finset.sum_lt_sum (fun k hk => (h k hk).le)
    ⟨0, Finset.mem_range.mpr (by omega), h 0 (Finset.mem_range.mpr (by omega))⟩

/-- From the two estimates on the right sides of (3) and a common
    positive normalizer for the probabilities, conclude the strict ratio. -/
theorem finish {c r x b Pm Pu s : ℝ} {L : ℕ} (hc : 0 < c) (hc' : c ≤ 1/4)
    (hr : 0 < r) (hr' : r < 1) (hx : x = r*c/(1-r)) (hL : 2 ≤ L)
    (hb : 0 ≤ b) (hb' : b < 1) (hs : 0 < s) (hm : 0 ≤ Pm) (hu : 0 < Pu)
    (upper : (1-(1-2*c)*b)*(s*Pm/2^(L-1)) ≤ 4*c*(1+x)^L + total x L (M c r L))
    (lower : 4*c*(1+x)^L + total x L (U c L) ≤ (1-(1-c)*b)*(s*Pu)) :
    Pm / Pu < 2^(L-1) := by
  have h : (1-(1-2*c)*b)*(s*Pm/2^(L-1)) < (1-(1-c)*b)*(s*Pu) :=
    lt_of_le_of_lt upper (lt_of_lt_of_le (add_lt_add_right (sums hc hc' hr hr' hx hL) _) lower)
  have ha : 0 < 1-(1-c)*b := by nlinarith
  have hh : s*Pm/2^(L-1) < s*Pu := by
    apply lt_of_mul_lt_mul_left _ ha.le
    apply lt_of_le_of_lt _ h
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  rw [div_lt_iff₀ (by positivity : (0:ℝ)<2^(L-1)), mul_assoc, mul_comm Pu] at hh
  exact (div_lt_iff₀ hu).mpr (lt_of_mul_lt_mul_left hh hs.le)

/-- Weighted absolute row bounds control a signed recursion with one fixed column.
    The index o stands for the empty graph. Single edges have already been removed. -/
theorem moment_bound {ι : Type} [Fintype ι] (o : ι) (v b s : ι → ℝ) (R : ι → ι → ℝ)
    (hb : ∀ i, 0 < b i) (hs : ∀ i, i ≠ o → s i ∈ Set.Icc (0:ℝ) 1)
    (ho : |v o| ≤ b o)
    (recursion : ∀ i, i ≠ o → v i = s i * ∑ j, R i j * v j)
    (rows : ∀ i, i ≠ o → ∑ j, |R i j| * b j < b i) :
    ∀ i, i ≠ o → |v i| ≤ s i * b i := by
  classical
  have scaled : ∀ i, i ≠ o → ∀ a : ℝ, 0 < a →
      (∀ j, |v j| ≤ b j * a) → |v i| ≤ s i * ((∑ j, |R i j| * b j) * a) := by
    intro i hi a _ h
    rw [recursion i hi, abs_mul, abs_of_nonneg (hs i hi).1, Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left _ (hs i hi).1
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
    (fun j => |v j| / b j) ⟨o, Finset.mem_univ _⟩
  let a := |v k| / b k
  have h : ∀ j, |v j| ≤ b j * a := by
    intro j
    rw [mul_comm]
    exact (div_le_iff₀ (hb j)).mp (hk j (Finset.mem_univ _))
  have ha : a ≤ 1 := by
    by_contra! hgt
    have hne : k ≠ o := by
      intro he
      have hot : |v k| ≤ b k := he.symm ▸ ho
      exact hgt.not_ge ((div_le_iff₀ (hb k)).mpr (by simpa using hot))
    have ha' : 0 < a := by linarith
    have hlt : |v k| < b k * a := calc
      _ ≤ _ := scaled k hne a ha' h
      _ ≤ _ := mul_le_of_le_one_left
        (mul_nonneg (Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (hb j).le)) ha'.le)
        (hs k hne).2
      _ < _ := mul_lt_mul_of_pos_right (rows k hne) ha'
    dsimp [a] at hlt
    rw [mul_div_cancel₀ _ (hb k).ne'] at hlt
    exact lt_irrefl _ hlt
  intro i hi
  have h1 : ∀ j, |v j| ≤ b j * 1 := fun j =>
    (h j).trans (mul_le_mul_of_nonneg_left ha (hb j).le)
  have hr := scaled i hi 1 zero_lt_one h1
  rw [mul_one] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left (rows i hi).le (hs i hi).1)

#print axioms quadratic
#print axioms sums
#print axioms finish
#print axioms moment_bound
end Haplotype
