import Calculus
noncomputable section
namespace OC
open PowerSeries Finset

/-! Compute theta products by summing over lattice points of given squared norm. -/
def box (n : ℕ) := Icc (-(n:ℤ)) (n:ℤ)
def chi (i : ℤ) : F := if i % 2 = 0 then 1 else -1
def uni (_ : ℤ) : F := 1
def part (w : ℤ → F) (n : ℕ) : S :=
  ∑ i ∈ box n, C (w i) * X^(i.natAbs^2)
def theta (w : ℤ → F) : S := mk (fun n => coeff n (part w n))

lemma box_mem {n : ℕ} {i : ℤ} : i ∈ box n ↔ i.natAbs ≤ n := by
  rw [box,mem_Icc]; omega

lemma approx (w : ℤ → F) {n N : ℕ} (h : n ≤ N) :
    coeff n (theta w) = coeff n (part w N) := by
  rw [theta, coeff_mk, part, part, map_sum, map_sum]
  apply sum_subset (fun i hi => box_mem.mpr ((box_mem.mp hi).trans h))
  intro i _ hi
  have lt : n < i.natAbs^2 := by
    have : n < i.natAbs := by rw [box_mem] at hi; omega
    nlinarith
  rw [coeff_C_mul_X_pow, if_neg lt.ne]

def pts (n : ℕ) := ((box n) ×ˢ (box n)).filter
  (fun p => n = p.1.natAbs^2 + p.2.natAbs^2)

lemma pts_mem {n : ℕ} {p : ℤ × ℤ} : p ∈ pts n ↔ (n:ℤ) = p.1^2+p.2^2 := by
  have e : n = p.1.natAbs^2 + p.2.natAbs^2 ↔ (n:ℤ) = p.1^2+p.2^2 := by
    rw [← Int.natAbs_sq p.1, ← Int.natAbs_sq p.2]; norm_cast
  simp only [pts, mem_filter, mem_product, box_mem, ← e]
  constructor
  · exact And.right
  · intro h; exact ⟨⟨by nlinarith, by nlinarith⟩, h⟩

lemma theta_mul (w v : ℤ → F) (n : ℕ) :
    coeff n (theta w * theta v) = ∑ p ∈ pts n, w p.1 * v p.2 := by
  have h : coeff n (theta w * theta v) = coeff n (part w n * part v n) := by
    rw [coeff_mul,coeff_mul]
    apply sum_congr rfl
    intro p hp
    rw [mem_antidiagonal] at hp
    rw [approx w (show p.1 ≤ n by omega),approx v (show p.2 ≤ n by omega)]
  rw [h,part,part,sum_mul_sum,map_sum,pts,sum_filter,sum_product]
  apply sum_congr rfl
  intro i _
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_mul_mul_comm, ← map_mul, ← pow_add, coeff_C_mul_X_pow]

def rot (p : ℤ × ℤ) := (p.1+p.2,p.1-p.2)

lemma modSq (a : ℤ) : a^2 % 2 = a % 2 := by
  rw [sq,Int.mul_emod]
  rcases (show a%2=0 ∨ a%2=1 by omega) with h|h <;> rw [h] <;> decide +kernel

lemma odd_sign {n : ℕ} {p : ℤ × ℤ} (h : ¬ 2 ∣ n) (hp : p ∈ pts n) :
    chi p.1 = -chi p.2 := by
  have m := congrArg (· % (2:ℤ)) (pts_mem.mp hp)
  rw [Int.add_emod,modSq,modSq] at m
  unfold chi
  split_ifs <;> first | omega | simp

lemma rotate (w : ℤ × ℤ → F) (n : ℕ) :
    ∑ p ∈ pts (2*n), w p = ∑ p ∈ pts n, w (rot p) := by
  symm
  apply sum_bij (fun p _ => rot p)
  · intro p hp
    rw [pts_mem] at *
    simp only [rot, Nat.cast_mul, Nat.cast_ofNat, hp]
    ring
  · intro p _ q _ he
    simp only [rot,Prod.mk.injEq] at he
    exact Prod.ext (by omega) (by omega)
  · intro p hp
    rw [pts_mem, Nat.cast_mul, Nat.cast_ofNat] at hp
    have par : p.1 % 2 = p.2 % 2 := by
      have m := congrArg (· % (2:ℤ)) hp
      rw [Int.add_emod,modSq,modSq] at m
      omega
    let q := ((p.1+p.2)/2,(p.1-p.2)/2)
    have he : rot q = p := by apply Prod.ext <;> simp only [rot,q] <;> omega
    refine ⟨q,?_,he⟩
    rw [← he] at hp
    simp only [rot] at hp
    rw [pts_mem]
    nlinarith
  · intros; rfl

lemma signs (p : ℤ × ℤ) :
    chi (rot p).1 = chi p.1 * chi p.2 ∧ chi (rot p).2 = chi p.1 * chi p.2 ∧
    (chi p.1 * chi p.2)^2 = 1 := by
  unfold rot chi
  split_ifs <;> first | omega | norm_num

/-- Two simultaneous duplication formulas, with the odd norms canceled. -/
lemma binary :
    theta chi * theta uni = (E (theta chi))^2 ∧
    (theta chi)^2 + (theta uni)^2 = 2 * (E (theta uni))^2 := by
  have eq : theta chi * theta uni + theta uni * theta chi =
      2 * (E (theta chi))^2 ∧
      (theta chi)^2 + (theta uni)^2 = 2 * (E (theta uni))^2 := by
    constructor <;> ext n <;>
      simp only [sq, ← map_mul E, two_mul, map_add, theta_mul, ← sum_add_distrib, uni,
        one_mul,mul_one] <;> by_cases h : 2 ∣ n
    · obtain ⟨m,rfl⟩ := h
      rw [E, coeff_expand_mul, theta_mul, ← sum_add_distrib, rotate]
      exact sum_congr rfl fun p _ => by rw [(signs p).1, (signs p).2.1]
    · rw [E,coeff_expand_of_not_dvd 2 _ _ h, add_zero]
      exact sum_eq_zero fun p hp => by rw [odd_sign h hp,neg_add_cancel]
    · obtain ⟨m,rfl⟩ := h
      rw [E,coeff_expand_mul, theta_mul, ← sum_add_distrib, rotate]
      exact sum_congr rfl fun p _ => by
        rw [(signs p).1,(signs p).2.1, ← sq, (signs p).2.2]; simp [uni]
    · rw [E,coeff_expand_of_not_dvd 2 _ _ h, add_zero]
      exact sum_eq_zero fun p hp => by
        rw [odd_sign h hp]; unfold chi; split <;> ring
  exact ⟨by have h := eq.1; grind only, eq.2⟩
end OC

namespace OC
open PowerSeries Finset
noncomputable section

def A := theta chi
def U : S := E A * A⁻¹

lemma ca : constantCoeff A = 1 := by
  rw [← coeff_zero_eq_constantCoeff, A, theta, coeff_mk, part, map_sum]
  simp [box,chi]

lemma la : coeff 1 A = -2 := by
  have h : box 1 = {(-1:ℤ),0,1} := by ext i; simp only [box_mem,mem_insert,mem_singleton]; omega
  rw [A,theta, coeff_mk, part,h, map_sum]
  norm_num [coeff_C_mul_X_pow,chi]

lemma cu : constantCoeff U = 1 := by
  rw [U,map_mul,constE,constantCoeff_inv,ca,inv_one,one_mul]

lemma step : E A = A * U := by
  rw [U, mul_left_comm, PowerSeries.mul_inv_cancel _ (by rw [ca]; exact one_ne_zero), mul_one]

lemma lu : coeff 1 U = 2 := by
  have h := oneE A
  rw [step,coeff_one_mul,ca,la,cu] at h
  grind only

theorem apair : Pair A U := by
  refine ⟨ca,cu,lu,step,?_⟩
  have h : A * theta uni = (E A)^2 := binary.1
  have hc : theta uni = A * U^2 := by
    apply mul_left_cancel₀ (nz ca)
    rw [h,step]; ring
  have g : A^2 + (theta uni)^2 = 2 * (E (theta uni))^2 := binary.2
  rw [hc,map_mul,step,map_pow] at g
  apply mul_left_cancel₀ (pow_ne_zero 2 (nz ca))
  rw [map_pow]; linear_combination -g
end
end OC
