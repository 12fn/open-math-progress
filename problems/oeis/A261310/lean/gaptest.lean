import Mathlib
namespace OMA.S_oeis_a261310

/-- The sequence A261310: `a 1 = 1` and `a (n + 1) = |a n - gcd (a n) (10 * n + 9)|` for `n ≥ 1`. -/
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => if n = 0 then 1 else Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (10 * n + 9) : ℤ))
end OMA.S_oeis_a261310
open OMA.S_oeis_a261310

namespace ZeroSpacing

def X (t : ℕ) := 10 * t + 9
def C (t : ℕ) := X t + 10 * a t
def r (c : ℕ) := if 3 ∣ c then 4 else 0

theorem step {t : ℕ} (ht : 1 ≤ t) (hv : 0 < a t) :
    a (t+1) + Nat.gcd (a t) (X t) = a t := by
  have h := Nat.gcd_le_left (X t) hv
  unfold X at *
  rw [a.eq_2, if_neg (by omega), ← Int.natCast_sub h]
  simpa using Nat.sub_add_cancel h

theorem reset {t : ℕ} (ht : 1 ≤ t) (hv : a t = 0) : a (t+1) = X t := by
  rw [a.eq_2, if_neg (by omega), hv]
  simp only [Nat.gcd_zero_left, Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
  rfl

theorem charge {t g c : ℕ} (h : 1 < g) (hd : g ∣ X t)
    (he : c + 10*g = C t + 10) (hc : g ∣ C t) :
    7 + r c ≤ g + r (C t) := by
  have h2 : g ≠ 2 := by rintro rfl; unfold X at hd; omega
  have h4 : g ≠ 4 := by rintro rfl; unfold X at hd; omega
  have h5 : g ≠ 5 := by rintro rfl; unfold X at hd; omega
  have h6 : g ≠ 6 := by rintro rfl; unfold X at hd; omega
  have h8 : g ≠ 8 := by rintro rfl; unfold X at hd; omega
  have h10 : g ≠ 10 := by rintro rfl; unfold X at hd; omega
  have h3 : g = 3 ∨ g = 9 → 3 ∣ C t := by
    rintro (rfl | rfl) <;> omega
  unfold r
  split_ifs <;> omega

theorem dec_mod {u q : ℕ} (hq : 1 < q) (h : ¬ q ∣ (u+1)) :
    (u+1) % q = u % q + 1 := by
  rw [← Nat.mod_add_mod]
  have hlt := Nat.mod_lt u (show 0 < q by omega)
  apply Nat.mod_eq_of_lt
  by_contra hge
  apply h
  apply Nat.dvd_of_mod_eq_zero
  rw [← Nat.mod_add_mod, show u % q + 1 = q by omega, Nat.mod_self]

theorem budget {b : ℕ} (hb : 1 ≤ b) (hz : a b = 0)
    {t : ℕ} (ht : b + 1 ≤ t) (hn : ∀ i, b < i → i < t → a i ≠ 0) :
    ∀ q, 1 < q → q ∣ C t →
    13*(t-(b+1)) + 7*a t + r (C t) + 6*(a t % q) ≤ 7*X b + 4 + 6*(q-1) := by
  induction t, ht using Nat.le_induction with
  | base =>
    intro q hq _
    rw [reset hb hz]
    have := Nat.mod_lt (X b) (show 0 < q by omega)
    unfold r
    split <;> omega
  | succ t ht ih =>
    specialize ih (fun i hi hit => hn i hi (by omega))
    let g := Nat.gcd (a t) (X t)
    have hp : 0 < a t := Nat.pos_of_ne_zero (hn t ht (by omega))
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hp
    have hs : a (t+1) + g = a t := step (by omega) hp
    have he : C (t+1) + 10*g = C t + 10 := by unfold C X; omega
    have hx : g ∣ X t := Nat.gcd_dvd_right _ _
    have hv : g ∣ a t := Nat.gcd_dvd_left _ _
    have hc : g ∣ C t := dvd_add hx (dvd_mul_of_dvd_right hv 10)
    intro q hq hd
    by_cases hu : g = 1
    · have eq : C (t+1) = C t := by omega
      rw [eq] at hd ⊢
      have hnd : ¬ q ∣ a t := by
        intro h
        have hX := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right h 10)).mpr hd
        have hh : q ∣ g := Nat.dvd_gcd h hX
        rw [hu] at hh
        have := Nat.eq_one_of_dvd_one hh
        omega
      rw [hu] at hs
      have hmod := dec_mod (u := a (t+1)) hq (hs.symm ▸ hnd)
      rw [hs] at hmod
      specialize ih q hq hd
      omega
    · have hgt : 1 < g := by omega
      have hr := charge hgt hx he hc
      specialize ih g hgt hc
      rw [Nat.mod_eq_zero_of_dvd hv] at ih
      have := Nat.mod_lt (a (t+1)) (show 0 < q by omega)
      omega

theorem small_gap {b n : ℕ} (hb : 1 ≤ b) (hz : a b = 0)
    (ht : b < n) (hn : ∀ i, b < i → i < n → a i ≠ 0)
    (hzero : a n = 0) (hcomp : ¬ (X n).Prime) :
    13*(n-(b+1)) + 2 + r (X n) ≤ 7*X b + 6*(X n).sqrt := by
  have hs := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (show 0 < X n by unfold X; omega) hcomp)
  have hp := (Nat.minFac_prime (show X n ≠ 1 by unfold X; omega)).one_lt
  have hc : C n = X n := by simp [C, hzero]
  have h := budget hb hz ht hn (X n).minFac hp (hc.symm ▸ Nat.minFac_dvd (X n) : (X n).minFac ∣ C n)
  rw [hc, hzero] at h
  omega

def g (t : ℕ) := Nat.gcd (a t) (X t)
def H (t : ℕ) := X t - a t

structure Cycle (b n : ℕ) : Prop where
  pos : 1 ≤ b
  start : a b = 0
  lt : b < n
  mid : ∀ i, b < i → i < n → a i ≠ 0
  stop : a n = 0

namespace Cycle

variable {b n : ℕ} (h : Cycle b n)
include h

theorem pos_g {i : ℕ} (lo : b < i) (hi : i < n) : 0 < g i :=
  Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (h.mid i lo hi))

theorem advance {i : ℕ} (lo : b < i) (hi : i < n) :
    a (i+1) + g i = a i :=
  step (by omega) (Nat.pos_of_ne_zero (h.mid i lo hi))

theorem decrease {i j : ℕ} (lo : b < i) (ij : i ≤ j) (hi : j ≤ n) :
    a j + (j-i) ≤ a i := by
  induction j, ij using Nat.le_induction with
  | base => omega
  | succ j ij ih =>
    have := h.advance (lo.trans_le ij) hi
    have := h.pos_g (lo.trans_le ij) hi
    specialize ih (by omega)
    omega

theorem size {i : ℕ} (lo : b < i) (hi : i ≤ n) :
    a i < X i ∧ X i ≤ 12 * X b := by
  have hs := reset h.pos h.start
  have hb := h.pos
  have := h.decrease (i := b+1) (by omega) lo hi
  unfold X at *
  omega

theorem hstep {i : ℕ} (lo : b < i) (hi : i < n) :
    H (i+1) = H i + g i + 10 ∧ g i ≤ H i := by
  have h1 := (h.size lo hi.le).1
  have h2 := h.advance lo hi
  have hd : g i ∣ H i := Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  refine ⟨?_, Nat.le_of_dvd (Nat.sub_pos_of_lt h1) hd⟩
  unfold H X at *
  omega

theorem separation {i j : ℕ} (lo : b < i) (ij : i < j) (hi : j < n) :
    g i * g j ≤ X i * (H j - (H i + g i)) := by
  have hu := h.advance lo (ij.trans hi)
  have hv : a j ≤ a (i+1) := by
    have := h.decrease (i := i+1) (by omega) ij hi.le
    omega
  have hxi : a (i+1) ≤ X i := by have := (h.size lo (ij.trans hi).le).1; omega
  have hxj : a j < X j := (h.size (lo.trans ij) hi.le).1
  have hxx : X i < X j := by unfold X; omega
  have hpos := Nat.pos_of_ne_zero (h.mid j (lo.trans ij) hi)
  have hdiv : g i ∣ a (i+1) :=
    (Nat.dvd_add_iff_left (dvd_refl (g i))).mpr (hu.symm ▸ (Nat.gcd_dvd_left (a i) (X i) : g i ∣ a i))
  have hD : g i * g j ∣ a (i+1) * X j - X i * a j :=
    Nat.dvd_sub (Nat.mul_dvd_mul hdiv (Nat.gcd_dvd_right _ _))
      (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hlt : X i * a j < a (i+1) * X j := by
    rw [mul_comm (X i)]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hxx hpos) (Nat.mul_le_mul_right _ hv)
  have he : H j - (H i + g i) = (X j - X i) + (a (i+1) - a j) := by
    have := (h.size lo (ij.trans hi).le).1
    unfold H
    omega
  refine (Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hD).trans ?_
  rw [he, Nat.mul_add]
  have heq : a (i+1) * X j - X i * a j =
      a (i+1) * (X j - X i) + X i * (a (i+1) - a j) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_comm (a (i+1)) (X i)]
    have h₁ := Nat.mul_le_mul_left (X i) hv
    have h₂ := Nat.mul_le_mul_left (a (i+1)) hxx.le
    rw [mul_comm (a (i+1)) (X i)] at h₂
    omega
  rw [heq]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hxi) _

end Cycle

def J : ℕ → ℕ
  | 0 => 0
  | t+1 => J t + if 1 < g t then 1 else 0

theorem jmono : Monotone J :=
  monotone_nat_of_le_succ (fun t => by rw [J]; omega)

def K (b n : ℕ) := J n - J (b+1)

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

end Cycle
def B (b : ℕ) := (11*X b+10).sqrt
namespace Cycle

end Cycle

def L (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => L b t + if B b < g t then 1 else 0

def G (b n : ℕ) := L b n - L b (b+1)

theorem mono_L (b : ℕ) : Monotone (L b) :=
  monotone_nat_of_le_succ (fun t => by rw [L]; omega)

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

end Cycle
namespace Cycle

end Cycle

def Heavy (b Q d i : ℕ) := B b < g i ∧ X b ≤ Q^d * g i

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem heavy_no_large {Q d u v : ℕ} (hu : b < u) (huv : u ≤ v) (hv : v ≤ n)
    (hn : ∀ i, u ≤ i → i < v → ¬ Heavy b Q d i) :
    Q^d * H v ≤ Q^d * (H u + 11*(v-u) + (J v - J u)*B b) + (L b v - L b u)*X b := by
  induction v, huv using Nat.le_induction with
  | base => simp
  | succ v huv ih =>
    specialize ih (by omega) (fun i hi hiv => hn i hi (by omega))
    have hj := mono_L b huv
    have hJ := jmono huv
    have hB : 1 ≤ B b := Nat.le_sqrt.mpr (by omega)
    rw [(h.hstep (hu.trans_le huv) hv).1, L, J, show v+1-u = v-u+1 by omega]
    by_cases hg : B b < g v
    · have hh : Q^d * g v < X b := lt_of_not_ge (fun hq => hn v huv (by omega) ⟨hg,hq⟩)
      rw [if_pos hg, if_pos (show 1 < g v by omega),
        show L b v + 1 - L b u = L b v - L b u + 1 by omega,
        show J v + 1 - J u = J v - J u + 1 by omega]
      nlinarith only [ih, hh, Nat.zero_le (Q^d), Nat.zero_le (Q^d * B b)]
    rw [if_neg hg, Nat.add_zero (L b v)]
    split
    · rw [show J v + 1 - J u = J v - J u + 1 by omega]
      nlinarith only [ih, Nat.zero_le (Q^d), Nat.mul_le_mul_left (Q^d) (le_of_not_gt hg)]
    · rename_i hu'
      rw [Nat.add_zero (J v)]
      nlinarith only [ih, Nat.mul_le_mul_left (Q^d) (le_of_not_gt hu')]

theorem candidate_cap {i : ℕ} (lo : b < i) (hi : i ≤ n) :
    C i ≤ 11*X b+10 := by
  have hs := reset h.pos h.start
  have := h.decrease (i := b+1) (by omega) lo hi
  unfold C X at *
  omega

theorem time_bound (hcomp : ¬ (X n).Prime) :
    n-(b+1) ≤ (K b n+1) * (11 * X b + 10).sqrt := by
  let B := (11 * X b + 10).sqrt
  have bound (t : ℕ) (ht : b+1 ≤ t) (hi : t ≤ n) :
      ∀ q, 1 < q → q ∣ C t →
        t-(b+1) + a t % q < (J t-J (b+1))*B + q := by
    induction t, ht using Nat.le_induction with
    | base =>
      intro q hq _
      simpa using Nat.mod_lt (a (b+1)) (show 0 < q by omega)
    | succ t ht ih =>
      specialize ih (by omega)
      have hs := h.advance ht hi
      have hg := h.pos_g ht hi
      have hx : g t ∣ X t := Nat.gcd_dvd_right _ _
      have hv : g t ∣ a t := Nat.gcd_dvd_left _ _
      intro q hq hd
      rw [J]
      split
      · rename_i hgt
        have hc : g t ∣ C t := dvd_add hx (dvd_mul_of_dvd_right hv 10)
        have hlarge : g t < C t := by unfold C X; omega
        have hc' := Nat.not_prime_of_dvd_of_lt hc hgt hlarge
        have hmin := (Nat.minFac_prime (show C t ≠ 1 by omega)).one_lt
        have hsq : (C t).minFac ≤ B :=
          (Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hc')).trans
            (Nat.sqrt_le_sqrt (h.candidate_cap ht (by omega)))
        specialize ih _ hmin (Nat.minFac_dvd _)
        have hj := jmono ht
        rw [show J t+1-J (b+1) = J t-J (b+1)+1 by omega, Nat.add_mul, one_mul]
        have := Nat.mod_lt (a (t+1)) (show 0 < q by omega)
        omega
      · rename_i hng
        rw [Nat.add_zero (J t)]
        have hu : g t = 1 := by omega
        have eq : C (t+1) = C t := by unfold C X; omega
        rw [eq] at hd
        have hnd : ¬ q ∣ a t := by
          intro hqv
          have hX := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hqv 10)).mpr hd
          have hh : q ∣ g t := Nat.dvd_gcd hqv hX
          rw [hu] at hh
          have := Nat.eq_one_of_dvd_one hh
          omega
        rw [hu] at hs
        have hmod := dec_mod (u := a (t+1)) hq (hs.symm ▸ hnd)
        rw [hs] at hmod
        specialize ih q hq hd
        omega
  have hc : C n = X n := by simp [C, h.stop]
  have hc' := h.candidate_cap h.lt le_rfl
  rw [hc] at hc'
  have hmin := (Nat.minFac_prime (show X n ≠ 1 by unfold X; omega)).one_lt
  have hsq : (X n).minFac ≤ B :=
    (Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by unfold X; omega) hcomp)).trans
      (Nat.sqrt_le_sqrt hc')
  have := bound n h.lt le_rfl _ hmin (by rw [hc]; exact Nat.minFac_dvd _)
  change n-(b+1) ≤ (K b n+1)*B
  rw [K, Nat.add_mul, one_mul]
  omega


end Cycle

def cost (b n : ℕ) := 20+11*(n-(b+1))+K b n*B b
def Bounded (b n W k z : ℕ) := ∀ t, b < t → t ≤ n → G b t ≤ k → W*H t ≤ z*X b

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

omit h in
theorem cost_interval {u v : ℕ} (hu : b < u) (huv : u ≤ v) (hv : v ≤ n) :
    20+11*(v-u)+(J v-J u)*B b ≤ cost b n := by
  have hv' := jmono hv
  have hu' := jmono (show b+1 ≤ u from hu)
  have hsub : J v-J u ≤ K b n := by unfold K; omega
  have := Nat.mul_le_mul_right (B b) hsub
  unfold cost
  omega

end Cycle
open Finset

def square (M : ℕ) := Icc 1 M ×ˢ Icc 1 M
def triangle (M N x y : ℕ) := (square M).filter fun z =>
  Nat.Coprime z.1 z.2 ∧ (x+1)*z.1 + (y+1)*z.2 ≤ N+1

theorem mem_triangle {a b M N x y : ℕ} :
    (a,b) ∈ triangle M N x y ↔
      ((1 ≤ a ∧ a ≤ M) ∧ (1 ≤ b ∧ b ≤ M)) ∧
      Nat.Coprime a b ∧ (x+1)*a + (y+1)*b ≤ N+1 := by
  simp [triangle, square]

theorem tri_size (M N x y : ℕ) :
    (triangle M N x y).card ≤
      (triangle M N x (x+y+1)).card + (triangle M N (x+y+1) y).card + 1 := by
  let l : ℕ × ℕ → ℕ × ℕ := fun (a,b) => (a+b,b)
  let r : ℕ × ℕ → ℕ × ℕ := fun (a,b) => (a,a+b)
  have hs : triangle M N x y ⊆ insert (1,1)
      ((triangle M N x (x+y+1)).image l ∪ (triangle M N (x+y+1) y).image r) := by
    rintro ⟨a,b⟩ hz
    obtain ⟨⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩, hp, ht⟩ := mem_triangle.mp hz
    rcases lt_trichotomy b a with h | h | h
    · apply mem_insert_of_mem
      apply mem_union_left
      refine mem_image.mpr ⟨(a-b,b), mem_triangle.mpr ⟨by omega,
        (Nat.coprime_sub_self_left h.le).mpr hp, ?_⟩, ?_⟩
      · nlinarith only [ht, congrArg (fun k => (x+1)*k) (Nat.sub_add_cancel h.le)]
      · simp [l, Nat.sub_add_cancel h.le]
    · subst b
      have := (Nat.coprime_self a).mp hp
      simp [this]
    · apply mem_insert_of_mem
      apply mem_union_right
      refine mem_image.mpr ⟨(a,b-a), mem_triangle.mpr ⟨by omega,
        (Nat.coprime_sub_self_right h.le).mpr hp, ?_⟩, ?_⟩
      · nlinarith only [ht, congrArg (fun k => (y+1)*k) (Nat.sub_add_cancel h.le)]
      · simp [r, Nat.add_sub_of_le h.le]
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _))

theorem tri_empty {M N x y : ℕ} (h : N < x+y+1) :
    triangle M N x y = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨a,b⟩ hz
  obtain ⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, _, ht⟩ := mem_triangle.mp hz
  have := Nat.le_mul_of_pos_right (x+1) ha
  have := Nat.le_mul_of_pos_right (y+1) hb
  omega

theorem sum_floor (M k : ℕ) (hk : 2 ≤ k) :
    4*k*(∑ d ∈ Ico 2 (k+1), (M/d)^2) + 4*M^2 ≤ 3*k*M^2 := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [sum_Ico_succ_top le_rfl, Ico_self, sum_empty]
    have h := Nat.div_mul_le_self M 2
    nlinarith only [Nat.mul_le_mul h h]
  | succ k hk ih =>
    rw [sum_Ico_succ_top (show 2 ≤ k+1 by omega)]
    have hh := Nat.div_mul_le_self M (k+1)
    have hq : k*(k+1)*(M/(k+1))^2 ≤ M^2 := by
      have h1 := Nat.mul_le_mul_right ((M/(k+1))^2)
        (Nat.mul_le_mul_right (k+1) (Nat.le_succ k))
      nlinarith only [h1, Nat.mul_le_mul hh hh]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
    nlinarith only [Nat.mul_le_mul_left (k+1) ih, hq]

theorem sq_card (M : ℕ) : (square M).card = M^2 := by
  simp [square, Nat.card_Icc, pow_two]

def multiples (M d : ℕ) :=
  (square (M/d)).image (fun z => (d*z.1, d*z.2))

theorem cover {M N : ℕ} (hM : 5*M ≤ N+1) :
    square M ⊆ triangle M N 2 1 ∪ (Ico 2 (M+1)).biUnion (multiples M) := by
  rintro ⟨a,b⟩ hab
  have hh : (1 ≤ a ∧ a ≤ M) ∧ (1 ≤ b ∧ b ≤ M) := by
    simpa [square] using hab
  by_cases h : a.Coprime b
  · exact mem_union_left _ (mem_triangle.mpr ⟨hh,h,by omega⟩)
  let d := a.gcd b
  have hd : 2 ≤ d := by
    have hd1 : d ≠ 1 := h
    have hd2 : 0 < d := Nat.gcd_pos_of_pos_left _ hh.1.1
    omega
  have ha : d ∣ a := Nat.gcd_dvd_left _ _
  have hb : d ∣ b := Nat.gcd_dvd_right _ _
  have hda := Nat.le_of_dvd hh.1.1 ha
  have hdb := Nat.le_of_dvd hh.2.1 hb
  apply mem_union_right
  refine mem_biUnion.mpr ⟨d, mem_Ico.mpr ⟨hd,by omega⟩, ?_⟩
  unfold multiples
  refine mem_image.mpr ⟨(a/d,b/d), ?_, ?_⟩
  · simp only [square, mem_product, mem_Icc]
    exact ⟨⟨Nat.div_pos hda (by omega), Nat.div_le_div_right hh.1.2⟩,
           ⟨Nat.div_pos hdb (by omega), Nat.div_le_div_right hh.2.2⟩⟩
  · simp [Nat.mul_div_cancel' ha, Nat.mul_div_cancel' hb]

theorem tri_lower {M N : ℕ} (hm : 2 ≤ M) (hM : 5*M ≤ N+1) :
    M^2 ≤ 4*(triangle M N 2 1).card := by
  have hs : ((Ico 2 (M+1)).biUnion (multiples M)).card ≤
      ∑ d ∈ Ico 2 (M+1), (M/d)^2 := by
    apply card_biUnion_le.trans
    apply Finset.sum_le_sum
    intro d _
    exact card_image_le.trans (sq_card _).le
  have hh := (card_le_card (cover hM)).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left hs _))
  rw [sq_card] at hh
  have hf := sum_floor M M hm
  have hp : 0 < M := by omega
  have he := Nat.le_of_mul_le_mul_left
    (show M * (4*(∑ d ∈ Ico 2 (M+1), (M/d)^2)) ≤ M * (3*M^2) by
      nlinarith only [hf, Nat.zero_le (M^2)]) hp
  omega


theorem flip_triangle (M N x y : ℕ) :
    (triangle M N x y).card ≤ (triangle M N y x).card := by
  apply card_le_card_of_injOn Prod.swap
  · rintro ⟨a,b⟩ h
    obtain ⟨⟨ha,hb⟩,hc,hw⟩ := mem_triangle.mp h
    exact mem_triangle.mpr ⟨⟨hb,ha⟩,hc.symm,by simpa [Nat.add_comm] using hw⟩
  · exact Prod.swap_injective.injOn

theorem tri_loss (M N x d t : ℕ) :
    (triangle M N x d).card ≤ (triangle M N x (d+t)).card +
      t*(min M ((N+1)/(d+1)))^2 := by
  let L := min M ((N+1)/(d+1))
  let S := triangle M N x d \ triangle M N x (d+t)
  let f : ℕ × ℕ → ℕ × ℕ := fun (a,b) => (N+1-((x+1)*a+(d+1)*b),b)
  have hc : S.card ≤ ((range (t*L)) ×ˢ Icc 1 L).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨a,b⟩ h
      obtain ⟨hz,hm⟩ := mem_sdiff.mp h
      obtain ⟨hpair,hcp,hw⟩ := mem_triangle.mp hz
      have hb : b ≤ L := le_min hpair.2.2 ((Nat.le_div_iff_mul_le (by omega : 0 < d+1)).mpr
        (by rw [mul_comm]; omega))
      have he : N+1 < (x+1)*a+(d+t+1)*b :=
        lt_of_not_ge (fun h => hm (mem_triangle.mpr ⟨hpair,hcp,h⟩))
      rw [show d+t+1=d+1+t by omega,Nat.add_mul (d+1) t] at he
      have := Nat.mul_le_mul_left t hb
      exact mem_product.mpr ⟨mem_range.mpr (show N+1-((x+1)*a+(d+1)*b)<t*L by omega),
        mem_Icc.mpr ⟨hpair.2.1,hb⟩⟩
    · rintro ⟨a,b⟩ hp ⟨c,e⟩ hq he
      have h1 := (mem_triangle.mp (mem_sdiff.mp hp).1).2.2
      have h2 := (mem_triangle.mp (mem_sdiff.mp hq).1).2.2
      simp [f] at he
      obtain ⟨he,rfl⟩ := he
      have : a=c := Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+1) (by omega)
      rw [this]
  have hs : triangle M N x d ⊆ triangle M N x (d+t) ∪ S := by
    intro z hz
    by_cases h : z ∈ triangle M N x (d+t)
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hz,h⟩)
  rw [card_product,card_range,Nat.card_Icc, Nat.add_sub_cancel, mul_assoc, ← sq] at hc
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hc _))



theorem tri_square (M N z m : ℕ) (hm : m ≤ M) (hz : 2*(z+1)*m ≤ N+1) :
    m^2+1 ≤ 4*((triangle M N z z).card+1) := by
  by_cases h2 : 2 ≤ m
  · have hs : triangle m (5*m) 2 1 ⊆ triangle M N z z := by
      rintro ⟨a,b⟩ hu
      obtain ⟨⟨ha,hb⟩,hc,_⟩ := mem_triangle.mp hu
      exact mem_triangle.mpr ⟨by omega,hc,by
        nlinarith only [hz,Nat.mul_le_mul_left (z+1) ha.2,Nat.mul_le_mul_left (z+1) hb.2]⟩
    have := (tri_lower (N := 5*m) h2 (by omega)).trans (Nat.mul_le_mul_left 4 (card_le_card hs))
    omega
  · interval_cases m <;> (simp; omega)

theorem loss_bound (M N d t : ℕ) :
    (min M ((N+1)/(d+1)))^2 ≤ 32*(t+1)^2*((triangle M N (d+t) (d+t)).card+1) := by
  let L := min M ((N+1)/(d+1))
  let m := L/(2*(t+1))
  have hml : 2*(t+1)*m ≤ L := Nat.mul_div_le _ _
  have hmn : m ≤ M := (Nat.div_le_self L _).trans (min_le_left _ _)
  have hln : (d+1)*L ≤ N+1 := (Nat.mul_le_mul_left _ (min_le_right _ _)).trans
    (Nat.mul_div_le _ _)
  have hsz : 2*(d+t+1)*m ≤ N+1 := by
    nlinarith only [Nat.mul_le_mul_left (d+1) hml, hln, Nat.zero_le (d*t*m)]
  have hcard := tri_square M N (d+t) m hmn hsz
  have hlt : L < 2*(t+1)*(m+1) := Nat.lt_mul_div_succ _ (by omega)
  have hh : (m+1)^2 ≤ 8*((triangle M N (d+t) (d+t)).card+1) := by
    have hq : 2*m ≤ m^2 + 1 := by cases m <;> nlinarith
    nlinarith only [hcard,hq,Nat.zero_le ((triangle M N (d+t) (d+t)).card)]
  calc
    _ ≤ (2*(t+1)*(m+1))^2 := Nat.pow_le_pow_left hlt.le _
    _ = 4*(t+1)^2*(m+1)^2 := by ring
    _ ≤ 4*(t+1)^2 * (8*((triangle M N (d+t) (d+t)).card+1)) := Nat.mul_le_mul_left _ hh
    _ = _ := by ring


theorem pivot_budget (M N x y t : ℕ) :
    (triangle M N x y).card ≤
      (triangle M N x (x+y+1+t)).card + (triangle M N (x+y+1+t) y).card + 1 +
      64*8^t*((triangle M N (x+y+1+t) (x+y+1+t)).card+1) := by
  let d := x+y+1
  let L := min M ((N+1)/(d+1))
  have h1 := tri_loss M N x d t
  have h2 := (flip_triangle M N d y).trans ((tri_loss M N y d t).trans
    (Nat.add_le_add_right (flip_triangle M N y (d+t)) _))
  have hp : t*(t+1)^2 ≤ 8^t := by
    have h : t+1 ≤ 2^t := Nat.lt_two_pow_self
    calc
      _ ≤ 2^t*(2^t)^2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h _)
      _ = 8^t := by rw [← pow_mul, mul_comm t 2, pow_mul, ← mul_pow]; norm_num
  have hh : 2*(t*L^2) ≤ 64*8^t*((triangle M N (d+t) (d+t)).card+1) := by
    calc
      _ ≤ 2*(t*(32*(t+1)^2*((triangle M N (d+t) (d+t)).card+1))) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left t (loss_bound M N d t))
      _ = 64*(t*(t+1)^2)*((triangle M N (d+t) (d+t)).card+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 hp)
  have h0 := tri_size M N x y
  unfold L d at *
  omega




def level (q P d : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) :=
  S.filter fun i => P ≤ q^d * f i

theorem band_aux {q P d : ℕ} (hq : 16 ≤ q) (f : ℕ → ℕ) (k t : ℕ) (S : Finset ℕ)
    (hf : P ≤ k+t) (hsmall : ∀ i ∈ S, q^(d+t)*f i < P)
    (hcard : ∀ r, 0 < r → (level q P (d+r) f S).card ≤ 64*8^r) :
    q^(d+t)*(∑ i ∈ S, f i) ≤ 1024*8^t*P := by
  induction k generalizing t S with
  | zero =>
    have hh : P ≤ q^(d+t) := by
      have hpow := Nat.pow_le_pow_left (show 2 ≤ q by omega) (d+t)
      have := Nat.lt_two_pow_self (n := d+t)
      omega
    have hs : ∑ i ∈ S, f i = 0 := by
      apply sum_eq_zero
      intro i hi
      by_contra hn
      exact not_le_of_gt (hsmall i hi) (hh.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)))
    simp [hs]
  | succ k ih =>
    let A := level q P (d+(t+1)) f S
    let R := S \ A
    have ha : A ⊆ S := filter_subset _ _
    have hr : R ⊆ S := sdiff_subset
    have hi := ih (t+1) R (by omega) (by
      intro i h
      have he := mem_sdiff.mp h
      exact lt_of_not_ge (fun hp => he.2 (mem_filter.mpr ⟨he.1,hp⟩))) (by
      intro r h
      exact (card_le_card (filter_subset_filter _ hr)).trans (hcard r h))
    have hu : q^(d+t) * (∑ i ∈ A, f i) ≤ 64*8^(t+1)*P := by
      rw [Finset.mul_sum]
      exact (sum_le_card_nsmul _ _ _ (fun i h => (hsmall i (ha h)).le)).trans
        (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right P (hcard (t+1) (by omega)))
    have he : (∑ i ∈ S, f i) = (∑ i ∈ R, f i)+(∑ i ∈ A, f i) :=
      (sum_sdiff ha).symm
    have hl : 16*(q^(d+t) * (∑ i ∈ R, f i)) ≤ 1024*8^(t+1)*P := by
      rw [← Nat.add_assoc, pow_succ', mul_assoc] at hi
      exact (Nat.mul_le_mul_right _ hq).trans hi
    rw [he, Nat.mul_add]
    rw [pow_succ] at hl hu
    nlinarith only [hu,hl]


theorem band {q P d : ℕ} (hq : 16 ≤ q) (f : ℕ → ℕ) (S : Finset ℕ)
    (hm : 1024*P < q^d * ∑ i ∈ S, f i) :
    (∃ i ∈ S, P ≤ q^d*f i) ∨ ∃ t, 0 < t ∧ 64*8^t < (level q P (d+t) f S).card := by
  by_contra! hn
  have hh := band_aux (q := q) (P := P) (d := d) hq f P 0 S le_rfl hn.1 hn.2
  simp only [pow_zero, mul_one, Nat.add_zero] at hh
  omega


theorem spread {k R : ℕ} {S : Finset ℕ} (f : ℕ → ℕ)
    (h : k < S.card) (gap : ∀ i ∈ S, ∀ j ∈ S, i < j → f i + R ≤ f j) :
    ∃ i ∈ S, ∃ j ∈ S, i ≤ j ∧ f i+k*R ≤ f j := by
  induction k generalizing S with
  | zero =>
    obtain ⟨i,hi⟩ := card_pos.mp h
    exact ⟨i,hi,i,hi,le_rfl,by simp⟩
  | succ k ih =>
    have hs := card_pos.mp (show 0 < S.card by omega)
    let m := S.max' hs
    have hm : m ∈ S := max'_mem S hs
    have hc : k < (S.erase m).card := by rw [card_erase_of_mem hm]; omega
    obtain ⟨i,hi,j,hj,hij,hf⟩ := ih hc (fun a ha b hb =>
      gap a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
    have hlt : j < m := lt_of_le_of_ne (le_max' S _ (mem_of_mem_erase hj)) (mem_erase.mp hj).1
    have := gap j (mem_of_mem_erase hj) m hm hlt
    exact ⟨i,mem_of_mem_erase hi,m,hm,by omega,by rw [Nat.succ_mul]; omega⟩

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h
theorem cost_bound (hc : ¬ (X n).Prime) :
    cost b n ≤ (12*K b n+31)*B b := by
  have ht : n-(b+1) ≤ (K b n+1)*B b := h.time_bound hc
  have hb : 1 ≤ B b := Nat.le_sqrt.mpr (by omega)
  unfold cost
  nlinarith only [ht,hb]

theorem scale_cost {W : ℕ} (hc : ¬ (X n).Prime)
    (hs : 12*(W*(12*K b n+31))^2 ≤ X b) : W * cost b n ≤ X b := by
  have hb : 10 ≤ X b := by have := h.pos; unfold X; omega
  apply (Nat.mul_le_mul_left W (h.cost_bound hc)).trans
  rw [← mul_assoc]
  have hsq : B b ^ 2 ≤ 12 * X b :=
    by rw [sq]; exact (Nat.sqrt_le _).trans (by omega)
  have hh := Nat.mul_le_mul hs hsq
  by_contra! hbad
  nlinarith only [hh, Nat.mul_lt_mul_of_lt_of_lt hbad hbad]
end Cycle



def pool (b u v : ℕ) := (Ico u v).filter (fun i => B b < g i)

theorem mem_pool {i b u v : ℕ} : i ∈ pool b u v ↔ (u ≤ i ∧ i < v) ∧ B b < g i := by
  simp [pool]

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem pool_grow {u v : ℕ} (hu : b < u) (huv : u ≤ v) (hv : v ≤ n) :
    H v ≤ H u + 11*(v-u)+(J v-J u)*B b + ∑ i ∈ pool b u v, g i := by
  induction v, huv using Nat.le_induction with
  | base => simp [pool]
  | succ v huv ih =>
    specialize ih (by omega)
    have hs := (h.hstep (hu.trans_le huv) hv).1
    have hj := jmono huv
    have hB : 1 ≤ B b := Nat.le_sqrt.mpr (by omega)
    have hmem : v ∉ pool b u v := by simp [pool]
    rw [J]
    by_cases hg : B b < g v
    · have hp : pool b u (v+1) = insert v (pool b u v) := by
        ext i
        rw [mem_pool, mem_insert, mem_pool]
        by_cases he : i=v
        · subst i; omega
        · omega
      rw [hp,sum_insert hmem,if_pos (by omega : 1 < g v),
        show J v+1-J u=J v-J u+1 by omega, Nat.add_mul, one_mul]
      omega
    · have hp : pool b u (v+1) = pool b u v := by
        ext i
        rw [mem_pool, mem_pool]
        by_cases he : i=v
        · subst i; omega
        · omega
      rw [hp]
      split
      · rw [show J v+1-J u=J v-J u+1 by omega, Nat.add_mul, one_mul]
        omega
      · rw [Nat.add_zero (J v)]
        omega


theorem pool_inside {Q N i j x y : ℕ} (lo : b < i) (ij : i < j) (hi : j < n)
    (hq : 65536 ≤ Q) (hc : Q^N * cost b n ≤ X b)
    (hx : Heavy b Q x i) (hy : Heavy b Q y j) (hxy : x+y+1 ≤ N) :
    1024 * X b < Q^(x+y+1) * ∑ w ∈ pool b (i+1) j, g w := by
  let D := H j - (H i + g i)
  have hp : 0 < X b := by unfold X; omega
  have hm : X b ≤ 12 * Q^(x+y) * D := by
    apply Nat.le_of_mul_le_mul_left _ hp
    calc
      _ ≤ Q^x * g i * (Q^y * g j) := Nat.mul_le_mul hx.2 hy.2
      _ = Q^(x+y) * (g i * g j) := by rw [pow_add]; ring
      _ ≤ Q^(x+y) * (12*X b * D) :=
        Nat.mul_le_mul_left _ ((h.separation lo ij hi).trans
          (Nat.mul_le_mul_right _ (h.size lo (ij.trans hi).le).2))
      _ = X b * (12 * Q^(x+y) * D) := by ring

  have hh := h.pool_grow (u := i+1) (v := j) (by omega) ij hi.le
  have hh' := cost_interval (b := b) (u := i+1) (by omega) ij hi.le
  have hj := (h.hstep lo (ij.trans hi)).1
  let S := ∑ w ∈ pool b (i+1) j, g w
  have hd : D ≤ cost b n + S := by unfold D S; omega
  have hw := (Nat.mul_le_mul_right (cost b n)
    (Nat.pow_le_pow_right (show 0 < Q by omega) hxy)).trans hc
  have h1 : Q*X b ≤ 12*(Q^(x+y+1)*(cost b n+S)) := by
    calc
      _ ≤ Q*(12*Q^(x+y)*D) := Nat.mul_le_mul_left Q hm
      _ = 12*(Q^(x+y+1)*D) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)
  rw [Nat.mul_add] at h1
  have := Nat.mul_le_mul_right (X b) hq
  change 1024 * X b < Q^(x+y+1) * S
  omega


set_option maxHeartbeats 800000 in
theorem dense_divide {Q N : ℕ} (hq : 65536 ≤ Q) (hc : Q^N*cost b n ≤ X b) (M : ℕ)
    {i j x y : ℕ} (lo : b < i) (ij : i < j) (hi : j < n)
    (hx : Heavy b Q x i) (hy : Heavy b Q y j) :
    L b i + ((triangle M N x y).card+1) ≤ L b j := by
  induction len : j-i using Nat.strong_induction_on generalizing i j x y with
  | h len ih =>
    by_cases hxy : x+y+1 ≤ N
    · have hm := h.pool_inside lo ij hi hq hc hx hy hxy
      rcases band (show 16 ≤ Q by omega) g (pool b (i+1) j) hm with ⟨u,hu,hg⟩ | ⟨t,_,ht⟩
      · obtain ⟨⟨hil,huj⟩,hbu⟩ := mem_pool.mp hu
        have hhu : Heavy b Q (x+y+1) u := ⟨hbu,hg⟩
        have hl := ih (u-i) (by omega) lo hil (huj.trans hi) hx hhu rfl
        have hr := ih (j-u) (by omega) (by omega) huj hi hhu hy rfl
        have := tri_size M N x y
        omega
      · let z := x+y+1+t
        let R := (triangle M N z z).card+1
        let S := level Q (X b) z g (pool b (i+1) j)
        have members (u : ℕ) (hu : u ∈ S) : i < u ∧ u < j ∧ Heavy b Q z u := by
          obtain ⟨hp,hg⟩ := mem_filter.mp hu
          obtain ⟨⟨h1,h2⟩,h3⟩ := mem_pool.mp hp
          exact ⟨h1,h2,h3,hg⟩
        have hgap : ∀ u ∈ S, ∀ v ∈ S, u < v → L b u+R ≤ L b v := by
          intro u hu v hv huv
          obtain ⟨h1,h2,h3⟩ := members u hu
          obtain ⟨h4,h5,h6⟩ := members v hv
          exact ih (v-u) (by omega) (lo.trans h1) huv (h5.trans hi) h3 h6 rfl
        obtain ⟨u,hu,v,hv,huv,hd⟩ := spread (L b) ht hgap
        obtain ⟨h1,h2,h3⟩ := members u hu
        obtain ⟨h4,h5,h6⟩ := members v hv
        have hl := ih (u-i) (by omega) lo h1 (h2.trans hi) hx h3 rfl
        have hr := ih (j-v) (by omega) (lo.trans h4) h5 hi h6 hy rfl
        have := pivot_budget M N x y t
        unfold R at hd
        unfold z at hd hl hr
        omega
    · rw [tri_empty (by omega : N < x+y+1), card_empty]
      have hh := mono_L b (show i+1 ≤ j from ij)
      rw [L, if_pos hx.1] at hh
      omega


theorem total_pool :
    X b ≤ cost b n + ∑ i ∈ pool b (b+1) n, g i := by
  have hs := h.pool_grow (u := b+1) (by omega) h.lt le_rfl
  have h0 : H (b+1) = 10 := by rw [H, reset h.pos h.start]; unfold X; omega
  have hn : X b ≤ H n := by have := h.lt; rw [H, h.stop]; unfold X; omega
  unfold cost K
  omega

theorem half {i : ℕ} (hi : i ∈ pool b (b+1) n) : 2*g i ≤ X b + cost b n := by
  obtain ⟨⟨hbi,hin⟩,_⟩ := mem_pool.mp hi
  have hs := (h.size hbi hin.le).1
  have ha := Nat.gcd_le_left (X i) (Nat.pos_of_ne_zero (h.mid i hbi hin))
  change g i ≤ a i at ha
  have hd : g i ∣ X i - g i := Nat.dvd_sub (Nat.gcd_dvd_right _ _) (dvd_refl _)
  have := Nat.le_of_dvd (by omega : 0 < X i-g i) hd
  unfold X cost at *
  omega

theorem top_pivots {Q M : ℕ} (hq : 65536 ≤ Q) (hc : Q^(5*M)*cost b n ≤ X b)
    (hm : 0 < M) :
    ∃ t, (if t = 0 then 1 else 64*8^t) <
      (level Q (X b) (1+t) g (pool b (b+1) n)).card := by
  let S := pool b (b+1) n
  have hp : 0 < X b := by unfold X; omega
  have hu : 65536*cost b n ≤ X b := (Nat.mul_le_mul_right _
    (hq.trans (by simpa using (Nat.pow_le_pow_right (by omega : 0 < Q)
      (by omega : 1 ≤ 5*M))))).trans hc
  have hall : X b ≤ cost b n + ∑ i ∈ S, g i := h.total_pool
  have h0 : 1024*X b < Q^1 * ∑ i ∈ S, g i := by
    rw [pow_one]
    have := Nat.mul_le_mul_right (∑ i ∈ S, g i) hq
    omega
  rcases band (show 16 ≤ Q by omega) g S h0 with ⟨i,hi,hgi⟩ | ⟨t,ht,hc'⟩
  · have hhalf := h.half hi
    have he := add_sum_erase S g hi
    have h1 : 1024*X b < Q^1 * ∑ j ∈ S.erase i, g j := by
      rw [pow_one]
      have := Nat.mul_le_mul_right (∑ j ∈ S.erase i, g j) hq
      omega
    rcases band (show 16 ≤ Q by omega) g (S.erase i) h1 with ⟨j,hj,hgj⟩ | ⟨t,ht,hc'⟩
    · refine ⟨0, ?_⟩
      rw [if_pos rfl, Nat.add_zero]
      exact one_lt_card.mpr ⟨j,mem_filter.mpr ⟨mem_of_mem_erase hj,hgj⟩,i,
        mem_filter.mpr ⟨hi,hgi⟩,(mem_erase.mp hj).1⟩
    · refine ⟨t,?_⟩
      rw [if_neg ht.ne']
      exact hc'.trans_le (card_le_card (filter_subset_filter _ (erase_subset _ _)))
  · exact ⟨t, by rw [if_neg ht.ne']; exact hc'⟩


omit h in
theorem many_fit (M t : ℕ) :
    M^2 ≤ 4*((if t=0 then 1 else 64*8^t)*
      ((triangle M (5*M) (1+t) (1+t)).card+1)) := by
  by_cases ht : t = 0
  · subst t
    rw [if_pos rfl,one_mul]
    exact (Nat.le_succ _).trans (tri_square M (5*M) (1+0) M le_rfl (by omega))
  rw [if_neg ht]
  let m := M/(t+1)
  have hml : (t+1)*m ≤ M := Nat.mul_div_le _ _
  have hmn : m ≤ M := Nat.div_le_self _ _
  have hsz : 2*(1+t+1)*m ≤ 5*M+1 := by nlinarith
  have hcard := tri_square M (5*M) (1+t) m hmn hsz
  have hlt : M < (t+1)*(m+1) := Nat.lt_mul_div_succ _ (by omega)
  have hh : (m+1)^2 ≤ 8*((triangle M (5*M) (1+t) (1+t)).card+1) := by
    have hq : 2*m ≤ m^2+1 := by cases m <;> nlinarith
    nlinarith only [hcard,hq]
  have hp : (t+1)^2 ≤ 8^t := by
    have h : t+1 ≤ 2^t := Nat.lt_two_pow_self
    refine (Nat.pow_le_pow_left h 2).trans ?_
    rw [← pow_mul, mul_comm t 2, pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hm := (Nat.pow_le_pow_left hlt.le 2)
  rw [mul_pow] at hm
  exact hm.trans ((Nat.mul_le_mul hp hh).trans (by
    nlinarith only [Nat.zero_le (8^t*((triangle M (5*M) (1+t) (1+t)).card+1))]))

theorem absolute_quadratic {Q M : ℕ} (hq : 65536 ≤ Q)
    (hc : Q^(5*M)*cost b n ≤ X b) :
    M^2 ≤ 4*G b n := by
  by_cases hm : M = 0
  · simp [hm]
  obtain ⟨t,ht⟩ := h.top_pivots hq hc (Nat.pos_of_ne_zero hm)
  let S := level Q (X b) (1+t) g (pool b (b+1) n)
  let R := (triangle M (5*M) (1+t) (1+t)).card+1
  have members (i : ℕ) (hi : i ∈ S) : b < i ∧ i < n ∧ Heavy b Q (1+t) i := by
    obtain ⟨hp,hg⟩ := mem_filter.mp hi
    obtain ⟨⟨h1,h2⟩,h3⟩ := mem_pool.mp hp
    exact ⟨h1,h2,h3,hg⟩
  have gap : ∀ i ∈ S, ∀ j ∈ S, i < j → L b i+R ≤ L b j := by
    intro i hi j hj hij
    exact h.dense_divide hq hc M (members i hi).1 hij (members j hj).2.1
      (members i hi).2.2 (members j hj).2.2
  obtain ⟨i,hi,j,hj,_,hd⟩ := spread (L b) ht gap
  have := mono_L b (show b+1 ≤ i from (members i hi).1)
  have := mono_L b (members j hj).2.1.le
  have he := many_fit M t
  unfold R at hd
  unfold G
  omega


theorem fixed_bound (hc : ¬ (X n).Prime) :
    X b < 12*(65536^(10*((G b n).sqrt+1))*(12*K b n+31))^2 := by
  by_contra! hh
  have h0 := h.scale_cost hc hh
  rw [show 10*((G b n).sqrt+1)=5*(2*((G b n).sqrt+1)) by omega] at h0
  have h1 := h.absolute_quadratic (le_refl 65536) h0
  have hs := Nat.lt_succ_sqrt (G b n)
  nlinarith only [h1,hs]

end Cycle

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h
theorem count_big {t : ℕ} (lo : b+1 ≤ t) (hi : t ≤ n) :
    H t ≤ 2^(G b t) * (10 + 11*(t-(b+1)) + K b t * B b) := by
  induction t, lo using Nat.le_induction with
  | base =>
    rw [H, reset h.pos h.start]
    simp [G, K, X]; omega
  | succ t ht ih =>
    specialize ih (by omega)
    have hs := h.hstep ht hi
    have hg := h.pos_g ht hi
    have hB : 1 ≤ B b := Nat.le_sqrt.mpr (by omega)
    have hpow : 1 ≤ 2^G b t := Nat.one_le_pow _ _ (by decide)
    have hG : G b (t+1) = G b t + if B b < g t then 1 else 0 := by
      have := mono_L b ht
      rw [G, G, L]
      split <;> omega
    have hK : K b (t+1) = K b t + if 1 < g t then 1 else 0 := by
      have := jmono ht
      rw [K, K, J]
      split <;> omega
    rw [hG, hK, hs.1, show t+1-(b+1) = t-(b+1)+1 by omega]
    by_cases hbig : B b < g t
    · rw [if_pos hbig, if_pos (by omega : 1 < g t), pow_succ]
      nlinarith only [ih, hs.2, hpow, Nat.zero_le (2^G b t * B b)]
    rw [if_neg hbig, Nat.add_zero (G b t)]
    split
    · nlinarith only [ih, hpow, le_of_not_gt hbig, Nat.mul_le_mul_right (B b) hpow]
    · rename_i hu
      rw [Nat.add_zero (K b t)]
      nlinarith only [ih, hpow, le_of_not_gt hu]

theorem no_big {t : ℕ} (lo : b+1 ≤ t) (hi : t ≤ n) (hz : G b t = 0) :
    X b ≤ a t + (t-(b+1)) + K b t * B b := by
  induction t, lo using Nat.le_induction with
  | base => rw [reset h.pos h.start]; omega
  | succ t ht ih =>
    have hl := mono_L b ht
    have ht' := mono_L b (show b+1 ≤ t+1 by omega)
    unfold G at hz
    rw [L] at hz
    have hs := h.advance ht hi
    have hB : g t ≤ B b := by split at hz <;> omega
    rw [if_neg (not_lt.mpr hB)] at hz
    specialize ih (by omega) (by unfold G; omega)
    have hK : K b (t+1) = K b t + if 1 < g t then 1 else 0 := by
      have := jmono ht
      rw [K, K, J]
      split <;> omega
    rw [hK, Nat.add_mul]
    split
    · rw [one_mul]; omega
    · rw [zero_mul]; omega

theorem oversized (hcomp : ¬ (X n).Prime) :
    X b ≤ 2^G b n * (12*K b n+21) * B b ∧
      (G b n = 0 → X b ≤ (2*K b n+1)*B b) := by
  have ht : n-(b+1) ≤ (K b n+1)*B b := h.time_bound hcomp
  have hb : 1 ≤ B b := Nat.le_sqrt.mpr (by omega)
  constructor
  · have hh := h.count_big h.lt le_rfl
    have hx : X b ≤ H n := by
      rw [H, h.stop]
      have := h.lt
      unfold X
      omega
    rw [Nat.mul_assoc]
    exact (hx.trans hh).trans (Nat.mul_le_mul_left _ (by nlinarith only [ht,hb]))
  · intro hz
    have hh := h.no_big h.lt le_rfl hz
    rw [h.stop] at hh
    nlinarith only [ht,hh]


omit h in
theorem growth_estimate {d k m p : ℕ} (hp : 0 < p) (hd : d = Nat.log 2 p)
    (hk : k^4 ≤ p) (hm : 2*m+2*(d/4+1)+15 ≤ d) :
    12*(2^m*(12*k+31))^2 ≤ p := by
  let u := d/4+1
  have hu : k ≤ 2^u := by
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    rw [← pow_mul]
    exact hk.trans ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le.trans
      (Nat.pow_le_pow_right (by decide) (by unfold u; omega)))
  have ht : 12*k+31 ≤ 43*2^u := by
    have := Nat.two_pow_pos u
    omega
  calc
    _ ≤ 12*(2^m*(43*2^u))^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ht) _)
    _ = (12*43^2)*2^(2*m+2*u) := by
      rw [pow_add (2:ℕ) (2*m) (2*u), mul_comm 2 m, mul_comm 2 u, pow_mul, pow_mul]
      ring
    _ ≤ 2^15*2^(2*m+2*u) := Nat.mul_le_mul_right _ (by decide)
    _ = 2^(15+(2*m+2*u)) := (pow_add _ _ _).symm
    _ ≤ p := Nat.pow_le_of_le_log hp.ne' (by unfold u; omega)


theorem prime_by_growth (hd : 180 ≤ Nat.log 2 (X b))
    (hk : (K b n)^4 ≤ X b)
    (hg : 5*G b n ≤ Nat.log 2 (X b) ∨
          640000*G b n ≤ (Nat.log 2 (X b))^2) : (X n).Prime := by
  by_contra hc
  let d := Nat.log 2 (X b)
  have hp : 0 < X b := by unfold X; omega
  by_cases he : 5*G b n ≤ d
  · have hs := growth_estimate (m := G b n) hp rfl hk (by unfold d at he; omega)
    have hb' : (B b)^2 ≤ 12*X b := by
      rw [sq]
      apply (Nat.sqrt_le _).trans
      have := h.pos
      unfold X
      omega
    have hlarge := (h.oversized hc).1
    have hpos : 0 < B b := Nat.le_sqrt.mpr (by omega)
    have hh : 2^G b n * (12*K b n+31) * B b ≤ X b := by
      by_contra! hbad
      have hsq := Nat.mul_le_mul hs hb'
      nlinarith only [hsq,Nat.mul_lt_mul_of_lt_of_lt hbad hbad]
    exact (not_lt_of_ge (hh.trans hlarge)) (Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)) hpos)
  have hsq : 640000*G b n ≤ d^2 := hg.resolve_left he
  have hd' : 128000 < d := by
    by_contra! hh
    nlinarith only [hsq, Nat.mul_le_mul_left d hh,lt_of_not_ge he]
  let M := d/400+1
  have hs := growth_estimate (m := 80*M) hp (show d = Nat.log 2 (X b) by rfl)
    hk (by unfold M; omega)
  rw [show 2^(80*M) = (65536:ℕ)^(5*M) by
    rw [show 80*M = 16*(5*M) by omega,pow_mul]; rfl] at hs
  have hh := h.absolute_quadratic (le_refl 65536) (h.scale_cost hc hs)
  have hm : d < 400*M := by unfold M; omega
  nlinarith only [hsq,hh,Nat.mul_lt_mul_of_lt_of_lt hm hm]

end Cycle


theorem counts_le {b t : ℕ} (ht : b+1 ≤ t) : G b t ≤ K b t ∧ K b t ≤ t-(b+1) := by
  induction t, ht using Nat.le_induction with
  | base => simp [G,K]
  | succ t ht ih =>
    have := mono_L b ht
    have := jmono ht
    have hb : 1 ≤ B b := Nat.le_sqrt.mpr (by omega)
    unfold K G at *
    rw [L,J]
    split_ifs <;> omega

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem scale_general {j W : ℕ} (hc : cost b n ≤ (12*j+31)*B b)
    (hs : 12*(W*(12*j+31))^2 ≤ X b) : W * cost b n ≤ X b := by
  have hb : 10 ≤ X b := by have := h.pos; unfold X; omega
  apply (Nat.mul_le_mul_left W hc).trans
  rw [← mul_assoc]
  have hsq : B b ^ 2 ≤ 12 * X b :=
    by rw [sq]; exact (Nat.sqrt_le _).trans (by omega)
  have hh := Nat.mul_le_mul hs hsq
  by_contra! hbad
  nlinarith only [hh, Nat.mul_lt_mul_of_lt_of_lt hbad hbad]

theorem log_bound {j : ℕ} (hgj : G b n ≤ j) (hc : cost b n ≤ (12*j+31)*B b) :
    Nat.log 2 (X b) < 324*j.sqrt+336 := by
  let s := j.sqrt
  have h1 : X b < 12*(2^(160*(s+1))*(12*j+31))^2 := by
    by_contra! hh
    rw [show 2^(160*(s+1)) = (65536:ℕ)^(5*(2*(s+1))) by
      rw [show 160*(s+1) = 16*(5*(2*(s+1))) by omega,pow_mul]; rfl] at hh
    have hh' := h.absolute_quadratic (le_refl 65536) (h.scale_general hc hh)
    have hs : j < (s+1)*(s+1) := Nat.lt_succ_sqrt j
    nlinarith only [hh',hs,hgj]
  have h2 : 12*j+31 ≤ 2^(2*s+6) := by
    have hs : j < (s+1)*(s+1) := Nat.lt_succ_sqrt j
    have hu := Nat.mul_le_mul (Nat.lt_two_pow_self (n := s)) (Nat.lt_two_pow_self (n := s))
    rw [pow_add, two_mul, pow_add]
    nlinarith only [hs,hu,Nat.one_le_pow s 2 (by decide),Nat.zero_le j]
  have h3 : X b < 2^(324*s+336) := by
    apply h1.trans_le
    calc
      _ ≤ 2^4*(2^(160*(s+1))*2^(2*s+6))^2 := Nat.mul_le_mul (by decide)
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h2) 2)
      _ = _ := by rw [← pow_add,← pow_mul,← pow_add]; congr 1; omega
  by_contra! hbad
  exact not_le_of_gt h3 (Nat.pow_le_of_le_log (show X b ≠ 0 by unfold X; omega) hbad)


theorem unconditional_spacing :
    Nat.log 2 (X b) < 324*(n-(b+1)).sqrt + 336 := by
  obtain ⟨hg,hk⟩ := counts_le h.lt
  apply h.log_bound (hg.trans hk)
  have hB : 1 ≤ B b := Nat.le_sqrt.mpr (by omega)
  unfold cost
  nlinarith only [hB,Nat.mul_le_mul_right (B b) hk,
    Nat.mul_le_mul_left (n-(b+1)) hB]

theorem exceptional_spacing (hc : ¬ (X n).Prime) :
    Nat.log 2 (X b) < 324*(K b n).sqrt+336 :=
  h.log_bound (counts_le h.lt).1 (h.cost_bound hc)

end Cycle

#print axioms ZeroSpacing.Cycle.unconditional_spacing
#print axioms ZeroSpacing.Cycle.exceptional_spacing
