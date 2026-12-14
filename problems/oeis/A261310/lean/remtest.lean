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
open Finset

open Finset
def kept (E : Finset ℕ) (b t : ℕ) :=
  ∑ i ∈ Ico (b+1) t, if 1 < g i ∧ i ∉ E then g i else 0
def ignored (E : Finset ℕ) (t : ℕ) := (E.filter (fun i => i < t)).card

theorem next_ignored (E : Finset ℕ) (t : ℕ) :
    ignored E (t+1) = ignored E t + if t ∈ E then 1 else 0 := by
  unfold ignored
  by_cases ht : t ∈ E
  · have he : E.filter (· < t+1) = insert t (E.filter (· < t)) := by
      ext i
      simp only [mem_filter,mem_insert]
      by_cases hi : i = t
      · subst i; simp [ht]
      · simp [hi, show i < t+1 ↔ i < t by omega]
    rw [he, card_insert_of_notMem (by simp), if_pos ht]
  · have he : E.filter (· < t+1) = E.filter (· < t) := by
      ext i
      by_cases hi : i = t
      · subst i; simp [ht]
      · simp only [mem_filter, show i < t+1 ↔ i < t by omega]
    rw [he, if_neg ht, Nat.add_zero]

theorem next_kept (E : Finset ℕ) {b t : ℕ} (ht : b < t) :
    kept E b (t+1) = kept E b t + if 1 < g t ∧ t ∉ E then g t else 0 := by
  unfold kept
  exact sum_Ico_succ_top ht _


namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

set_option maxHeartbeats 800000 in
theorem kept_bound (E : Finset ℕ) {t : ℕ} (ht : b+1 ≤ t) (hi : t ≤ n) :
    ∀ q, 1 < q → q ∣ C t →
      H t+22*B b+11*(a t%q+1) ≤
        2^ignored E t*(10+22*B b+12*kept E b t)+11*q := by
  induction t, ht using Nat.le_induction with
  | base =>
    intro q hq _
    have he : H (b+1) = 10 := by rw [H, reset h.pos h.start]; unfold X; omega
    have hm := Nat.mod_lt (a (b+1)) (by omega : 0 < q)
    have := Nat.le_mul_of_pos_left (10+22*B b+12*kept E b (b+1)) (Nat.two_pow_pos (ignored E (b+1)))
    omega
  | succ t ht ih =>
    specialize ih (by omega)
    have hs := h.advance ht hi
    have hh := h.hstep ht hi
    have hg := h.pos_g ht hi
    have hx : g t ∣ X t := Nat.gcd_dvd_right _ _
    have hv : g t ∣ a t := Nat.gcd_dvd_left _ _
    have hc : g t ∣ C t := dvd_add hx (dvd_mul_of_dvd_right hv 10)
    intro q hq hd
    have hrem := Nat.mod_lt (a (t+1)) (by omega : 0 < q)
    rw [next_kept E ht]
    by_cases hj : 1 < g t
    · by_cases he : t ∈ E
      · have hl : g t < C t := by unfold C X; omega
        have hn := Nat.not_prime_of_dvd_of_lt hc hj hl
        have hmin := (Nat.minFac_prime (show C t ≠ 1 by omega)).one_lt
        have hsq : (C t).minFac ≤ B b :=
          (Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hn)).trans
            (Nat.sqrt_le_sqrt (h.candidate_cap ht (by omega)))
        specialize ih _ hmin (Nat.minFac_dvd _)
        rw [next_ignored, if_pos he, if_neg (by simp [he] : ¬ (1 < g t ∧ t ∉ E)),
          Nat.add_zero (kept E b t),pow_succ', mul_assoc 2]
        omega
      · specialize ih _ hj hc
        rw [Nat.mod_eq_zero_of_dvd hv] at ih
        rw [next_ignored, if_neg he, Nat.add_zero (ignored E t), if_pos ⟨hj,he⟩]
        have := Nat.le_mul_of_pos_left (12*g t) (Nat.two_pow_pos (ignored E t))
        nlinarith only [this,ih,hrem,hh.1]
    · have hu : g t = 1 := by omega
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
      rw [if_neg (by simp [hj] : ¬ (1 < g t ∧ t ∉ E)), Nat.add_zero (kept E b t)]
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show ignored E t ≤ ignored E (t+1) by rw [next_ignored]; omega)
      have := Nat.mul_le_mul_right (10+22*B b+12*kept E b t) hpow
      omega

#print axioms ZeroSpacing.Cycle.kept_bound
