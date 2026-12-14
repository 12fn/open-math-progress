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

theorem new_anchor {i j Q W : ℕ}
    (hw : W*cost b n ≤ X b) (hq : Q ≤ W)
    (hi : b < i) (hij : i < j) (hj : j < n) (hgj : X b ≤ Q*g j) :
    g i ≤ (Q+1) * (H j + 10 - H (i+1)) := by
  have hs := (h.hstep hi (hij.trans hj)).1
  have he : H j + 10 - H (i+1) = H j - (H i + g i) := by omega
  have hp := h.pos_g (hi.trans hij) hj
  have hqpos : 0 < Q := by
    by_contra! hu
    rw [show Q=0 by omega, zero_mul] at hgj
    unfold X at hgj
    omega
  have hm := Nat.le_of_mul_le_mul_left
    (((Nat.mul_le_mul_right (cost b n) hq).trans hw).trans hgj) hqpos
  have hc : X i ≤ g j * (Q+1) := by
    rw [mul_add, mul_one, mul_comm (g j)]
    unfold cost X at *
    omega
  rw [he]
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [mul_comm (g j) (g i), ← mul_assoc]
  exact (h.separation hi hij hj).trans (Nat.mul_le_mul_right _ hc)


set_option maxHeartbeats 600000 in
theorem anchor_back {u j Q W : ℕ}
    (hw : W*cost b n ≤ X b) (hq : Q ≤ W)
    (hu : b < u) (huj : u ≤ j) (hj : j < n) (hgj : X b ≤ Q*g j) :
    H j + 10 - H u ≤ (Q+2)^(L b j - L b u) *
      (10+11*(j-u)+(J j-J u)*B b) := by
  induction huj using Nat.decreasingInduction with
  | self => simp
  | of_succ i hi ih =>
    specialize ih (by omega)
    have hs := (h.hstep hu (hi.trans hj)).1
    have hm := h.new_anchor hw hq hu hi hj hgj
    have hji := jmono (show i+1 ≤ j by omega)
    have hli := mono_L b (show i+1 ≤ j by omega)
    have hB : 1 ≤ B b := Nat.le_sqrt.mpr (by omega)
    have ht := Nat.one_le_pow (L b j - L b (i+1)) (Q+2) (by omega)
    by_cases hg : B b < g i
    · have hle : H j+10-H i ≤ (Q+2)*(H j+10-H (i+1))+10 := by
        rw [show Q+2 = Q+1+1 by omega, Nat.add_mul, one_mul]
        omega
      have he : L b j - L b i = L b j - L b (i+1) + 1 := by
        rw [L, if_pos hg] at hli ⊢
        omega
      rw [he, pow_succ']
      have ht' : 1 ≤ (Q+2) * (Q+2)^(L b j - L b (i+1)) := by
        exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hh := Nat.mul_le_mul_right (B b) (Nat.sub_le_sub_left (jmono (show i ≤ i+1 by omega)) (J j))
      have hd : (10+11*(j-(i+1))+(J j-J (i+1))*B b)+10 ≤ 10+11*(j-i)+(J j-J i)*B b := by omega
      apply hle.trans
      apply le_trans _ (Nat.mul_le_mul_left _ hd)
      rw [Nat.mul_add, mul_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (by omega)
    · rw [show L b j-L b i = L b j-L b (i+1) by rw [L, if_neg hg, Nat.add_zero]]
      have hd : (10+11*(j-(i+1))+(J j-J (i+1))*B b)+(g i+10) ≤
          10+11*(j-i)+(J j-J i)*B b := by
        by_cases hc : 1 < g i
        · rw [show J j-J i = J j-J (i+1)+1 by rw [J, if_pos hc] at hji ⊢; omega,
              Nat.add_mul, one_mul]
          omega
        · rw [J, if_neg hc, Nat.add_zero (J i)]; omega
      apply le_trans _ (Nat.mul_le_mul_left _ hd)
      rw [Nat.mul_add]
      have := Nat.mul_le_mul_right (g i+10) ht
      omega




omit h in
theorem cost_interval {u v : ℕ} (hu : b < u) (huv : u ≤ v) (hv : v ≤ n) :
    20+11*(v-u)+(J v-J u)*B b ≤ cost b n := by
  have hv' := jmono hv
  have hu' := jmono (show b+1 ≤ u from hu)
  have hsub : J v-J u ≤ K b n := by unfold K; omega
  have := Nat.mul_le_mul_right (B b) hsub
  unfold cost
  omega

theorem end_bound {u t Q W S m : ℕ} (hw : W*cost b n ≤ X b)
    (hp : 0 < Q) (hs : W ≤ Q*S)
    (hu : b < u) (hut : u ≤ t) (ht : t ≤ n) (hl : L b t-L b u ≤ m)
    (hn : ∀ i, u ≤ i → i < t → ¬ Heavy b Q 1 i) :
    W*(H t+20) ≤ W*H u + (1+m*S)*X b := by
  have hc := cost_interval hu hut ht
  have hd := h.heavy_no_large hu hut ht hn
  rw [pow_one] at hd
  have he : Q*(H t+20) ≤ Q*(H u + cost b n)+m*X b := by
    nlinarith only [hd, Nat.mul_le_mul_left Q hc, Nat.mul_le_mul_right (X b) hl]
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = W*(Q*(H t+20)) := by ring
    _ ≤ W*(Q*(H u + cost b n)+m*X b) := Nat.mul_le_mul_left _ he
    _ = Q*(W*H u) + Q*(W*cost b n) + W*(m*X b) := by ring
    _ ≤ Q*(W*H u) + Q*X b + Q*S*(m*X b) := Nat.add_le_add
        (Nat.add_le_add_left (Nat.mul_le_mul_left Q hw) _) (Nat.mul_le_mul_right _ hs)
    _ = _ := by ring

omit h in
theorem split_at_count {r m : ℕ} (hn : b+1 ≤ n) (hr : G b n ≤ r+m) :
    ∃ t, b+1 ≤ t ∧ t ≤ n ∧ G b t ≤ r ∧ L b n - L b t ≤ m := by
  let f := fun t => L b t ≤ L b (b+1) + r
  let t := Nat.findGreatest f n
  have hs : f (b+1) := Nat.le_add_right _ _
  have ht : b+1 ≤ t := Nat.le_findGreatest hn hs
  have htn : t ≤ n := Nat.findGreatest_le _
  have hlt : L b t ≤ L b (b+1) + r := Nat.findGreatest_spec (P := f) hn hs
  unfold G at *
  refine ⟨t, ht, htn, by omega, ?_⟩
  by_cases he : t = n
  · rw [he, Nat.sub_self]; omega
  have hx : ¬ f (t+1) := Nat.findGreatest_is_greatest (P := f) (Nat.lt_succ_self t) (by omega)
  unfold f at hx
  rw [L] at hx
  split at hx <;> omega


theorem interior_bound {u j Q W m : ℕ} (hw : W*cost b n ≤ X b) (hq : Q ≤ W)
    (hu : b < u) (huj : u ≤ j) (hj : j < n) (hl : L b j-L b u < m)
    (hg : Heavy b Q 1 j) :
    W*H (j+1) ≤ 2*(W*H u) + 2*(Q+2)^(m-1)*X b := by
  have hgj := hg.2
  rw [pow_one] at hgj
  have hh := h.anchor_back hw hq hu huj hj hgj
  have hc := cost_interval hu huj hj.le
  have h1 := hh.trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by omega : 0 < Q+2) (show L b j-L b u ≤ m-1 by omega))
    (show 10+11*(j-u)+(J j-J u)*B b ≤ cost b n by omega))
  have hs := h.hstep (hu.trans_le huj) hj
  have h2 : H (j+1) ≤ 2*H u + 2*(Q+2)^(m-1)*cost b n := by
    rw [mul_assoc 2]; omega
  refine (Nat.mul_le_mul_left W h2).trans ?_
  rw [Nat.mul_add, mul_left_comm W 2, mul_left_comm W _ (cost b n)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hw) _


theorem heavy_group {k z W : ℕ} (c : Bounded b n W k z) (hw : W*cost b n ≤ X b)
    (m Q S E : ℕ) (hp : 0 < Q) (hq : Q ≤ W) (hs : W ≤ Q*S)
    (he : 2*(Q+2)^(m-1)+1+m*S ≤ E) : Bounded b n W (k+m) (2*z+E) := by
  classical
  intro t ht htn hgt
  obtain ⟨u,hu,hut,hgu,hlu⟩ := split_at_count ht hgt
  have hzu := c u hu (hut.trans htn) hgu
  have hfin : ∃ i, u ≤ i ∧ i ≤ t ∧ W*H i ≤ 2*(W*H u)+2*(Q+2)^(m-1)*X b ∧
      ∀ j, i ≤ j → j < t → ¬ Heavy b Q 1 j := by
    by_cases hex : ∃ j, u ≤ j ∧ j < t ∧ Heavy b Q 1 j
    · obtain ⟨v,hv,hvt,hgv⟩ := hex
      let j := Nat.findGreatest (Heavy b Q 1) (t-1)
      have huv : v ≤ j := Nat.le_findGreatest (show v ≤ t-1 by omega) hgv
      have hj : j ≤ t-1 := Nat.findGreatest_le _
      have hgj : Heavy b Q 1 j := Nat.findGreatest_spec (P := Heavy b Q 1)
        (show v ≤ t-1 by omega) hgv
      have hl := mono_L b (show j+1 ≤ t by omega)
      rw [L, if_pos hgj.1] at hl
      have hlu' := mono_L b (hv.trans huv)
      refine ⟨j+1, by omega, by omega,
        h.interior_bound hw hq hu (hv.trans huv) (by omega) (by omega) hgj, ?_⟩
      exact fun i hi hit => Nat.findGreatest_is_greatest (P := Heavy b Q 1) hi (by omega)
    · exact ⟨u, le_rfl, hut, by omega, fun j hju hjt hj => hex ⟨j,hju,hjt,hj⟩⟩
  obtain ⟨i,hui,hit,hwi,hni⟩ := hfin
  have hl := mono_L b hui
  have hend := h.end_bound (m := m) hw hp hs (hu.trans hui) hit htn (by omega) hni
  have hh := Nat.mul_le_mul_right (X b) he
  rw [Nat.add_mul, Nat.add_mul, one_mul] at hh
  rw [Nat.mul_add, Nat.add_mul, one_mul] at hend
  rw [Nat.add_mul, mul_assoc]
  omega


theorem start_group {W : ℕ} (hw : W*cost b n ≤ X b) : Bounded b n W 0 1 := by
  intro t ht htn hg
  have hnone : ∀ i, b+1 ≤ i → i < t → ¬ Heavy b 1 1 i := by
    intro i hi hit he
    have := mono_L b hi
    have hl := mono_L b (show i+1 ≤ t from hit)
    rw [L, if_pos he.1] at hl
    unfold G at hg
    omega
  have hs := h.end_bound hw (by decide : 0 < 1) (Nat.le_refl W |>.trans (one_mul W).symm.le)
    (show b < b+1 by omega) ht htn hg hnone
  rw [show H (b+1) = 10 by rw [H, reset h.pos h.start]; unfold X; omega] at hs
  rw [Nat.mul_add, zero_mul, Nat.add_zero, one_mul] at hs
  rw [one_mul]
  omega

theorem finish_group {W k z : ℕ} (c : Bounded b n W k z) (hz : z < W) :
    k < G b n := by
  by_contra! hle
  have hh := c n h.lt le_rfl hle
  have hx : X b ≤ H n := by
    rw [H, h.stop]
    have := h.lt
    unfold X
    omega
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hz (show 0 < X b by unfold X; omega)))
    ((Nat.mul_le_mul_left W hx).trans hh)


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


#print axioms ZeroSpacing.Cycle.scale_cost
