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



namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

set_option maxHeartbeats 2500000 in
theorem many_oversize (hc : ¬ (X n).Prime)
    (hs : 12*(56811772350014229950*(12*K b n+31))^2 ≤ X b) :
    136 ≤ G b n := by
  let W : ℕ := 56811772350014229950
  have hw : W * cost b n ≤ X b := h.scale_cost hc hs
  have hh0 : Bounded b n W 0 1 := h.start_group hw
  have inc1 {r y : ℕ} (c : Bounded b n W r y) :
      Bounded b n W (r+1) (2*y+5) := h.heavy_group c hw 1 28405886175007114975 2 5
        (by decide +kernel) (by unfold W; decide +kernel) (by unfold W; decide +kernel) (by decide +kernel)
  have inc2 {r y : ℕ} (c : Bounded b n W r y) :
      Bounded b n W (r+2) (2*y+30149433791) := h.heavy_group c hw 2 7537326656 7537390237 30149433791
        (by decide +kernel) (by unfold W; decide +kernel) (by unfold W; decide +kernel) (by decide +kernel)
  have inc3 {r y : ℕ} (c : Bounded b n W r y) :
      Bounded b n W (r+3) (2*y+73195517198010) := h.heavy_group c hw 3 3492741 16265669956637 73195517198010
        (by decide +kernel) (by unfold W; decide +kernel) (by unfold W; decide +kernel) (by decide +kernel)
  have inc4 {r y : ℕ} (c : Bounded b n W r y) :
      Bounded b n W (r+4) (2*y+3862412023411241) := h.heavy_group c hw 4 78448 724196567790310 3862412023411241
        (by decide +kernel) (by unfold W; decide +kernel) (by unfold W; decide +kernel) (by decide +kernel)
  have inc5 {r y : ℕ} (c : Bounded b n W r y) :
      Bounded b n W (r+5) (2*y+43685787110281906) := h.heavy_group c hw 5 8128 6989637346212381 43685787110281906
        (by decide +kernel) (by unfold W; decide +kernel) (by unfold W; decide +kernel) (by decide +kernel)
  have inc6 {r y : ℕ} (c : Bounded b n W r y) :
      Bounded b n W (r+6) (2*y+227374292671513605) := h.heavy_group c hw 6 1799 31579639994449267 227374292671513605
        (by decide +kernel) (by unfold W; decide +kernel) (by unfold W; decide +kernel) (by decide +kernel)
  have inc7 {r y : ℕ} (c : Bounded b n W r y) :
      Bounded b n W (r+7) (2*y+756961120478616672) := h.heavy_group c hw 7 613 92678258319762203 756961120478616672
        (by decide +kernel) (by unfold W; decide +kernel) (by unfold W; decide +kernel) (by decide +kernel)
  have inc9 {r y : ℕ} (c : Bounded b n W r y) :
      Bounded b n W (r+9) (2*y+3962330453900704807) := h.heavy_group c hw 9 145 391805326551822276 3962330453900704807
        (by decide +kernel) (by unfold W; decide +kernel) (by unfold W; decide +kernel) (by decide +kernel)
  have inc10 {r y : ℕ} (c : Bounded b n W r y) :
      Bounded b n W (r+10) (2*y+7230724199592526141) := h.heavy_group c hw 10 88 645588322159252614 7230724199592526141
        (by decide +kernel) (by unfold W; decide +kernel) (by unfold W; decide +kernel) (by decide +kernel)
  have hh1 : Bounded b n W 1 7 := inc1 (r := 0) (y := 1) hh0
  have hh2 : Bounded b n W 2 19 := inc1 (r := 1) (y := 7) hh1
  have hh3 : Bounded b n W 3 43 := inc1 (r := 2) (y := 19) hh2
  have hh4 : Bounded b n W 4 91 := inc1 (r := 3) (y := 43) hh3
  have hh5 : Bounded b n W 5 187 := inc1 (r := 4) (y := 91) hh4
  have hh6 : Bounded b n W 6 379 := inc1 (r := 5) (y := 187) hh5
  have hh7 : Bounded b n W 7 763 := inc1 (r := 6) (y := 379) hh6
  have hh8 : Bounded b n W 8 1531 := inc1 (r := 7) (y := 763) hh7
  have hh9 : Bounded b n W 9 3067 := inc1 (r := 8) (y := 1531) hh8
  have hh10 : Bounded b n W 10 6139 := inc1 (r := 9) (y := 3067) hh9
  have hh11 : Bounded b n W 11 12283 := inc1 (r := 10) (y := 6139) hh10
  have hh12 : Bounded b n W 12 24571 := inc1 (r := 11) (y := 12283) hh11
  have hh13 : Bounded b n W 13 49147 := inc1 (r := 12) (y := 24571) hh12
  have hh14 : Bounded b n W 14 98299 := inc1 (r := 13) (y := 49147) hh13
  have hh15 : Bounded b n W 15 196603 := inc1 (r := 14) (y := 98299) hh14
  have hh16 : Bounded b n W 16 393211 := inc1 (r := 15) (y := 196603) hh15
  have hh17 : Bounded b n W 17 786427 := inc1 (r := 16) (y := 393211) hh16
  have hh18 : Bounded b n W 18 1572859 := inc1 (r := 17) (y := 786427) hh17
  have hh19 : Bounded b n W 19 3145723 := inc1 (r := 18) (y := 1572859) hh18
  have hh20 : Bounded b n W 20 6291451 := inc1 (r := 19) (y := 3145723) hh19
  have hh21 : Bounded b n W 21 12582907 := inc1 (r := 20) (y := 6291451) hh20
  have hh22 : Bounded b n W 22 25165819 := inc1 (r := 21) (y := 12582907) hh21
  have hh23 : Bounded b n W 23 50331643 := inc1 (r := 22) (y := 25165819) hh22
  have hh24 : Bounded b n W 24 100663291 := inc1 (r := 23) (y := 50331643) hh23
  have hh25 : Bounded b n W 25 201326587 := inc1 (r := 24) (y := 100663291) hh24
  have hh26 : Bounded b n W 26 402653179 := inc1 (r := 25) (y := 201326587) hh25
  have hh27 : Bounded b n W 27 805306363 := inc1 (r := 26) (y := 402653179) hh26
  have hh28 : Bounded b n W 28 1610612731 := inc1 (r := 27) (y := 805306363) hh27
  have hh29 : Bounded b n W 29 3221225467 := inc1 (r := 28) (y := 1610612731) hh28
  have hh30 : Bounded b n W 30 6442450939 := inc1 (r := 29) (y := 3221225467) hh29
  have hh31 : Bounded b n W 31 12884901883 := inc1 (r := 30) (y := 6442450939) hh30
  have hh32 : Bounded b n W 32 25769803771 := inc1 (r := 31) (y := 12884901883) hh31
  have hh34 : Bounded b n W 34 81689041333 := inc2 (r := 32) (y := 25769803771) hh32
  have hh36 : Bounded b n W 36 193527516457 := inc2 (r := 34) (y := 81689041333) hh34
  have hh38 : Bounded b n W 38 417204466705 := inc2 (r := 36) (y := 193527516457) hh36
  have hh40 : Bounded b n W 40 864558367201 := inc2 (r := 38) (y := 417204466705) hh38
  have hh42 : Bounded b n W 42 1759266168193 := inc2 (r := 40) (y := 864558367201) hh40
  have hh44 : Bounded b n W 44 3548681770177 := inc2 (r := 42) (y := 1759266168193) hh42
  have hh46 : Bounded b n W 46 7127512974145 := inc2 (r := 44) (y := 3548681770177) hh44
  have hh48 : Bounded b n W 48 14285175382081 := inc2 (r := 46) (y := 7127512974145) hh46
  have hh50 : Bounded b n W 50 28600500197953 := inc2 (r := 48) (y := 14285175382081) hh48
  have hh52 : Bounded b n W 52 57231149829697 := inc2 (r := 50) (y := 28600500197953) hh50
  have hh54 : Bounded b n W 54 114492449093185 := inc2 (r := 52) (y := 57231149829697) hh52
  have hh56 : Bounded b n W 56 229015047620161 := inc2 (r := 54) (y := 114492449093185) hh54
  have hh59 : Bounded b n W 59 531225612438332 := inc3 (r := 56) (y := 229015047620161) hh56
  have hh62 : Bounded b n W 62 1135646742074674 := inc3 (r := 59) (y := 531225612438332) hh59
  have hh65 : Bounded b n W 65 2344489001347358 := inc3 (r := 62) (y := 1135646742074674) hh62
  have hh68 : Bounded b n W 68 4762173519892726 := inc3 (r := 65) (y := 2344489001347358) hh65
  have hh71 : Bounded b n W 71 9597542556983462 := inc3 (r := 68) (y := 4762173519892726) hh68
  have hh75 : Bounded b n W 75 23057497137378165 := inc4 (r := 71) (y := 9597542556983462) hh71
  have hh79 : Bounded b n W 79 49977406298167571 := inc4 (r := 75) (y := 23057497137378165) hh75
  have hh83 : Bounded b n W 83 103817224619746383 := inc4 (r := 79) (y := 49977406298167571) hh79
  have hh87 : Bounded b n W 87 211496861262904007 := inc4 (r := 83) (y := 103817224619746383) hh83
  have hh92 : Bounded b n W 92 466679509636089920 := inc5 (r := 87) (y := 211496861262904007) hh87
  have hh97 : Bounded b n W 97 977044806382461746 := inc5 (r := 92) (y := 466679509636089920) hh92
  have hh103 : Bounded b n W 103 2181463905436437097 := inc6 (r := 97) (y := 977044806382461746) hh97
  have hh109 : Bounded b n W 109 4590302103544387799 := inc6 (r := 103) (y := 2181463905436437097) hh103
  have hh116 : Bounded b n W 116 9937565327567392270 := inc7 (r := 109) (y := 4590302103544387799) hh109
  have hh125 : Bounded b n W 125 23837461109035489347 := inc9 (r := 116) (y := 9937565327567392270) hh116
  have hh135 : Bounded b n W 135 54905646417663504835 := inc10 (r := 125) (y := 23837461109035489347) hh125
  exact h.finish_group (k := 135) (z := 54905646417663504835) (W := W) hh135 (by unfold W; decide +kernel)

theorem tail_many (hc : ¬ (X n).Prime) (hp : 5577253910021937661191903471192311147301563163739504415392609 ≤ X b)
    (hk : K b n ≤ 1000000000) : 136 ≤ G b n := by
  apply h.many_oversize hc
  have h1 := Nat.mul_le_mul_left 56811772350014229950 (show 12*K b n+31 ≤ 12*1000000000+31 by omega)
  exact (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left h1 2)).trans
    ((by decide +kernel : 12*(56811772350014229950*(12*1000000000+31))^2 ≤ 5577253910021937661191903471192311147301563163739504415392609).trans hp)
end Cycle
#print axioms ZeroSpacing.Cycle.tail_many
