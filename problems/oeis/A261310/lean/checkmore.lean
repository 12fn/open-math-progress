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

theorem anchored {i w M : ℕ} (lo : b < i) (iw : i < w) (hi : w ≤ n)
    (hm : X i ≤ g i * M) :
    H w ≤ H i + g i + 11 * (w-i) * (M+1)^(J w - J (i+1)) := by
  have hii := iw.trans_le hi
  have hp := h.pos_g lo hii
  induction w, iw using Nat.le_induction with
  | base =>
    rw [(h.hstep lo hii).1, Nat.sub_self, pow_zero, mul_one]
    omega
  | succ w iw ih =>
    specialize ih (by omega)
    have hs := (h.hstep (lo.trans iw) hi).1
    have hJ := jmono (show i+1 ≤ w from iw)
    have hsep := h.separation lo iw hi
    have hD : g w ≤ M * (H w - (H i + g i)) := by
      apply Nat.le_of_mul_le_mul_left _ hp
      rw [← Nat.mul_assoc]
      exact hsep.trans (Nat.mul_le_mul_right _ hm)
    have one : 1 ≤ (M+1)^(J w - J (i+1)) := Nat.one_le_pow _ _ (by omega)
    rw [J, show w+1-i = w-i+1 by omega]
    split
    · rw [show J w + 1 - J (i+1) = (J w - J (i+1)) + 1 by omega, pow_succ]
      have hh : H w - (H i + g i) ≤ 11 * (w-i) * (M+1)^(J w - J (i+1)) := by omega
      have hgm := hD.trans (Nat.mul_le_mul_left M hh)
      rw [hs]
      nlinarith only [ih, hgm, one, Nat.zero_le (M * (M+1)^(J w - J (i+1)))]
    · rw [Nat.add_zero (J w), hs]
      rw [Nat.mul_add 11, Nat.add_mul, Nat.mul_one]
      omega

theorem first_large {u w A : ℕ} (lo : b < u) (uw : u ≤ w) (hi : w ≤ n)
    (hu : A * H u ≤ 3 * X b) (hw : 16 * X b ≤ A * H w)
    (ht : 11 * (n-(b+1)) * A ≤ X b) :
    ∃ i, u ≤ i ∧ i < w ∧ A * H i ≤ 5 * X b ∧ X b ≤ (K b n + 1)*A*g i := by
  let k := K b n + 1
  have hkp : 0 < k := by unfold k; omega
  have hP : 0 < X b := by unfold X; omega
  by_contra! hsmall
  have hbound (t : ℕ) (hut : u ≤ t) (htw : t ≤ w) :
      k*A*H t ≤ k*A*(H u + 11*(t-u)) + (J t - J u)*X b ∧ A*H t ≤ 5*X b := by
    induction t, hut using Nat.le_induction with
    | base => simp; omega
    | succ t hut ih =>
      obtain ⟨ih₁, ih₂⟩ := ih (by omega)
      have he := (h.hstep (lo.trans_le hut) (htw.trans hi)).1
      have hj := jmono hut
      have hg : k*A*g t < X b := hsmall t hut htw ih₂
      have hb : k*A*H (t+1) ≤ k*A*(H u + 11*(t+1-u)) + (J (t+1)-J u)*X b := by
        rw [he, show t+1-u = t-u+1 by omega, J]
        split
        · rw [show J t + 1 - J u = J t - J u + 1 by omega]
          nlinarith only [ih₁, hg, Nat.zero_le (k*A)]
        · rename_i hg1
          rw [Nat.add_zero (J t)]
          nlinarith only [ih₁, Nat.mul_le_mul_left (k*A) (le_of_not_gt hg1)]
      refine ⟨hb, Nat.le_of_mul_le_mul_left ?_ hkp⟩
      have htime := (Nat.mul_le_mul_right A (Nat.mul_le_mul_left 11
        (show t+1-u ≤ n-(b+1) by omega))).trans ht
      have hcount : J (t+1) - J u ≤ k := by
        have := jmono (htw.trans hi)
        have := jmono (show b+1 ≤ u from lo)
        unfold k K
        omega
      nlinarith only [hb, Nat.mul_le_mul_left k hu, Nat.mul_le_mul_left k htime,
        Nat.mul_le_mul_right (X b) hcount]
  have := (hbound w uw le_rfl).2
  omega

theorem scale {u w A d : ℕ} (lo : b < u) (uw : u ≤ w) (hi : w ≤ n)
    (hu : A * H u ≤ 3 * X b) (hw : 16 * X b ≤ A * H w)
    (ht : 11 * (n-(b+1)) * A * (12 * (K b n + 1) * A + 1)^d ≤ X b) :
    d + 1 ≤ J w - J u := by
  let M := 12 * (K b n + 1) * A
  have hpow : 1 ≤ (M+1)^d := Nat.one_le_pow _ _ (by omega)
  have htime : 11 * (n-(b+1)) * A ≤ X b :=
    (Nat.le_mul_of_pos_right _ hpow).trans ht
  obtain ⟨i, hui, hiw, hsmall, hlarge⟩ := h.first_large lo uw hi hu hw htime
  have hbi := lo.trans_le hui
  have hin := hiw.trans_le hi
  have hm : X i ≤ g i * M := by
    have := (h.size hbi hin.le).2
    unfold M
    nlinarith only [this, hlarge]
  have hanc := h.anchored hbi hiw hi hm
  by_contra! hbad
  have hd : J w - J (i+1) ≤ d := by have := jmono (show u ≤ i+1 by omega); omega
  have hupper : 11*(w-i)*A*(M+1)^(J w - J (i+1)) ≤ X b := by
    apply le_trans _ ht
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
      (Nat.pow_le_pow_right (by omega) hd)
  have hg := (h.hstep hbi hin).2
  have hP : 0 < X b := by unfold X; omega
  nlinarith only [Nat.mul_le_mul_left A hanc, Nat.mul_le_mul_left A hg, hsmall, hw, hupper, hP]

theorem crossings {A w : ℕ} (hlo : b < w) (hhi : w ≤ n)
    (hw : X b ≤ A * H w) (ha : 10*A ≤ X b) :
    ∃ u, b < u ∧ u ≤ w ∧ X b ≤ A * H u ∧ A * H u ≤ 3 * X b := by
  have he : ∃ u, b < u ∧ X b ≤ A * H u := ⟨w, hlo, hw⟩
  let u := Nat.find he
  obtain ⟨hbu, hlow⟩ := Nat.find_spec he
  have huw : u ≤ w := Nat.find_min' he ⟨hlo, hw⟩
  refine ⟨u, hbu, huw, hlow, ?_⟩
  by_cases h0 : u = b+1
  · have hH : H u = 10 := by
      rw [h0, H, reset h.pos h.start]
      unfold X
      omega
    rw [hH, Nat.mul_comm]
    omega
  have hup : A * H (u-1) < X b := by
    by_contra! hbad
    have hh : u ≤ u-1 := Nat.find_min' he ⟨by omega, hbad⟩
    omega
  have hstep' : H u ≤ 2 * H (u-1) + 10 := by
    have := h.hstep (i := u-1) (by omega) (by omega)
    rw [show u-1+1=u by omega] at this
    omega
  nlinarith only [Nat.mul_le_mul_left A hstep', hup, ha]

theorem many_jumps (m : ℕ) (d : ℕ → ℕ)
    (hs : ∀ j < m, 11 * (n-(b+1)) * 16^(j+1) *
      (12 * (K b n + 1) * 16^(j+1) + 1)^(d j) ≤ X b) :
    ∑ j ∈ Finset.range m, (d j + 1) ≤ K b n := by
  have ht : 1 ≤ n-(b+1) := by
    have hbn := h.lt
    have hne : n ≠ b+1 := by
      intro he
      have h1 := h.stop
      rw [he, reset h.pos h.start] at h1
      unfold X at h1
      omega
    omega
  suffices ∃ w, b < w ∧ w ≤ n ∧ X b ≤ 16^m * H w ∧
      ∑ j ∈ Finset.range m, (d j + 1) ≤ J n - J w by
    obtain ⟨w, hbw, _, _, hw⟩ := this
    have := jmono (show b+1 ≤ w from hbw)
    unfold K
    omega
  induction m with
  | zero =>
    refine ⟨n, h.lt, le_rfl, ?_, by simp⟩
    rw [pow_zero, one_mul, H, h.stop, Nat.sub_zero]
    have := h.lt
    unfold X
    omega
  | succ m ih =>
    obtain ⟨w, hw, hwn, hwH, hwJ⟩ := ih (fun j hj => hs j (by omega))
    have htime := hs m (by omega)
    have ha : 10 * 16^(m+1) ≤ X b := by
      apply le_trans _ htime
      exact le_trans (Nat.mul_le_mul_right _ (by omega))
        (Nat.le_mul_of_pos_right _ (by positivity))
    have hhi : 16 * X b ≤ 16^(m+1) * H w := by
      rw [pow_succ, mul_comm (16^m), mul_assoc]
      exact Nat.mul_le_mul_left _ hwH
    obtain ⟨u, hu, huw, h1, h2⟩ := h.crossings hw hwn (by omega) ha
    have hJ := h.scale hu huw hwn h2 hhi htime
    refine ⟨u, hu, huw.trans hwn, h1, ?_⟩
    rw [Finset.sum_range_succ]
    have := jmono hwn
    omega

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

theorem composite_needs_jumps (hcomp : ¬ (X n).Prime)
    (m : ℕ) (d : ℕ → ℕ)
    (hs : ∀ j < m, 11 * ((K b n+1) * (11 * X b + 10).sqrt) * 16^(j+1) *
      (12 * (K b n + 1) * 16^(j+1) + 1)^(d j) ≤ X b) :
    ∑ j ∈ Finset.range m, (d j + 1) ≤ K b n := by
  apply h.many_jumps m d
  intro j hj
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (h.time_bound hcomp)))) (hs j hj)

end Cycle

def B (b : ℕ) := (11*X b+10).sqrt

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem previous {t : ℕ} (ht : b+1 ≤ t) (hi : t ≤ n) :
    ∃ u, b+1 ≤ u ∧ u ≤ t ∧ J u = J t ∧ H t = H u + 11*(t-u) ∧
      (u = b+1 ∨ ∃ i, b < i ∧ 1 < g i ∧ u = i+1) ∧
      ∀ q, 1 < q → q ∣ C t → t-u + a t % q < q := by
  induction t, ht using Nat.le_induction with
  | base =>
    refine ⟨b+1, le_rfl, le_rfl, rfl, by simp, .inl rfl, ?_⟩
    intro q hq _
    simpa using Nat.mod_lt (a (b+1)) (show 0 < q by omega)
  | succ t ht ih =>
    by_cases hg : 1 < g t
    · refine ⟨t+1, by omega, le_rfl, rfl, by simp, .inr ⟨t, ht, hg, rfl⟩, ?_⟩
      intro q hq _
      simpa using Nat.mod_lt (a (t+1)) (show 0 < q by omega)
    obtain ⟨u, hlo, hut, hj, he, hcase, hq⟩ := ih (by omega)
    have h1 : g t = 1 := by have := h.pos_g ht hi; omega
    have hs := h.advance ht hi
    have hv := (h.hstep ht hi).1
    refine ⟨u, hlo, by omega, by rw [J, if_neg hg, Nat.add_zero, hj], by clear hcase; omega, hcase, ?_⟩
    clear hcase
    intro q hgt hd
    have eq : C (t+1) = C t := by unfold C X; omega
    rw [eq] at hd
    have hnd : ¬ q ∣ a t := by
      intro hqv
      have hX := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hqv 10)).mpr hd
      have hh : q ∣ g t := Nat.dvd_gcd hqv hX
      rw [h1] at hh
      have := Nat.eq_one_of_dvd_one hh
      omega
    rw [h1] at hs
    have hmod := dec_mod (u := a (t+1)) hgt (hs.symm ▸ hnd)
    rw [hs] at hmod
    specialize hq q hgt hd
    omega

theorem before {t : ℕ} (ht : b+1 ≤ t) (hi : t ≤ n) (hc : ¬ (C t).Prime) :
    (K b t = 0 ∧ H t ≤ 10 + 11*B b) ∨
    ∃ i, b < i ∧ i < t ∧ 1 < g i ∧ K b t = K b i+1 ∧
      H t ≤ H i + g i + 11*B b := by
  obtain ⟨u, hlo, hut, hj, he, hcase, hq⟩ := h.previous ht hi
  have hc1 : 1 < C t := by unfold C X; omega
  have hmin := (Nat.minFac_prime hc1.ne').one_lt
  have hsq : (C t).minFac ≤ B b :=
    (Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hc)).trans
      (Nat.sqrt_le_sqrt (h.candidate_cap ht hi))
  specialize hq _ hmin (Nat.minFac_dvd _)
  rcases hcase with rfl | ⟨i, hbi, hg, rfl⟩
  · have hs : H (b+1) = 10 := by rw [H, reset h.pos h.start]; unfold X; omega
    left
    unfold K
    omega
  · have hi' := (h.hstep hbi (hut.trans hi)).1
    rw [J, if_pos hg] at hj
    have := jmono (show b+1 ≤ i from hbi)
    right
    refine ⟨i, hbi, hut, hg, ?_, by omega⟩
    unfold K
    omega

theorem jump_comp {i : ℕ} (lo : b < i) (hi : i < n) (hg : 1 < g i) :
    ¬ (C i).Prime := by
  have hs := h.advance lo hi
  apply Nat.not_prime_of_dvd_of_lt (show g i ∣ C i from
    dvd_add (Nat.gcd_dvd_right _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 10)) hg
  unfold C X
  omega

theorem exp_bound {W t k : ℕ} (hb : W * B b ≤ X b)
    (ht : b+1 ≤ t) (hi : t ≤ n) (hc : ¬ (C t).Prime) (hk : K b t ≤ k) :
    W * H t + 11*X b ≤ 32 * 2^k * X b := by
  have hb1 : 1 ≤ B b := Nat.le_sqrt.mpr (by omega)
  have hw := (Nat.le_mul_of_pos_right W hb1).trans hb
  induction k generalizing t with
  | zero =>
    rcases h.before ht hi hc with ⟨_, he⟩ | ⟨i, _, _, _, he, _⟩
    · rw [pow_zero]
      nlinarith only [hw, hb, Nat.mul_le_mul_left W he]
    · omega
  | succ k ih =>
    rcases h.before ht hi hc with ⟨_, he⟩ | ⟨i, hbi, hit, hg, hk', he⟩
    · have hp : 1 ≤ 2^(k+1) := Nat.one_le_pow _ _ (by decide)
      nlinarith only [hw, hb, Nat.mul_le_mul_left W he, Nat.mul_le_mul_right (X b) hp]
    · specialize ih hbi (hit.trans_le hi).le (h.jump_comp hbi (hit.trans_le hi) hg) (by omega)
      have hgi := (h.hstep hbi (hit.trans_le hi)).2
      rw [pow_succ]
      nlinarith only [ih, Nat.mul_le_mul_left W he, Nat.mul_le_mul_left W hgi, hb]

theorem one_small {W S i j : ℕ} (hb : W * B b ≤ X b) (hs : 132 * W ≤ S*S)
    (hbi : b < i) (hij : i < j) (hjn : j < n)
    (hH : H j ≤ H i + g i + 11*B b) :
    W * g i ≤ S * X b ∨ W * g j ≤ S * X b := by
  have hg : g i * g j ≤ 12 * X b * (11 * B b) := by
    apply (h.separation hbi hij hjn).trans
    exact Nat.mul_le_mul (h.size hbi (hij.trans hjn).le).2 (by omega)
  by_contra! hlarge
  have hlt := Nat.mul_lt_mul_of_lt_of_lt hlarge.1 hlarge.2
  apply (not_le_of_gt hlt)
  calc
    W * g i * (W * g j) = W * W * (g i * g j) := by ring
    _ ≤ W * W * (12 * X b * (11 * B b)) := Nat.mul_le_mul_left _ hg
    _ = (132 * W) * (W * B b) * X b := by ring
    _ ≤ (S*S) * X b * X b := Nat.mul_le_mul_right _ (Nat.mul_le_mul hs hb)
    _ = S * X b * (S * X b) := by ring

theorem pair_step {W S t : ℕ} (hb : W * B b ≤ X b) (hs : 132 * W ≤ S*S)
    (ht : b+1 ≤ t) (hi : t ≤ n) (hc : ¬ (C t).Prime) (hk : 2 ≤ K b t) :
    ∃ i, b < i ∧ i < t ∧ ¬ (C i).Prime ∧ K b t = K b i + 2 ∧
      W*H t ≤ 2*(W*H i) + (2*S+33)*X b := by
  rcases h.before ht hi hc with ⟨he, _⟩ | ⟨j, hbj, hjt, hgj, hkt, he⟩
  · omega
  have hjn := hjt.trans_le hi
  rcases h.before hbj hjn.le (h.jump_comp hbj hjn hgj) with
    ⟨he', _⟩ | ⟨i, hbi, hij, hgi, hkj, he'⟩
  · omega
  have hin := hij.trans hjn
  refine ⟨i, hbi, hij.trans hjt, h.jump_comp hbi hin hgi, by omega, ?_⟩
  have hi' := Nat.mul_le_mul_left W (h.hstep hbi hin).2
  have hj' := Nat.mul_le_mul_left W (h.hstep hbj hjn).2
  have h₁ := Nat.mul_le_mul_left W he
  have h₂ := Nat.mul_le_mul_left W he'
  rcases h.one_small hb hs hbi hij hjn he' with hsi | hsj
  · nlinarith only [hb, hj', h₁, h₂, hsi]
  · nlinarith only [hb, hi', h₁, h₂, hsj, Nat.zero_le (S * X b), Nat.zero_le (X b)]

theorem pair_bound {W S t r m : ℕ} (hb : W * B b ≤ X b) (hs : 132 * W ≤ S*S)
    (ht : b+1 ≤ t) (hi : t ≤ n) (hc : ¬ (C t).Prime)
    (hr : 1 ≤ r) (hk : K b t ≤ r+2*m) :
    W*H t + (2*S+33)*X b ≤ (32*2^r + (2*S+33))*2^m*X b := by
  induction m generalizing t with
  | zero =>
    have he := h.exp_bound hb ht hi hc (show K b t ≤ r by omega)
    rw [pow_zero]
    nlinarith only [he, Nat.zero_le (X b)]
  | succ m ih =>
    by_cases h2 : 2 ≤ K b t
    · obtain ⟨i, hbi, hit, hci, he, he'⟩ := h.pair_step hb hs ht hi hc h2
      specialize ih hbi (hit.le.trans hi) hci (by omega)
      rw [pow_succ]
      nlinarith only [ih, he']
    · specialize ih ht hi hc (by omega)
      exact ih.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ m))))

theorem at_least_81 (hbig : 68514318644421639919854954486730290349 ≤ X b)
    (hcomp : ¬ (X n).Prime) : 81 ≤ K b n := by
  let W : ℕ := 2400000000000000000
  let S : ℕ := 18000000000
  have hw : W * B b ≤ X b := by
    have hs : B b * B b ≤ 11 * X b + 10 := Nat.sqrt_le _
    have ht : W * W * (11 * X b + 10) ≤ X b * X b := by
      unfold W
      nlinarith only [hbig, Nat.mul_le_mul_right (X b) hbig]
    have hu := (Nat.mul_le_mul_left (W*W) hs).trans ht
    nlinarith only [hu]
  have hs : 132 * W ≤ S*S := by decide +kernel
  have hc : ¬ (C n).Prime := by simpa [C, h.stop] using hcomp
  by_contra! hsmall
  have h1 := h.pair_bound hw hs h.lt le_rfl hc (r := 30) (m := 25) (by decide) (by omega)
  have h2 : (32*2^30 + (2*S+33))*2^25 < W := by decide +kernel
  have h3 : X b ≤ H n := by
    have := h.lt
    rw [H, h.stop]
    unfold X
    omega
  have h4 := Nat.mul_lt_mul_of_pos_right h2 (show 0 < X b by omega)
  have h5 := Nat.mul_le_mul_left W h3
  omega

end Cycle

def Covered (b n W k z : ℕ) : Prop :=
  10 * W ≤ z * X b ∧
    ∀ i, b < i → i < n → 1 < g i → K b i < k → W * (H i + g i) ≤ z * X b

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem cut {t q : ℕ} (ht : b < t) (hi : t ≤ n) (hq : 1 < q) (hd : q ∣ C t) :
    (K b t = 0 ∧ H t ≤ 10 + 11*q) ∨
    ∃ i, b < i ∧ i < t ∧ 1 < g i ∧ K b t = K b i + 1 ∧
      H t ≤ H i + g i + 11*q := by
  obtain ⟨u, hlo, hut, hj, he, hcase, hr⟩ := h.previous ht hi
  specialize hr q hq hd
  rcases hcase with rfl | ⟨i, hbi, hg, rfl⟩
  · have hs : H (b+1) = 10 := by rw [H, reset h.pos h.start]; unfold X; omega
    left
    unfold K
    omega
  · have hi' := (h.hstep hbi (hut.trans hi)).1
    rw [J, if_pos hg] at hj
    have := jmono (show b+1 ≤ i from hbi)
    right
    refine ⟨i, hbi, hut, hg, ?_, by omega⟩
    unfold K
    omega

theorem reverse_step {W k z j L : ℕ} (hc : Covered b n W k z)
    (hj : j < n) (hl : X b ≤ g j * L)
    {t q r E : ℕ} (ht : b < t) (htj : t ≤ j)
    (hq : 1 < q) (hd : q ∣ C t) (hr : K b t ≤ k+r)
    (he : H j + 11*q ≤ H t + E) :
    W * H j ≤ z * X b + W * (E * (1+144*L)^r) := by
  suffices ∀ s : ℕ, s ≤ r → ∀ u q' F, b < u → u ≤ j → 1 < q' → q' ∣ C u →
      K b u ≤ k+s → H j + 11*q' ≤ H u + F →
      W*H j ≤ z*X b + W*(F*(1+144*L)^s) by
    exact this r le_rfl t q E ht htj hq hd hr he
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro _ u q' F hbu huj hq' hd' hr' he'
    have hpow : W*F ≤ W*(F*(1+144*L)^s) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity))
    rcases h.cut hbu (huj.trans hj.le) hq' hd' with ⟨_, h0⟩ | ⟨i, hbi, hiu, hgi, hki, hH⟩
    · have hF : H j ≤ 10 + F := by omega
      nlinarith only [hc.1, Nat.mul_le_mul_left W hF, hpow]
    have hij := hiu.trans_le huj
    have hF : H j ≤ H i + g i + F := by omega
    by_cases hk : K b i < k
    · have hh := hc.2 i hbi (hij.trans hj) hgi hk
      nlinarith only [hh, Nat.mul_le_mul_left W hF, hpow]
    have hgiF : g i ≤ 12*L*F := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < X b by unfold X; omega)
      calc
        X b * g i ≤ g j * L * g i := Nat.mul_le_mul_right _ hl
        _ = L * (g i * g j) := by ring
        _ ≤ L * (12*X b * F) := Nat.mul_le_mul_left _ ((h.separation hbi hij hj).trans
          (Nat.mul_le_mul (h.size hbi (hij.trans hj).le).2 (by omega)))
        _ = X b * (12*L*F) := by ring
    have hdi : g i ∣ C i := dvd_add (Nat.gcd_dvd_right _ _)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 10)
    have hF' : H j + 11*g i ≤ H i + F*(1+144*L) := by nlinarith only [hF, hgiF]
    have hh := ih (s-1) (by omega) (by omega) i (g i) _ hbi hij.le hgi hdi (by omega) hF'
    rw [mul_assoc F, ← pow_succ', show s-1+1=s by omega] at hh
    exact hh

theorem large_jump {W k z j L m : ℕ} (hc : Covered b n W k z)
    (hbj : b < j) (hj : j < n) (hgj : 1 < g j)
    (hl : X b ≤ g j * L) (hr : K b j < k+m) :
    W*(H j + g j) ≤ 2*z*X b + W*(264*L*(1+144*L)^(m-1)) := by
  have hdiv : g j ∣ C j := dvd_add (Nat.gcd_dvd_right _ _)
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 10)
  obtain ⟨q, hq⟩ := hdiv
  have hlg : g j < C j := by
    have := h.advance hbj hj
    unfold C X
    omega
  have hq1 : 1 < q := by
    by_contra! hn
    have := Nat.mul_le_mul_left (g j) hn
    rw [mul_one] at this
    omega
  have hq2 : q ≤ 12*L := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < g j)
    rw [← hq]
    have := h.candidate_cap hbj hj.le
    have := h.pos
    have hP : 10 ≤ X b := by unfold X; omega
    nlinarith only [h.candidate_cap hbj hj.le, hl, hP]
  have hh := h.reverse_step hc hj hl hbj le_rfl hq1
    (show q ∣ C j by rw [hq]; exact dvd_mul_left _ _) (r := m-1) (by omega)
    (E := 132*L) (by omega)
  have hg := (h.hstep hbj hj).2
  nlinarith only [hh, Nat.mul_le_mul_left W hg]

theorem pre_bound {W k z t : ℕ} (hc : Covered b n W k z)
    (hw : W * B b ≤ X b) (ht : b < t) (hi : t ≤ n)
    (hcomp : ¬ (C t).Prime) (hk : K b t ≤ k) : W*H t ≤ (z+11)*X b := by
  rcases h.before ht hi hcomp with ⟨_, hh⟩ | ⟨i, hbi, hit, hg, he, hh⟩
  · nlinarith only [hc.1, hw, Nat.mul_le_mul_left W hh]
  · have hp := hc.2 i hbi (hit.trans_le hi) hg (by omega)
    nlinarith only [hp, hw, Nat.mul_le_mul_left W hh]

theorem group {W k z m : ℕ} (hc : Covered b n W k z) (hw : W * B b ≤ X b)
    (L S E : ℕ) (hL : 0 < L) (hS : W ≤ L*S)
    (hE : W*(264*L*(1+144*L)^(m-1)) ≤ E*X b) :
    Covered b n W (k+m) (2*z+E+m*(11+S)) := by
  induction m with
  | zero =>
    refine ⟨hc.1.trans (Nat.mul_le_mul_right _ (by omega)), ?_⟩
    intro i hbi hi hgi hki
    exact (hc.2 i hbi hi hgi hki).trans (Nat.mul_le_mul_right _ (by omega))
  | succ m ih =>
    have hpow := Nat.pow_le_pow_right (show 0 < 1+144*L by omega) (show m-1 ≤ m+1-1 by omega)
    specialize ih ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)).trans hE)
    refine ⟨hc.1.trans (Nat.mul_le_mul_right _ (by omega)), ?_⟩
    intro j hbj hj hgj hkj
    by_cases hl : X b ≤ g j * L
    · have hh := h.large_jump hc hbj hj hgj hl hkj
      nlinarith only [hh, hE, Nat.zero_le ((m+1)*(11+S)*X b)]
    · have hs : W * g j ≤ S * X b := by
        calc
          _ ≤ L*S*g j := Nat.mul_le_mul_right _ hS
          _ = S*(g j*L) := by ring
          _ ≤ S*X b := Nat.mul_le_mul_left _ (le_of_not_ge hl)
      have hh := h.pre_bound ih hw hbj hj.le (h.jump_comp hbj hj hgj) (by omega)
      nlinarith only [hs, hh]

theorem single {W k z : ℕ} (hc : Covered b n W k z) (hw : W * B b ≤ X b) :
    Covered b n W (k+1) (2*z+22) := by
  refine ⟨hc.1.trans (Nat.mul_le_mul_right _ (by omega)), ?_⟩
  intro i hbi hi hgi hki
  have hh := h.pre_bound hc hw hbi hi.le (h.jump_comp hbi hi hgi) (by omega)
  have hg := (h.hstep hbi hi).2
  nlinarith only [hh, Nat.mul_le_mul_left W hg]

set_option maxHeartbeats 50000 in
theorem block2 {k z : ℕ} (hbig : 68514318644421639919854954486730290349 ≤ X b) (hw : 2400000000000000000 * B b ≤ X b) (c : Covered b n 2400000000000000000 k z) :
      Covered b n 2400000000000000000 (k+2) (2*z+19719526+2*(11+19722464)) :=
    h.group (m := 2) c hw 121688649046 19722464 19719526 (by decide +kernel) (by decide +kernel)
      (le_trans (by decide +kernel) (Nat.mul_le_mul_left 19719526 hbig))

set_option maxHeartbeats 50000 in
theorem block3 {k z : ℕ} (hbig : 68514318644421639919854954486730290349 ≤ X b) (hw : 2400000000000000000 * B b ≤ X b) (c : Covered b n 2400000000000000000 k z) :
      Covered b n 2400000000000000000 (k+3) (2*z+40350248530+3*(11+40350486342)) :=
    h.group (m := 3) c hw 59478837 40350486342 40350248530 (by decide +kernel) (by decide +kernel)
      (le_trans (by decide +kernel) (Nat.mul_le_mul_left 40350248530 hbig))

set_option maxHeartbeats 50000 in
theorem block4 {k z : ℕ} (hbig : 68514318644421639919854954486730290349 ≤ X b) (hw : 2400000000000000000 * B b ≤ X b) (c : Covered b n 2400000000000000000 k z) :
      Covered b n 2400000000000000000 (k+4) (2*z+3911954029182+4*(11+3911948557877)) :=
    h.group (m := 4) c hw 613505 3911948557877 3911954029182 (by decide +kernel) (by decide +kernel)
      (le_trans (by decide +kernel) (Nat.mul_le_mul_left 3911954029182 hbig))

set_option maxHeartbeats 50000 in
theorem block5 {k z : ℕ} (hbig : 68514318644421639919854954486730290349 ≤ X b) (hw : 2400000000000000000 * B b ≤ X b) (c : Covered b n 2400000000000000000 k z) :
      Covered b n 2400000000000000000 (k+5) (2*z+82562733727830+5*(11+82556499604417)) :=
    h.group (m := 5) c hw 29071 82556499604417 82562733727830 (by decide +kernel) (by decide +kernel)
      (le_trans (by decide +kernel) (Nat.mul_le_mul_left 82562733727830 hbig))

set_option maxHeartbeats 50000 in
theorem block6 {k z : ℕ} (hbig : 68514318644421639919854954486730290349 ≤ X b) (hw : 2400000000000000000 * B b ≤ X b) (c : Covered b n 2400000000000000000 k z) :
      Covered b n 2400000000000000000 (k+6) (2*z+728802453224545+6*(11+729040097205347)) :=
    h.group (m := 6) c hw 3292 729040097205347 728802453224545 (by decide +kernel) (by decide +kernel)
      (le_trans (by decide +kernel) (Nat.mul_le_mul_left 728802453224545 hbig))

set_option maxHeartbeats 50000 in
theorem block7 {k z : ℕ} (hbig : 68514318644421639919854954486730290349 ≤ X b) (hw : 2400000000000000000 * B b ≤ X b) (c : Covered b n 2400000000000000000 k z) :
      Covered b n 2400000000000000000 (k+7) (2*z+3747259167743308+7*(11+3732503888024884)) :=
    h.group (m := 7) c hw 643 3732503888024884 3747259167743308 (by decide +kernel) (by decide +kernel)
      (le_trans (by decide +kernel) (Nat.mul_le_mul_left 3747259167743308 hbig))

set_option maxHeartbeats 50000 in
theorem block8 {k z : ℕ} (hbig : 68514318644421639919854954486730290349 ≤ X b) (hw : 2400000000000000000 * B b ≤ X b) (c : Covered b n 2400000000000000000 k z) :
      Covered b n 2400000000000000000 (k+8) (2*z+13087858621300442+8*(11+13333333333333334)) :=
    h.group (m := 8) c hw 180 13333333333333334 13087858621300442 (by decide +kernel) (by decide +kernel)
      (le_trans (by decide +kernel) (Nat.mul_le_mul_left 13087858621300442 hbig))

theorem at_least_142 (hbig : 68514318644421639919854954486730290349 ≤ X b)
    (hcomp : ¬ (X n).Prime) : 142 ≤ K b n := by
  let W : ℕ := 2400000000000000000
  have hw : W * B b ≤ X b := by
    have hs : B b * B b ≤ 11 * X b + 10 := Nat.sqrt_le _
    have ht : W * W * (11 * X b + 10) ≤ X b * X b := by
      unfold W
      nlinarith only [hbig, Nat.mul_le_mul_right (X b) hbig]
    have hu := (Nat.mul_le_mul_left (W*W) hs).trans ht
    nlinarith only [hu]
  have h0 : Covered b n W 0 10 := by
    refine ⟨?_, fun _ _ _ _ hk => by omega⟩
    unfold W
    omega
  have h1 : Covered b n W 1 42 := h.single (k := 0) (z := 10) h0 hw
  have h2 : Covered b n W 2 106 := h.single (k := 1) (z := 42) h1 hw
  have h3 : Covered b n W 3 234 := h.single (k := 2) (z := 106) h2 hw
  have h4 : Covered b n W 4 490 := h.single (k := 3) (z := 234) h3 hw
  have h5 : Covered b n W 5 1002 := h.single (k := 4) (z := 490) h4 hw
  have h6 : Covered b n W 6 2026 := h.single (k := 5) (z := 1002) h5 hw
  have h7 : Covered b n W 7 4074 := h.single (k := 6) (z := 2026) h6 hw
  have h8 : Covered b n W 8 8170 := h.single (k := 7) (z := 4074) h7 hw
  have h9 : Covered b n W 9 16362 := h.single (k := 8) (z := 8170) h8 hw
  have h10 : Covered b n W 10 32746 := h.single (k := 9) (z := 16362) h9 hw
  have h11 : Covered b n W 11 65514 := h.single (k := 10) (z := 32746) h10 hw
  have h12 : Covered b n W 12 131050 := h.single (k := 11) (z := 65514) h11 hw
  have h13 : Covered b n W 13 262122 := h.single (k := 12) (z := 131050) h12 hw
  have h14 : Covered b n W 14 524266 := h.single (k := 13) (z := 262122) h13 hw
  have h15 : Covered b n W 15 1048554 := h.single (k := 14) (z := 524266) h14 hw
  have h16 : Covered b n W 16 2097130 := h.single (k := 15) (z := 1048554) h15 hw
  have h17 : Covered b n W 17 4194282 := h.single (k := 16) (z := 2097130) h16 hw
  have h18 : Covered b n W 18 8388586 := h.single (k := 17) (z := 4194282) h17 hw
  have h19 : Covered b n W 19 16777194 := h.single (k := 18) (z := 8388586) h18 hw
  have h20 : Covered b n W 20 33554410 := h.single (k := 19) (z := 16777194) h19 hw
  have h21 : Covered b n W 21 67108842 := h.single (k := 20) (z := 33554410) h20 hw
  have h23 : Covered b n W 23 193382160 := h.block2 (k := 21) (z := 67108842) hbig hw h21
  have h25 : Covered b n W 25 445928796 := h.block2 (k := 23) (z := 193382160) hbig hw h23
  have h27 : Covered b n W 27 951022068 := h.block2 (k := 25) (z := 445928796) hbig hw h25
  have h29 : Covered b n W 29 1961208612 := h.block2 (k := 27) (z := 951022068) hbig hw h27
  have h31 : Covered b n W 31 3981581700 := h.block2 (k := 29) (z := 1961208612) hbig hw h29
  have h33 : Covered b n W 33 8022327876 := h.block2 (k := 31) (z := 3981581700) hbig hw h31
  have h35 : Covered b n W 35 16103820228 := h.block2 (k := 33) (z := 8022327876) hbig hw h33
  have h37 : Covered b n W 37 32266804932 := h.block2 (k := 35) (z := 16103820228) hbig hw h35
  have h39 : Covered b n W 39 64592774340 := h.block2 (k := 37) (z := 32266804932) hbig hw h37
  have h41 : Covered b n W 41 129244713156 := h.block2 (k := 39) (z := 64592774340) hbig hw h39
  have h43 : Covered b n W 43 258548590788 := h.block2 (k := 41) (z := 129244713156) hbig hw h41
  have h46 : Covered b n W 46 678498889165 := h.block3 (k := 43) (z := 258548590788) hbig hw h43
  have h49 : Covered b n W 49 1518399485919 := h.block3 (k := 46) (z := 678498889165) hbig hw h46
  have h52 : Covered b n W 52 3198200679427 := h.block3 (k := 49) (z := 1518399485919) hbig hw h49
  have h55 : Covered b n W 55 6557803066443 := h.block3 (k := 52) (z := 3198200679427) hbig hw h52
  have h58 : Covered b n W 58 13277007840475 := h.block3 (k := 55) (z := 6557803066443) hbig hw h55
  have h61 : Covered b n W 61 26715417388539 := h.block3 (k := 58) (z := 13277007840475) hbig hw h58
  have h64 : Covered b n W 64 53592236484667 := h.block3 (k := 61) (z := 26715417388539) hbig hw h61
  have h68 : Covered b n W 68 126744221230068 := h.block4 (k := 64) (z := 53592236484667) hbig hw h64
  have h72 : Covered b n W 72 273048190720870 := h.block4 (k := 68) (z := 126744221230068) hbig hw h68
  have h76 : Covered b n W 76 565656129702474 := h.block4 (k := 72) (z := 273048190720870) hbig hw h72
  have h80 : Covered b n W 80 1150872007665682 := h.block4 (k := 76) (z := 565656129702474) hbig hw h76
  have h84 : Covered b n W 84 2321303763592098 := h.block4 (k := 80) (z := 1150872007665682) hbig hw h80
  have h89 : Covered b n W 89 5137952758934166 := h.block5 (k := 84) (z := 2321303763592098) hbig hw h84
  have h94 : Covered b n W 94 10771250749618302 := h.block5 (k := 89) (z := 5137952758934166) hbig hw h89
  have h99 : Covered b n W 99 22037846730986574 := h.block5 (k := 94) (z := 10771250749618302) hbig hw h94
  have h105 : Covered b n W 105 49178736498429841 := h.block6 (k := 99) (z := 22037846730986574) hbig hw h99
  have h111 : Covered b n W 111 103460516033316375 := h.block6 (k := 105) (z := 49178736498429841) hbig hw h105
  have h118 : Covered b n W 118 236795818450550323 := h.block7 (k := 111) (z := 103460516033316375) hbig hw h111
  have h125 : Covered b n W 125 503466423285018219 := h.block7 (k := 118) (z := 236795818450550323) hbig hw h118
  have h133 : Covered b n W 133 1126687371858003640 := h.block8 (k := 125) (z := 503466423285018219) hbig hw h125
  have h141 : Covered b n W 141 2373129269003974482 := h.block8 (k := 133) (z := 1126687371858003640) hbig hw h133
  clear * - h hbig hw hcomp h141 W
  have hc : ¬ (C n).Prime := by simpa [C, h.stop] using hcomp
  by_contra! hs
  have he := h.pre_bound h141 hw h.lt le_rfl hc (by omega)
  have hl : X b ≤ H n := by
    have := h.lt
    rw [H, h.stop]
    unfold X
    omega
  have hup := Nat.mul_le_mul_left W hl
  have hlt := Nat.mul_lt_mul_of_pos_right (show 2373129269003974482+11 < W by decide +kernel)
    (show 0 < X b by omega)
  omega

end Cycle

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h
namespace Tail
theorem block2 {k z : ℕ} (hbig : 161553179448052255861425205089644942486682767329 ≤ X b) (hw : 116029155620492018881411 * B b ≤ X b)
    (c : Covered b n 116029155620492018881411 k z) :
    Covered b n 116029155620492018881411 (k+2) (2*z+716320020+2*(11+716345617)) :=
  h.group (m := 2) c hw 161973707756339 716345617 716320020 (by decide +kernel) (by decide +kernel)
    (le_trans (by decide +kernel) (Nat.mul_le_mul_left 716320020 hbig))
theorem block3 {k z : ℕ} (hbig : 161553179448052255861425205089644942486682767329 ≤ X b) (hw : 116029155620492018881411 * B b ≤ X b)
    (c : Covered b n 116029155620492018881411 k z) :
    Covered b n 116029155620492018881411 (k+3) (2*z+8852590509439+3*(11+8852593401979)) :=
  h.group (m := 3) c hw 13106798240 8852593401979 8852590509439 (by decide +kernel) (by decide +kernel)
    (le_trans (by decide +kernel) (Nat.mul_le_mul_left 8852590509439 hbig))
theorem block4 {k z : ℕ} (hbig : 161553179448052255861425205089644942486682767329 ≤ X b) (hw : 116029155620492018881411 * B b ≤ X b)
    (c : Covered b n 116029155620492018881411 k z) :
    Covered b n 116029155620492018881411 (k+4) (2*z+2524889148185175+4*(11+2524889110047516)) :=
  h.group (m := 4) c hw 45954159 2524889110047516 2524889148185175 (by decide +kernel) (by decide +kernel)
    (le_trans (by decide +kernel) (Nat.mul_le_mul_left 2524889148185175 hbig))
theorem block5 {k z : ℕ} (hbig : 161553179448052255861425205089644942486682767329 ≤ X b) (hw : 116029155620492018881411 * B b ≤ X b)
    (c : Covered b n 116029155620492018881411 k z) :
    Covered b n 116029155620492018881411 (k+5) (2*z+109401353317259266+5*(11+109401606310218955)) :=
  h.group (m := 5) c hw 1060580 109401606310218955 109401353317259266 (by decide +kernel) (by decide +kernel)
    (le_trans (by decide +kernel) (Nat.mul_le_mul_left 109401353317259266 hbig))
theorem block6 {k z : ℕ} (hbig : 161553179448052255861425205089644942486682767329 ≤ X b) (hw : 116029155620492018881411 * B b ≤ X b)
    (c : Covered b n 116029155620492018881411 k z) :
    Covered b n 116029155620492018881411 (k+6) (2*z+1614939732704088854+6*(11+1614925337107393649)) :=
  h.group (m := 6) c hw 71848 1614925337107393649 1614939732704088854 (by decide +kernel) (by decide +kernel)
    (le_trans (by decide +kernel) (Nat.mul_le_mul_left 1614939732704088854 hbig))
theorem block7 {k z : ℕ} (hbig : 161553179448052255861425205089644942486682767329 ≤ X b) (hw : 116029155620492018881411 * B b ≤ X b)
    (c : Covered b n 116029155620492018881411 k z) :
    Covered b n 116029155620492018881411 (k+7) (2*z+12158248661709978723+7*(11+12162385285166878290)) :=
  h.group (m := 7) c hw 9540 12162385285166878290 12158248661709978723 (by decide +kernel) (by decide +kernel)
    (le_trans (by decide +kernel) (Nat.mul_le_mul_left 12158248661709978723 hbig))
theorem block8 {k z : ℕ} (hbig : 161553179448052255861425205089644942486682767329 ≤ X b) (hw : 116029155620492018881411 * B b ≤ X b)
    (c : Covered b n 116029155620492018881411 k z) :
    Covered b n 116029155620492018881411 (k+8) (2*z+58443602349261194147+8*(11+58482437308715735324)) :=
  h.group (m := 8) c hw 1984 58482437308715735324 58443602349261194147 (by decide +kernel) (by decide +kernel)
    (le_trans (by decide +kernel) (Nat.mul_le_mul_left 58443602349261194147 hbig))
theorem block9 {k z : ℕ} (hbig : 161553179448052255861425205089644942486682767329 ≤ X b) (hw : 116029155620492018881411 * B b ≤ X b)
    (c : Covered b n 116029155620492018881411 k z) :
    Covered b n 116029155620492018881411 (k+9) (2*z+205699965769239712589+9*(11+205361337381401803330)) :=
  h.group (m := 9) c hw 565 205361337381401803330 205699965769239712589 (by decide +kernel) (by decide +kernel)
    (le_trans (by decide +kernel) (Nat.mul_le_mul_left 205699965769239712589 hbig))
theorem block10 {k z : ℕ} (hbig : 161553179448052255861425205089644942486682767329 ≤ X b) (hw : 116029155620492018881411 * B b ≤ X b)
    (c : Covered b n 116029155620492018881411 k z) :
    Covered b n 116029155620492018881411 (k+10) (2*z+571170861147848784329+10*(11+574401760497485241988)) :=
  h.group (m := 10) c hw 202 574401760497485241988 571170861147848784329 (by decide +kernel) (by decide +kernel)
    (le_trans (by decide +kernel) (Nat.mul_le_mul_left 571170861147848784329 hbig))
end Tail
theorem scale_tail (hbig : 161553179448052255861425205089644942486682767329 ≤ X b) :
    116029155620492018881411 * B b ≤ X b := by
  have hs : B b * B b ≤ 11 * X b + 10 := Nat.sqrt_le _
  have ht : 116029155620492018881411 * 116029155620492018881411 * (11 * X b + 10) ≤ X b * X b := by
    nlinarith only [hbig, Nat.mul_le_mul_right (X b) hbig]
  have hu := (Nat.mul_le_mul_left (116029155620492018881411*116029155620492018881411) hs).trans ht
  nlinarith only [hu]

set_option maxHeartbeats 600000 in
theorem tail_count (hbig : 161553179448052255861425205089644942486682767329 ≤ X b)
    (hcomp : ¬ (X n).Prime) : 200 ≤ K b n := by
  let W : ℕ := 116029155620492018881411
  have hw := h.scale_tail hbig
  have h0 : Covered b n W 0 10 := by
    refine ⟨?_, fun _ _ _ _ hk => by omega⟩
    unfold W
    omega
  have h1 : Covered b n W 1 42 := h.single (k := 0) (z := 10) h0 hw
  have h2 : Covered b n W 2 106 := h.single (k := 1) (z := 42) h1 hw
  have h3 : Covered b n W 3 234 := h.single (k := 2) (z := 106) h2 hw
  have h4 : Covered b n W 4 490 := h.single (k := 3) (z := 234) h3 hw
  have h5 : Covered b n W 5 1002 := h.single (k := 4) (z := 490) h4 hw
  have h6 : Covered b n W 6 2026 := h.single (k := 5) (z := 1002) h5 hw
  have h7 : Covered b n W 7 4074 := h.single (k := 6) (z := 2026) h6 hw
  have h8 : Covered b n W 8 8170 := h.single (k := 7) (z := 4074) h7 hw
  have h9 : Covered b n W 9 16362 := h.single (k := 8) (z := 8170) h8 hw
  have h10 : Covered b n W 10 32746 := h.single (k := 9) (z := 16362) h9 hw
  have h11 : Covered b n W 11 65514 := h.single (k := 10) (z := 32746) h10 hw
  have h12 : Covered b n W 12 131050 := h.single (k := 11) (z := 65514) h11 hw
  have h13 : Covered b n W 13 262122 := h.single (k := 12) (z := 131050) h12 hw
  have h14 : Covered b n W 14 524266 := h.single (k := 13) (z := 262122) h13 hw
  have h15 : Covered b n W 15 1048554 := h.single (k := 14) (z := 524266) h14 hw
  have h16 : Covered b n W 16 2097130 := h.single (k := 15) (z := 1048554) h15 hw
  have h17 : Covered b n W 17 4194282 := h.single (k := 16) (z := 2097130) h16 hw
  have h18 : Covered b n W 18 8388586 := h.single (k := 17) (z := 4194282) h17 hw
  have h19 : Covered b n W 19 16777194 := h.single (k := 18) (z := 8388586) h18 hw
  have h20 : Covered b n W 20 33554410 := h.single (k := 19) (z := 16777194) h19 hw
  have h21 : Covered b n W 21 67108842 := h.single (k := 20) (z := 33554410) h20 hw
  have h22 : Covered b n W 22 134217706 := h.single (k := 21) (z := 67108842) h21 hw
  have h23 : Covered b n W 23 268435434 := h.single (k := 22) (z := 134217706) h22 hw
  have h24 : Covered b n W 24 536870890 := h.single (k := 23) (z := 268435434) h23 hw
  have h25 : Covered b n W 25 1073741802 := h.single (k := 24) (z := 536870890) h24 hw
  have h26 : Covered b n W 26 2147483626 := h.single (k := 25) (z := 1073741802) h25 hw
  have h28 : Covered b n W 28 6443978528 := Tail.block2 h (k := 26) (z := 2147483626) hbig hw h26
  have h30 : Covered b n W 30 15036968332 := Tail.block2 h (k := 28) (z := 6443978528) hbig hw h28
  have h32 : Covered b n W 32 32222947940 := Tail.block2 h (k := 30) (z := 15036968332) hbig hw h30
  have h34 : Covered b n W 34 66594907156 := Tail.block2 h (k := 32) (z := 32222947940) hbig hw h32
  have h36 : Covered b n W 36 135338825588 := Tail.block2 h (k := 34) (z := 66594907156) hbig hw h34
  have h38 : Covered b n W 38 272826662452 := Tail.block2 h (k := 36) (z := 135338825588) hbig hw h36
  have h40 : Covered b n W 40 547802336180 := Tail.block2 h (k := 38) (z := 272826662452) hbig hw h38
  have h42 : Covered b n W 42 1097753683636 := Tail.block2 h (k := 40) (z := 547802336180) hbig hw h40
  have h44 : Covered b n W 44 2197656378548 := Tail.block2 h (k := 42) (z := 1097753683636) hbig hw h42
  have h46 : Covered b n W 46 4397461768372 := Tail.block2 h (k := 44) (z := 2197656378548) hbig hw h44
  have h48 : Covered b n W 48 8797072548020 := Tail.block2 h (k := 46) (z := 4397461768372) hbig hw h46
  have h50 : Covered b n W 50 17596294107316 := Tail.block2 h (k := 48) (z := 8797072548020) hbig hw h48
  have h52 : Covered b n W 52 35194737225908 := Tail.block2 h (k := 50) (z := 17596294107316) hbig hw h50
  have h54 : Covered b n W 54 70391623463092 := Tail.block2 h (k := 52) (z := 35194737225908) hbig hw h52
  have h57 : Covered b n W 57 176193617641593 := Tail.block3 h (k := 54) (z := 70391623463092) hbig hw h54
  have h60 : Covered b n W 60 387797605998595 := Tail.block3 h (k := 57) (z := 176193617641593) hbig hw h57
  have h63 : Covered b n W 63 811005582712599 := Tail.block3 h (k := 60) (z := 387797605998595) hbig hw h60
  have h66 : Covered b n W 66 1657421536140607 := Tail.block3 h (k := 63) (z := 811005582712599) hbig hw h63
  have h69 : Covered b n W 69 3350253442996623 := Tail.block3 h (k := 66) (z := 1657421536140607) hbig hw h66
  have h72 : Covered b n W 72 6735917256708655 := Tail.block3 h (k := 69) (z := 3350253442996623) hbig hw h69
  have h75 : Covered b n W 75 13507244884132719 := Tail.block3 h (k := 72) (z := 6735917256708655) hbig hw h72
  have h78 : Covered b n W 78 27049900138980847 := Tail.block3 h (k := 75) (z := 13507244884132719) hbig hw h75
  have h82 : Covered b n W 82 66724245866336977 := Tail.block4 h (k := 78) (z := 27049900138980847) hbig hw h78
  have h86 : Covered b n W 86 146072937321049237 := Tail.block4 h (k := 82) (z := 66724245866336977) hbig hw h82
  have h90 : Covered b n W 90 304770320230473757 := Tail.block4 h (k := 86) (z := 146072937321049237) hbig hw h86
  have h94 : Covered b n W 94 622165086049322797 := Tail.block4 h (k := 90) (z := 304770320230473757) hbig hw h90
  have h98 : Covered b n W 98 1256954617687020877 := Tail.block4 h (k := 94) (z := 622165086049322797) hbig hw h94
  have h102 : Covered b n W 102 2526533680962417037 := Tail.block4 h (k := 98) (z := 1256954617687020877) hbig hw h98
  have h107 : Covered b n W 107 5709476746793188170 := Tail.block5 h (k := 102) (z := 2526533680962417037) hbig hw h102
  have h112 : Covered b n W 112 12075362878454730436 := Tail.block5 h (k := 107) (z := 5709476746793188170) hbig hw h107
  have h117 : Covered b n W 117 24807135141777814968 := Tail.block5 h (k := 112) (z := 12075362878454730436) hbig hw h112
  have h122 : Covered b n W 122 50270679668423984032 := Tail.block5 h (k := 117) (z := 24807135141777814968) hbig hw h117
  have h128 : Covered b n W 128 111845851092196418878 := Tail.block6 h (k := 122) (z := 50270679668423984032) hbig hw h122
  have h134 : Covered b n W 134 234996193939741288570 := Tail.block6 h (k := 128) (z := 111845851092196418878) hbig hw h128
  have h140 : Covered b n W 140 481296879634831027954 := Tail.block6 h (k := 134) (z := 234996193939741288570) hbig hw h134
  have h147 : Covered b n W 147 1059888704927540182738 := Tail.block7 h (k := 140) (z := 481296879634831027954) hbig hw h140
  have h154 : Covered b n W 154 2217072355512958492306 := Tail.block7 h (k := 147) (z := 1059888704927540182738) hbig hw h147
  have h162 : Covered b n W 162 4960447811844904061439 := Tail.block8 h (k := 154) (z := 2217072355512958492306) hbig hw h154
  have h170 : Covered b n W 170 10447198724508795199705 := Tail.block8 h (k := 162) (z := 4960447811844904061439) hbig hw h162
  have h179 : Covered b n W 179 22948349451219446342068 := Tail.block9 h (k := 170) (z := 10447198724508795199705) hbig hw h170
  have h189 : Covered b n W 189 52211887368561593888455 := Tail.block10 h (k := 179) (z := 22948349451219446342068) hbig hw h179
  have h199 : Covered b n W 199 110738963203245888981229 := Tail.block10 h (k := 189) (z := 52211887368561593888455) hbig hw h189
  clear * - h hbig hw hcomp h199 W
  have hc : ¬ (C n).Prime := by simpa [C, h.stop] using hcomp
  by_contra! hs
  have he := h.pre_bound h199 hw h.lt le_rfl hc (by omega)
  have hl : X b ≤ H n := by
    have := h.lt
    rw [H, h.stop]
    unfold X
    omega
  have hup := Nat.mul_le_mul_left W hl
  have hlt := Nat.mul_lt_mul_of_pos_right (show 110738963203245888981229+11 < W by decide +kernel)
    (show 0 < X b by omega)
  exact (not_le_of_gt hlt) (hup.trans he)
end Cycle
