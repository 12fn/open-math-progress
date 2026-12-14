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

theorem dichotomy (hbig : 68514318644421639919854954486730290349 ≤ X b)
    (hcomp : ¬ (X n).Prime) :
    (1000000000 < K b n ∨ 28 ≤ G b n) ∧
      (G b n = 0 → 1200000000000000000 ≤ K b n) := by
  let W : ℕ := 2400000000000000000
  have hw : W * B b ≤ X b := by
    have hs : B b * B b ≤ 11 * X b + 10 := Nat.sqrt_le _
    have ht : W * W * (11 * X b + 10) ≤ X b * X b := by
      unfold W
      nlinarith only [hbig, Nat.mul_le_mul_right (X b) hbig]
    have hu := (Nat.mul_le_mul_left (W*W) hs).trans ht
    nlinarith only [hu]
  have hb : 0 < B b := Nat.le_sqrt.mpr (by omega)
  obtain ⟨h1,h2⟩ := h.oversized hcomp
  constructor
  · by_contra! hsmall
    have hu := Nat.le_of_mul_le_mul_right (hw.trans h1) hb
    have hh := Nat.mul_le_mul
      (Nat.pow_le_pow_right (show 0 < 2 by decide) (show G b n ≤ 27 by omega))
      (show 12*K b n+21 ≤ 12*1000000000+21 by omega)
    have hh' := hu.trans hh
    exact (by decide +kernel : ¬ W ≤ 2^27*(12*1000000000+21)) hh'
  · intro hg
    have := Nat.le_of_mul_le_mul_right (hw.trans (h2 hg)) hb
    unfold W at this
    omega

end Cycle
namespace Cycle

end Cycle

def T (b n : ℕ) := n - (b+1)
def Large (b Q d i : ℕ) := 1 < g i ∧ X b ≤ Q^d * g i

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem no_large {Q d u v : ℕ} (hu : b < u) (huv : u ≤ v) (hv : v ≤ n)
    (hn : ∀ i, u ≤ i → i < v → ¬ Large b Q d i) :
    Q^d * H v ≤ Q^d * (H u + 11*(v-u)) + (J v - J u)*X b := by
  induction v, huv using Nat.le_induction with
  | base => simp
  | succ v huv ih =>
    specialize ih (by omega) (fun i hi hiv => hn i hi (by omega))
    have hj := jmono huv
    rw [(h.hstep (hu.trans_le huv) hv).1, J, show v+1-u = v-u+1 by omega]
    split
    · rename_i hg
      have hh : Q^d * g v < X b := lt_of_not_ge (fun hq => hn v huv (by omega) ⟨hg,hq⟩)
      rw [show J v + 1 - J u = J v - J u + 1 by omega]
      nlinarith only [ih, hh, Nat.zero_le (Q^d)]
    · rename_i hg
      rw [Nat.add_zero (J v)]
      nlinarith only [ih, Nat.mul_le_mul_left (Q^d) (le_of_not_gt hg)]

theorem find_large {Q d N u v : ℕ} (hu : b < u) (huv : u ≤ v) (hv : v ≤ n)
    (hq : 12*(K b n+1) < Q) (hd : d ≤ N)
    (hc : Q^N * (11*T b n + 20) ≤ X b)
    (hl : (K b n+1)*X b + Q^d*H u < Q^d*(H v+10)) :
    ∃ i, u ≤ i ∧ i < v ∧ Large b Q d i := by
  by_contra! hn
  have h₁ := h.no_large hu huv hv hn
  have hk : J v - J u ≤ K b n := by
    have := jmono hv
    have := jmono (show b+1 ≤ u from hu)
    unfold K
    omega
  have ht : v-u ≤ T b n := by unfold T; omega
  have h₂ := (Nat.mul_le_mul (Nat.pow_le_pow_right (show 0 < Q by omega) hd)
    (show 11*(v-u)+10 ≤ 11*T b n+20 by omega)).trans hc
  nlinarith only [hl, h₁, h₂, Nat.mul_le_mul_right (X b) hk]

theorem inside {Q N i j x y : ℕ} (lo : b < i) (ij : i < j) (hi : j < n)
    (hq : 12*(K b n+1) < Q) (hc : Q^N * (11*T b n + 20) ≤ X b)
    (hx : Large b Q x i) (hy : Large b Q y j) (hxy : x+y+1 ≤ N) :
    ∃ t, i < t ∧ t < j ∧ Large b Q (x+y+1) t := by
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
  have hd : H j + 10 = H (i+1) + D := by
    have hz : H i + g i ≤ H j := by
      by_contra! hn
      have := h.separation lo ij hi
      rw [Nat.sub_eq_zero_of_le hn.le, Nat.mul_zero] at this
      exact (Nat.not_lt_of_ge this) (Nat.mul_pos (by have := hx.1; omega) (by have := hy.1; omega))
    have := (h.hstep lo (ij.trans hi)).1
    unfold D
    omega
  apply h.find_large (u := i+1) (v := j) (by omega) ij hi.le hq hxy hc
  rw [hd, Nat.mul_add]
  have hlt := Nat.mul_lt_mul_of_pos_right hq hp
  have hm' := Nat.mul_le_mul_left Q hm
  rw [pow_succ]
  nlinarith only [hlt, hm']

theorem first_two {Q N : ℕ} (hq : 12*(K b n+1) < Q)
    (hc : Q^N * (11*T b n + 20) ≤ X b) (hN : 2 ≤ N) :
    ∃ i j, b < i ∧ i < j ∧ j < n ∧ Large b Q 2 i ∧ Large b Q 1 j := by
  have hp : 0 < X b := by unfold X; omega
  have hs : H (b+1) = 10 := by rw [H, reset h.pos h.start]; unfold X; omega
  have he : X b ≤ H n := by
    have := h.lt
    rw [H, h.stop]
    unfold X
    omega
  have hh := Nat.mul_lt_mul_of_pos_right (show K b n+1 < Q by omega) hp
  have hj : (K b n+1)*X b + Q^1*H (b+1) < Q^1*(H n+10) := by
    rw [hs, pow_one]
    nlinarith only [hh, Nat.mul_le_mul_left Q he]
  obtain ⟨j, hbj, hjn, hgj⟩ := h.find_large (by omega) h.lt le_rfl hq (by omega) hc hj
  have hi : (K b n+1)*X b + Q^2*H (b+1) < Q^2*(H j+10) := by
    have hm := hgj.2.trans (Nat.mul_le_mul_left _ (h.hstep hbj hjn).2)
    rw [hs, pow_two]
    rw [pow_one] at hm
    nlinarith only [hh, Nat.mul_le_mul_left Q hm]
  obtain ⟨i, hbi, hij, hgi⟩ := h.find_large (by omega) hbj hjn.le hq hN hc hi
  exact ⟨i,j,hbi,hij,hjn,hgi,hgj⟩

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

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem divide {Q N : ℕ} (hq : 12*(K b n+1) < Q)
    (hc : Q^N * (11*T b n + 20) ≤ X b) (M : ℕ)
    {i j x y : ℕ} (lo : b < i) (ij : i < j) (hi : j < n)
    (hx : Large b Q x i) (hy : Large b Q y j) :
    (triangle M N x y).card + 1 + J i ≤ J j := by
  induction len : j-i using Nat.strong_induction_on generalizing i j x y with
  | h len ih =>
    by_cases hxy : x+y+1 ≤ N
    · obtain ⟨t, hit, htj, ht⟩ := h.inside lo ij hi hq hc hx hy hxy
      have hl := ih (t-i) (by omega) lo hit (htj.trans hi) hx ht rfl
      have hr := ih (j-t) (by omega) (lo.trans hit) htj hi ht hy rfl
      have := tri_size M N x y
      omega
    · rw [tri_empty (by omega : N < x+y+1), card_empty]
      have hh := jmono (show i+1 ≤ j from ij)
      rw [J, if_pos hx.1] at hh
      omega

theorem jump_tree {Q N : ℕ} (hq : 12*(K b n+1) < Q)
    (hc : Q^N * (11*T b n + 20) ≤ X b) (hN : 2 ≤ N) (M : ℕ) :
    (triangle M N 2 1).card + 2 ≤ K b n := by
  obtain ⟨i,j,hbi,hij,hjn,hx,hy⟩ := h.first_two hq hc hN
  have := h.divide hq hc M hbi hij hjn hx hy
  have hj := jmono (show j+1 ≤ n from hjn)
  rw [J, if_pos hy.1] at hj
  have := jmono (show b+1 ≤ i from hbi)
  unfold K
  omega

end Cycle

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

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem quadratic {Q M : ℕ} (hq : 12*(K b n+1) < Q) (hm : 2 ≤ M)
    (hc : Q^(5*M) * (11*T b n + 20) ≤ X b) :
    M^2 + 8 ≤ 4*K b n := by
  have := h.jump_tree hq hc (by omega) M
  have := tri_lower hm (show 5*M ≤ 5*M+1 by omega)
  omega

theorem jump_lower (hcomp : ¬ (X n).Prime) :
    X b < (12*(K b n+1)+1)^(20*((K b n).sqrt+1)+4) := by
  let k := K b n
  let Q := 12*(k+1)+1
  let M := 2*(k.sqrt+1)
  have hq : 12*(K b n+1) < Q := Nat.lt_succ_self _
  have hm : 2 ≤ M := by unfold M; omega
  have hp : 0 < X b := by unfold X; omega
  have hsq : 4*k < M^2 := by
    unfold M
    have hlt : k < (k.sqrt+1)^2 := Nat.sqrt_lt'.mp (by omega)
    nlinarith only [hlt]
  have hh : X b < Q^(5*M) * (11*T b n+20) := by
    by_contra! hn
    have := h.quadratic hq hm hn
    unfold k at hsq
    omega
  have ht : T b n ≤ (k+1)*B b := h.time_bound hcomp
  have hb1 : 1 ≤ B b := Nat.le_sqrt.mpr (by omega)
  have htt : 11*T b n + 20 ≤ 31*(k+1)*B b := by
    nlinarith only [ht, hb1, Nat.zero_le (k*B b)]
  have hbb : B b * B b ≤ 12 * X b := by
    have hs : B b * B b ≤ 11 * X b + 10 := Nat.sqrt_le _
    have := h.pos
    unfold X at *
    omega
  have hQ : 12*(31*(k+1))^2 ≤ Q^4 := by
    unfold Q
    ring_nf
    omega
  have hle := hh.trans_le (Nat.mul_le_mul_left _ htt)
  apply Nat.lt_of_mul_lt_mul_left (a := X b)
  calc
    X b * X b < (Q^(5*M)*(31*(k+1)*B b)) * (Q^(5*M)*(31*(k+1)*B b)) :=
      Nat.mul_lt_mul_of_lt_of_lt hle hle
    _ = Q^(5*M+5*M)*(31*(k+1))^2*(B b * B b) := by rw [pow_add]; ring
    _ ≤ Q^(5*M+5*M)*(31*(k+1))^2*(12*X b) := Nat.mul_le_mul_left _ hbb
    _ = X b * (Q^(5*M+5*M)*(12*(31*(k+1))^2)) := by ring
    _ ≤ X b * (Q^(5*M+5*M)*Q^4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hQ)
    _ = X b * Q^(20*(k.sqrt+1)+4) := by
      rw [← pow_add, show 5*M+5*M+4 = 20*(k.sqrt+1)+4 by unfold M; omega]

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

theorem heavy_find_large {Q d N u v : ℕ} (hu : b < u) (huv : u ≤ v) (hv : v ≤ n)
    (hq : 12*(G b n+1) < Q) (hd : d ≤ N)
    (hc : Q^N * (11*T b n + K b n * B b + 20) ≤ X b)
    (hl : (G b n+1)*X b + Q^d*H u < Q^d*(H v+10)) :
    ∃ i, u ≤ i ∧ i < v ∧ Heavy b Q d i := by
  by_contra! hn
  have h₁ := h.heavy_no_large hu huv hv hn
  have hk : L b v - L b u ≤ G b n := by
    have := mono_L b hv
    have := mono_L b (show b+1 ≤ u from hu)
    unfold G
    omega
  have ht : v-u ≤ T b n := by unfold T; omega
  have hK : J v - J u ≤ K b n := by
    have := jmono hv
    have := jmono (show b+1 ≤ u from hu)
    unfold K
    omega
  have hbound : 11*(v-u)+(J v-J u)*B b+10 ≤ 11*T b n+K b n*B b+20 := by
    have := Nat.mul_le_mul_right (B b) hK
    omega
  have h₂ := (Nat.mul_le_mul (Nat.pow_le_pow_right (show 0 < Q by omega) hd)
    hbound).trans hc
  nlinarith only [hl, h₁, h₂, Nat.mul_le_mul_right (X b) hk]

theorem heavy_inside {Q N i j x y : ℕ} (lo : b < i) (ij : i < j) (hi : j < n)
    (hq : 12*(G b n+1) < Q) (hc : Q^N * (11*T b n + K b n * B b + 20) ≤ X b)
    (hx : Heavy b Q x i) (hy : Heavy b Q y j) (hxy : x+y+1 ≤ N) :
    ∃ t, i < t ∧ t < j ∧ Heavy b Q (x+y+1) t := by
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
  have hd : H j + 10 = H (i+1) + D := by
    have hz : H i + g i ≤ H j := by
      by_contra! hn
      have := h.separation lo ij hi
      rw [Nat.sub_eq_zero_of_le hn.le, Nat.mul_zero] at this
      exact (Nat.not_lt_of_ge this) (Nat.mul_pos (by have := hx.1; omega) (by have := hy.1; omega))
    have := (h.hstep lo (ij.trans hi)).1
    unfold D
    omega
  apply h.heavy_find_large (u := i+1) (v := j) (by omega) ij hi.le hq hxy hc
  rw [hd, Nat.mul_add]
  have hlt := Nat.mul_lt_mul_of_pos_right hq hp
  have hm' := Nat.mul_le_mul_left Q hm
  rw [pow_succ]
  nlinarith only [hlt, hm']

theorem heavy_first_two {Q N : ℕ} (hq : 12*(G b n+1) < Q)
    (hc : Q^N * (11*T b n + K b n * B b + 20) ≤ X b) (hN : 2 ≤ N) :
    ∃ i j, b < i ∧ i < j ∧ j < n ∧ Heavy b Q 2 i ∧ Heavy b Q 1 j := by
  have hp : 0 < X b := by unfold X; omega
  have hs : H (b+1) = 10 := by rw [H, reset h.pos h.start]; unfold X; omega
  have he : X b ≤ H n := by
    have := h.lt
    rw [H, h.stop]
    unfold X
    omega
  have hh := Nat.mul_lt_mul_of_pos_right (show G b n+1 < Q by omega) hp
  have hj : (G b n+1)*X b + Q^1*H (b+1) < Q^1*(H n+10) := by
    rw [hs, pow_one]
    nlinarith only [hh, Nat.mul_le_mul_left Q he]
  obtain ⟨j, hbj, hjn, hgj⟩ := h.heavy_find_large (by omega) h.lt le_rfl hq (by omega) hc hj
  have hi : (G b n+1)*X b + Q^2*H (b+1) < Q^2*(H j+10) := by
    have hm := hgj.2.trans (Nat.mul_le_mul_left _ (h.hstep hbj hjn).2)
    rw [hs, pow_two]
    rw [pow_one] at hm
    nlinarith only [hh, Nat.mul_le_mul_left Q hm]
  obtain ⟨i, hbi, hij, hgi⟩ := h.heavy_find_large (by omega) hbj hjn.le hq hN hc hi
  exact ⟨i,j,hbi,hij,hjn,hgi,hgj⟩

end Cycle

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem heavy_divide {Q N : ℕ} (hq : 12*(G b n+1) < Q)
    (hc : Q^N * (11*T b n + K b n * B b + 20) ≤ X b) (M : ℕ)
    {i j x y : ℕ} (lo : b < i) (ij : i < j) (hi : j < n)
    (hx : Heavy b Q x i) (hy : Heavy b Q y j) :
    (triangle M N x y).card + 1 + L b i ≤ L b j := by
  induction len : j-i using Nat.strong_induction_on generalizing i j x y with
  | h len ih =>
    by_cases hxy : x+y+1 ≤ N
    · obtain ⟨t, hit, htj, ht⟩ := h.heavy_inside lo ij hi hq hc hx hy hxy
      have hl := ih (t-i) (by omega) lo hit (htj.trans hi) hx ht rfl
      have hr := ih (j-t) (by omega) (lo.trans hit) htj hi ht hy rfl
      have := tri_size M N x y
      omega
    · rw [tri_empty (by omega : N < x+y+1), card_empty]
      have hh := mono_L b (show i+1 ≤ j from ij)
      rw [L, if_pos hx.1] at hh
      omega

theorem heavy_jump_tree {Q N : ℕ} (hq : 12*(G b n+1) < Q)
    (hc : Q^N * (11*T b n + K b n * B b + 20) ≤ X b) (hN : 2 ≤ N) (M : ℕ) :
    (triangle M N 2 1).card + 2 ≤ G b n := by
  obtain ⟨i,j,hbi,hij,hjn,hx,hy⟩ := h.heavy_first_two hq hc hN
  have := h.heavy_divide hq hc M hbi hij hjn hx hy
  have hj := mono_L b (show j+1 ≤ n from hjn)
  rw [L, if_pos hy.1] at hj
  have := mono_L b (show b+1 ≤ i from hbi)
  unfold G
  omega

end Cycle

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem heavy_quadratic {Q M : ℕ} (hq : 12*(G b n+1) < Q) (hm : 2 ≤ M)
    (hc : Q^(5*M) * (11*T b n + K b n * B b + 20) ≤ X b) :
    M^2 + 8 ≤ 4*G b n := by
  have := h.heavy_jump_tree hq hc (by omega) M
  have := tri_lower hm (show 5*M ≤ 5*M+1 by omega)
  omega

theorem combined_bound (hcomp : ¬ (X n).Prime) :
    X b < 11532 * (K b n + 1)^2 *
      (12*(G b n+1)+1)^(20*((G b n).sqrt+1)) := by
  let k := G b n
  let Q := 12*(k+1)+1
  let M := 2*(k.sqrt+1)
  have hq : 12*(G b n+1) < Q := Nat.lt_succ_self _
  have hm : 2 ≤ M := by unfold M; omega
  have hsq : 4*k < M^2 := by
    unfold M
    have hlt : k < (k.sqrt+1)^2 := Nat.sqrt_lt'.mp (by omega)
    nlinarith only [hlt]
  have hh : X b < Q^(5*M) * (11*T b n + K b n * B b + 20) := by
    by_contra! hn
    have := h.heavy_quadratic hq hm hn
    unfold k at hsq
    omega
  have ht : T b n ≤ (K b n+1)*B b := h.time_bound hcomp
  have hb1 : 1 ≤ B b := Nat.le_sqrt.mpr (by omega)
  have htt : 11*T b n + K b n * B b + 20 ≤ 31*(K b n+1)*B b := by
    nlinarith only [ht, hb1, Nat.zero_le (K b n*B b)]
  have hbb : B b * B b ≤ 12 * X b := by
    have hs : B b * B b ≤ 11 * X b + 10 := Nat.sqrt_le _
    have := h.pos
    unfold X at *
    omega
  have hle := hh.trans_le (Nat.mul_le_mul_left _ htt)
  apply Nat.lt_of_mul_lt_mul_left (a := X b)
  calc
    X b * X b < (Q^(5*M)*(31*(K b n+1)*B b)) * (Q^(5*M)*(31*(K b n+1)*B b)) :=
      Nat.mul_lt_mul_of_lt_of_lt hle hle
    _ = Q^(5*M+5*M)*(31*(K b n+1))^2*(B b * B b) := by rw [pow_add]; ring
    _ ≤ Q^(5*M+5*M)*(31*(K b n+1))^2*(12*X b) := Nat.mul_le_mul_left _ hbb
    _ = X b * (11532 * (K b n+1)^2 * Q^(20*(k.sqrt+1))) := by
      rw [show 5*M+5*M = 20*(k.sqrt+1) by unfold M; omega]
      ring

end Cycle
