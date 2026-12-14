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

theorem positive_residue {m : ℕ} (hm : 0 < m) (hc : m.Coprime 10) (c : ℕ) :
    ∃ z, 0 < z ∧ z ≤ m ∧ 10*z ≡ c [MOD m] := by
  obtain ⟨k, hkm, hk⟩ := Nat.chineseRemainder hc c 0
  have hd : 10 ∣ k := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hk)
  obtain ⟨y, rfl⟩ := hd
  have hh := ((Nat.mod_modEq y m).mul_left 10).trans hkm
  by_cases h : y % m = 0
  · refine ⟨m, hm, le_rfl, ?_⟩
    rw [h, Nat.mul_zero] at hh
    exact Nat.ModEq.trans (by simp [Nat.ModEq]) hh
  · exact ⟨y%m, Nat.pos_of_ne_zero h, (Nat.mod_lt _ hm).le, hh⟩

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem residue {m u v z : ℕ} (hc : m.Coprime 10)
    (hu : b < u) (huv : u ≤ v) (hv : v ≤ n)
    (hd : ∀ t, u ≤ t → t < v → g t ∣ m)
    (hp : 0 < z) (hr : 10*z ≡ C u [MOD m]) :
    ∃ y, 0 < y ∧ y + a u + u = z + a v + v ∧ 10*y ≡ C v [MOD m] := by
  induction v, huv using Nat.le_induction with
  | base => exact ⟨z,hp,rfl,hr⟩
  | succ t hut ih =>
    obtain ⟨y, hy, he, hey⟩ := ih (by omega) (fun i hi hit => hd i hi (by omega))
    have hgm := hd t hut (by omega)
    have hdiv : g t ∣ C t := dvd_add (Nat.gcd_dvd_right _ _)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 10)
    have hgy := (hc.of_dvd_left hgm).dvd_of_dvd_mul_left ((hey.dvd_iff hgm).mpr hdiv)
    have hle := Nat.le_of_dvd hy hgy
    have hs := h.advance (hu.trans_le hut) hv
    refine ⟨y+1-g t, by omega, by omega, ?_⟩
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (10*g t))
    rw [show 10*(y+1-g t)+10*g t = 10*y+10 by omega,
        show C (t+1)+10*g t = C t+10 by unfold C X; omega]
    exact hey.add_right _

theorem common_multiple {m u v : ℕ} (hm : 0 < m) (hc : m.Coprime 10)
    (hu : b < u) (huv : u ≤ v) (hv : v ≤ n)
    (hd : ∀ t, u ≤ t → t < v → g t ∣ m) :
    a u + u < m + a v + v := by
  obtain ⟨z, hp, hz, hr⟩ := positive_residue hm hc (C u)
  obtain ⟨y, hy, he, _⟩ := h.residue hc hu huv hv hd hp hr
  omega

theorem lost (hbig : 20000 ≤ X b) (hcomp : ¬ (X n).Prime) :
    9 * X b < 20 * (X b - (n-(b+1))) := by
  have hs := small_gap h.pos h.start h.lt h.mid h.stop hcomp
  have hc := h.candidate_cap h.lt le_rfl
  rw [C, h.stop] at hc
  have hsq : 40*(X n).sqrt ≤ X b := by
    by_contra! hn
    have hh := Nat.mul_lt_mul_of_lt_of_lt hn hn
    have hle := Nat.sqrt_le (X n)
    nlinarith only [hh, hle, hc, Nat.mul_le_mul_right (X b) hbig, hbig]
  omega

theorem large_multiple {m : ℕ} (hm : 0 < m) (hc : m.Coprime 10)
    (hd : ∀ t, b < t → t < n → g t ∣ m)
    (hbig : 20000 ≤ X b) (hcomp : ¬ (X n).Prime) :
    9*X b < 20*m := by
  have h1 := h.lost hbig hcomp
  have h2 := h.common_multiple hm hc (u := b+1) (by omega) h.lt le_rfl hd
  rw [reset h.pos h.start, h.stop] at h2
  have := h.lt
  omega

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
end ZeroSpacing
namespace Verify

def mp (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, e => a^e % p
  | k+1, e => if e = 0 then 1 % p else
    ((mp p a k (e/2))^2 * a^(e%2)) % p

theorem mp_eq (p a k e : ℕ) : mp p a k e = a^e % p := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    rw [mp]
    split
    · subst e; simp
    · rw [ih, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod,
        ← pow_mul, ← pow_add, Nat.div_add_mod' e 2]

def primeList : List ℕ → Prop
  | [] => True
  | q :: qs => q.Prime ∧ primeList qs

theorem listed {qs : List ℕ} (hp : primeList qs) {q : ℕ} (hq : q.Prime)
    (hd : q ∣ qs.prod) : q ∈ qs := by
  induction qs with
  | nil => simp at hd; exact (hq.ne_one hd).elim
  | cons a as ih =>
    rw [primeList] at hp
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq hp.1).mp h))
    · exact List.mem_cons.mpr (.inr (ih hp.2 h))

theorem luc (p a : ℕ) (qs : List ℕ) (hp : primeList qs)
    (h : qs.prod = p-1 ∧ mp p a 128 (p-1) = 1%p ∧
      (qs.all fun q => mp p a 128 ((p-1)/q) != 1%p) = true) : p.Prime := by
  apply lucas_primality p a
  · have he := h.2.1
    rw [mp_eq, ← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, Nat.cast_one] at he
    exact he
  · intro q hq hd
    rw [← h.1] at hd
    have he := List.all_eq_true.mp h.2.2 q (listed hp hq hd)
    simp only [bne_iff_ne, mp_eq, Ne, ← ZMod.natCast_eq_natCast_iff',
      Nat.cast_pow, Nat.cast_one] at he
    exact he

open OMA.S_oeis_a261310

structure Prefix (t v : ℕ) : Prop where
  pos : 1 ≤ t
  val : a t = v
  ok : ∀ i, 1 ≤ i → i < t → a i = 0 → (10*i+9).Prime

def Clear (t v d : ℕ) : Prop :=
  ∀ j, j < d → (v-j).gcd (10*(t+j)+9) = 1

theorem direct (t v d : ℕ)
    (h : ((List.range d).all fun j => (v-j).gcd (10*(t+j)+9) == 1) = true) :
    Clear t v d := fun j hj => eq_of_beq (List.all_eq_true.mp h j (List.mem_range.mpr hj))

theorem factored (t v d : ℕ) (qs : List ℕ) (hp : primeList qs)
    (h : qs.prod = 10*(t+v)+9 ∧ d ≤ v ∧ (qs.all fun q => decide (d ≤ v % q)) = true) :
    Clear t v d := by
  intro j hj
  by_contra hne
  obtain ⟨p, hprime, hd⟩ := Nat.exists_prime_and_dvd hne
  have hv := hd.trans (Nat.gcd_dvd_left _ _)
  have hx := hd.trans (Nat.gcd_dvd_right _ _)
  have hd' : p ∣ qs.prod := by
    rw [h.1, show 10*(t+v)+9 = 10*(t+j)+9 + 10*(v-j) by have := h.2.1; omega]
    exact dvd_add hx (dvd_mul_of_dvd_right hv _)
  have hmod := of_decide_eq_true (List.all_eq_true.mp h.2.2 p (listed hp hprime hd'))
  have hjp : j < p := hj.trans_le hmod |>.trans (Nat.mod_lt v hprime.pos)
  have he : v % p = j := by
    have hvj : v-j+j = v := by have := h.2.1; omega
    calc
      v % p = (v-j+j) % p := by rw [hvj]
      _ = j := by rw [← Nat.mod_add_mod, Nat.mod_eq_zero_of_dvd hv, zero_add, Nat.mod_eq_of_lt hjp]
  omega

theorem skip {t v d : ℕ} (h : Prefix t v) (hc : Clear t v d) (hd : d ≤ v) :
    Prefix (t+d) (v-d) := by
  induction d with
  | zero => simpa
  | succ d ih =>
    specialize ih (fun j hj => hc j (by omega)) (by omega)
    have hpos := ih.pos
    refine ⟨by omega, ?_, ?_⟩
    · rw [← Nat.add_assoc, a.eq_2, if_neg (by omega), ih.val, hc d (by omega),
        ← Int.natCast_sub (show 1 ≤ v-d by omega), Int.natAbs_natCast]
      omega
    · intro i hi hit hz
      have hne : i ≠ t+d := by intro he; rw [he, ih.val] at hz; omega
      exact ih.ok i hi (by omega) hz

theorem jump {t v d : ℕ} (h : Prefix t v) (hc : Clear t v d) (hd : d < v) :
    Prefix (t+d+1) (v-d-(v-d).gcd (10*(t+d)+9)) := by
  have hs := skip h hc hd.le
  have ht := hs.pos
  refine ⟨by omega, ?_, ?_⟩
  · rw [a.eq_2, if_neg (by omega), hs.val,
        ← Int.natCast_sub (Nat.gcd_le_left _ (show 0 < v-d by omega)), Int.natAbs_natCast]
  · intro i hi hit hz
    have hne : i ≠ t+d := by intro he; rw [he, hs.val] at hz; omega
    exact hs.ok i hi (by omega) hz

theorem restart {t v : ℕ} (h : Prefix t v) (hp : (10*(t+v)+9).Prime) :
    Prefix (t+v+1) (10*(t+v)+9) := by
  have hc : Clear t v v := by
    apply factored t v v [10*(t+v)+9] ⟨hp, trivial⟩
    simp [Nat.mod_eq_of_lt (show v < 10*(t+v)+9 by omega)]
  have hs := skip h hc le_rfl
  have ht := hs.pos
  have hz : a (t+v) = 0 := by rw [hs.val, Nat.sub_self]
  refine ⟨by omega, ?_, ?_⟩
  · rw [a.eq_2, if_neg (by omega), hz]
    simp only [Nat.gcd_zero_left, Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
  · intro i hi hit hi0
    by_cases he : i = t+v
    · exact he.symm ▸ hp
    · exact hs.ok i hi (by omega) hi0

theorem first : Prefix 3 29 := by
  refine ⟨by decide, by decide, ?_⟩
  intro i hi hit hz
  interval_cases i
  · exact absurd hz (by decide)
  · decide
theorem p2 : Nat.Prime 2 := by decide +kernel
theorem p3 : Nat.Prime 3 := by decide +kernel
theorem p5 : Nat.Prime 5 := by decide +kernel
theorem p7 : Nat.Prime 7 := by decide +kernel
theorem p11 : Nat.Prime 11 := by decide +kernel
theorem p13 : Nat.Prime 13 := by decide +kernel
theorem p17 : Nat.Prime 17 := by decide +kernel
theorem p19 : Nat.Prime 19 := by decide +kernel
theorem p23 : Nat.Prime 23 := by decide +kernel
theorem p29 : Nat.Prime 29 := by decide +kernel
theorem p31 : Nat.Prime 31 := by decide +kernel
theorem p37 : Nat.Prime 37 := by decide +kernel
theorem p41 : Nat.Prime 41 := by decide +kernel
theorem p43 : Nat.Prime 43 := by decide +kernel
theorem p47 : Nat.Prime 47 := by decide +kernel
theorem p53 : Nat.Prime 53 := by decide +kernel
theorem p59 : Nat.Prime 59 := by decide +kernel
theorem p61 : Nat.Prime 61 := by decide +kernel
theorem p67 : Nat.Prime 67 := by decide +kernel
theorem p71 : Nat.Prime 71 := by decide +kernel
theorem p73 : Nat.Prime 73 := by decide +kernel
theorem p79 : Nat.Prime 79 := by decide +kernel
theorem p83 : Nat.Prime 83 := by decide +kernel
theorem p89 : Nat.Prime 89 := by decide +kernel
theorem p97 : Nat.Prime 97 := by decide +kernel
theorem p101 : Nat.Prime 101 := by decide +kernel
theorem p103 : Nat.Prime 103 := by decide +kernel
theorem p107 : Nat.Prime 107 := by decide +kernel
theorem p109 : Nat.Prime 109 := by decide +kernel
theorem p113 : Nat.Prime 113 := by decide +kernel
theorem p127 : Nat.Prime 127 := by decide +kernel
theorem p131 : Nat.Prime 131 := by decide +kernel
theorem p137 : Nat.Prime 137 := by decide +kernel
theorem p139 : Nat.Prime 139 := by decide +kernel
theorem p149 : Nat.Prime 149 := by decide +kernel
theorem p151 : Nat.Prime 151 := by decide +kernel
theorem p157 : Nat.Prime 157 := by decide +kernel
theorem p163 : Nat.Prime 163 := by decide +kernel
theorem p167 : Nat.Prime 167 := by decide +kernel
theorem p173 : Nat.Prime 173 := by decide +kernel
theorem p179 : Nat.Prime 179 := by decide +kernel
theorem p181 : Nat.Prime 181 := by decide +kernel
theorem p191 : Nat.Prime 191 := by decide +kernel
theorem p193 : Nat.Prime 193 := by decide +kernel
theorem p197 : Nat.Prime 197 := by decide +kernel
theorem p199 : Nat.Prime 199 := by decide +kernel
theorem p211 : Nat.Prime 211 := luc 211 2 [2, 3, 5, 7] ⟨p2, p3, p5, p7, trivial⟩ (by decide +kernel)
theorem p223 : Nat.Prime 223 := luc 223 3 [2, 3, 37] ⟨p2, p3, p37, trivial⟩ (by decide +kernel)
theorem p227 : Nat.Prime 227 := luc 227 2 [2, 113] ⟨p2, p113, trivial⟩ (by decide +kernel)
theorem p229 : Nat.Prime 229 := luc 229 6 [2, 2, 3, 19] ⟨p2, p2, p3, p19, trivial⟩ (by decide +kernel)
theorem p233 : Nat.Prime 233 := luc 233 3 [2, 2, 2, 29] ⟨p2, p2, p2, p29, trivial⟩ (by decide +kernel)
theorem p239 : Nat.Prime 239 := luc 239 7 [2, 7, 17] ⟨p2, p7, p17, trivial⟩ (by decide +kernel)
theorem p241 : Nat.Prime 241 := luc 241 7 [2, 2, 2, 2, 3, 5] ⟨p2, p2, p2, p2, p3, p5, trivial⟩ (by decide +kernel)
theorem p251 : Nat.Prime 251 := luc 251 6 [2, 5, 5, 5] ⟨p2, p5, p5, p5, trivial⟩ (by decide +kernel)
theorem p257 : Nat.Prime 257 := luc 257 3 [2, 2, 2, 2, 2, 2, 2, 2] ⟨p2, p2, p2, p2, p2, p2, p2, p2, trivial⟩ (by decide +kernel)
theorem p263 : Nat.Prime 263 := luc 263 5 [2, 131] ⟨p2, p131, trivial⟩ (by decide +kernel)
theorem p269 : Nat.Prime 269 := luc 269 2 [2, 2, 67] ⟨p2, p2, p67, trivial⟩ (by decide +kernel)
theorem p271 : Nat.Prime 271 := luc 271 6 [2, 3, 3, 3, 5] ⟨p2, p3, p3, p3, p5, trivial⟩ (by decide +kernel)
theorem p277 : Nat.Prime 277 := luc 277 5 [2, 2, 3, 23] ⟨p2, p2, p3, p23, trivial⟩ (by decide +kernel)
theorem p281 : Nat.Prime 281 := luc 281 3 [2, 2, 2, 5, 7] ⟨p2, p2, p2, p5, p7, trivial⟩ (by decide +kernel)
theorem p283 : Nat.Prime 283 := luc 283 3 [2, 3, 47] ⟨p2, p3, p47, trivial⟩ (by decide +kernel)
theorem p293 : Nat.Prime 293 := luc 293 2 [2, 2, 73] ⟨p2, p2, p73, trivial⟩ (by decide +kernel)
theorem p307 : Nat.Prime 307 := luc 307 5 [2, 3, 3, 17] ⟨p2, p3, p3, p17, trivial⟩ (by decide +kernel)
theorem p311 : Nat.Prime 311 := luc 311 17 [2, 5, 31] ⟨p2, p5, p31, trivial⟩ (by decide +kernel)
theorem p313 : Nat.Prime 313 := luc 313 10 [2, 2, 2, 3, 13] ⟨p2, p2, p2, p3, p13, trivial⟩ (by decide +kernel)
theorem p317 : Nat.Prime 317 := luc 317 2 [2, 2, 79] ⟨p2, p2, p79, trivial⟩ (by decide +kernel)
theorem p331 : Nat.Prime 331 := luc 331 3 [2, 3, 5, 11] ⟨p2, p3, p5, p11, trivial⟩ (by decide +kernel)
theorem p337 : Nat.Prime 337 := luc 337 10 [2, 2, 2, 2, 3, 7] ⟨p2, p2, p2, p2, p3, p7, trivial⟩ (by decide +kernel)
theorem p347 : Nat.Prime 347 := luc 347 2 [2, 173] ⟨p2, p173, trivial⟩ (by decide +kernel)
theorem p349 : Nat.Prime 349 := luc 349 2 [2, 2, 3, 29] ⟨p2, p2, p3, p29, trivial⟩ (by decide +kernel)
theorem p353 : Nat.Prime 353 := luc 353 3 [2, 2, 2, 2, 2, 11] ⟨p2, p2, p2, p2, p2, p11, trivial⟩ (by decide +kernel)
theorem p359 : Nat.Prime 359 := luc 359 7 [2, 179] ⟨p2, p179, trivial⟩ (by decide +kernel)
theorem p367 : Nat.Prime 367 := luc 367 6 [2, 3, 61] ⟨p2, p3, p61, trivial⟩ (by decide +kernel)
theorem p373 : Nat.Prime 373 := luc 373 2 [2, 2, 3, 31] ⟨p2, p2, p3, p31, trivial⟩ (by decide +kernel)
theorem p379 : Nat.Prime 379 := luc 379 2 [2, 3, 3, 3, 7] ⟨p2, p3, p3, p3, p7, trivial⟩ (by decide +kernel)
theorem p383 : Nat.Prime 383 := luc 383 5 [2, 191] ⟨p2, p191, trivial⟩ (by decide +kernel)
theorem p389 : Nat.Prime 389 := luc 389 2 [2, 2, 97] ⟨p2, p2, p97, trivial⟩ (by decide +kernel)
theorem p397 : Nat.Prime 397 := luc 397 5 [2, 2, 3, 3, 11] ⟨p2, p2, p3, p3, p11, trivial⟩ (by decide +kernel)
theorem p401 : Nat.Prime 401 := luc 401 3 [2, 2, 2, 2, 5, 5] ⟨p2, p2, p2, p2, p5, p5, trivial⟩ (by decide +kernel)
theorem p409 : Nat.Prime 409 := luc 409 21 [2, 2, 2, 3, 17] ⟨p2, p2, p2, p3, p17, trivial⟩ (by decide +kernel)
theorem p419 : Nat.Prime 419 := luc 419 2 [2, 11, 19] ⟨p2, p11, p19, trivial⟩ (by decide +kernel)
theorem p421 : Nat.Prime 421 := luc 421 2 [2, 2, 3, 5, 7] ⟨p2, p2, p3, p5, p7, trivial⟩ (by decide +kernel)
theorem p431 : Nat.Prime 431 := luc 431 7 [2, 5, 43] ⟨p2, p5, p43, trivial⟩ (by decide +kernel)
theorem p433 : Nat.Prime 433 := luc 433 5 [2, 2, 2, 2, 3, 3, 3] ⟨p2, p2, p2, p2, p3, p3, p3, trivial⟩ (by decide +kernel)
theorem p439 : Nat.Prime 439 := luc 439 15 [2, 3, 73] ⟨p2, p3, p73, trivial⟩ (by decide +kernel)
theorem p443 : Nat.Prime 443 := luc 443 2 [2, 13, 17] ⟨p2, p13, p17, trivial⟩ (by decide +kernel)
theorem p449 : Nat.Prime 449 := luc 449 3 [2, 2, 2, 2, 2, 2, 7] ⟨p2, p2, p2, p2, p2, p2, p7, trivial⟩ (by decide +kernel)
theorem p457 : Nat.Prime 457 := luc 457 13 [2, 2, 2, 3, 19] ⟨p2, p2, p2, p3, p19, trivial⟩ (by decide +kernel)
theorem p461 : Nat.Prime 461 := luc 461 2 [2, 2, 5, 23] ⟨p2, p2, p5, p23, trivial⟩ (by decide +kernel)
theorem p463 : Nat.Prime 463 := luc 463 3 [2, 3, 7, 11] ⟨p2, p3, p7, p11, trivial⟩ (by decide +kernel)
theorem p467 : Nat.Prime 467 := luc 467 2 [2, 233] ⟨p2, p233, trivial⟩ (by decide +kernel)
theorem p479 : Nat.Prime 479 := luc 479 13 [2, 239] ⟨p2, p239, trivial⟩ (by decide +kernel)
theorem p487 : Nat.Prime 487 := luc 487 3 [2, 3, 3, 3, 3, 3] ⟨p2, p3, p3, p3, p3, p3, trivial⟩ (by decide +kernel)
theorem p491 : Nat.Prime 491 := luc 491 2 [2, 5, 7, 7] ⟨p2, p5, p7, p7, trivial⟩ (by decide +kernel)
theorem p499 : Nat.Prime 499 := luc 499 7 [2, 3, 83] ⟨p2, p3, p83, trivial⟩ (by decide +kernel)
theorem p503 : Nat.Prime 503 := luc 503 5 [2, 251] ⟨p2, p251, trivial⟩ (by decide +kernel)
theorem p509 : Nat.Prime 509 := luc 509 2 [2, 2, 127] ⟨p2, p2, p127, trivial⟩ (by decide +kernel)
theorem p523 : Nat.Prime 523 := luc 523 2 [2, 3, 3, 29] ⟨p2, p3, p3, p29, trivial⟩ (by decide +kernel)
theorem p541 : Nat.Prime 541 := luc 541 2 [2, 2, 3, 3, 3, 5] ⟨p2, p2, p3, p3, p3, p5, trivial⟩ (by decide +kernel)
theorem p547 : Nat.Prime 547 := luc 547 2 [2, 3, 7, 13] ⟨p2, p3, p7, p13, trivial⟩ (by decide +kernel)
theorem p557 : Nat.Prime 557 := luc 557 2 [2, 2, 139] ⟨p2, p2, p139, trivial⟩ (by decide +kernel)
theorem p563 : Nat.Prime 563 := luc 563 2 [2, 281] ⟨p2, p281, trivial⟩ (by decide +kernel)
theorem p569 : Nat.Prime 569 := luc 569 3 [2, 2, 2, 71] ⟨p2, p2, p2, p71, trivial⟩ (by decide +kernel)
theorem p571 : Nat.Prime 571 := luc 571 3 [2, 3, 5, 19] ⟨p2, p3, p5, p19, trivial⟩ (by decide +kernel)
theorem p577 : Nat.Prime 577 := luc 577 5 [2, 2, 2, 2, 2, 2, 3, 3] ⟨p2, p2, p2, p2, p2, p2, p3, p3, trivial⟩ (by decide +kernel)
theorem p587 : Nat.Prime 587 := luc 587 2 [2, 293] ⟨p2, p293, trivial⟩ (by decide +kernel)
theorem p593 : Nat.Prime 593 := luc 593 3 [2, 2, 2, 2, 37] ⟨p2, p2, p2, p2, p37, trivial⟩ (by decide +kernel)
theorem p599 : Nat.Prime 599 := luc 599 7 [2, 13, 23] ⟨p2, p13, p23, trivial⟩ (by decide +kernel)
theorem p601 : Nat.Prime 601 := luc 601 7 [2, 2, 2, 3, 5, 5] ⟨p2, p2, p2, p3, p5, p5, trivial⟩ (by decide +kernel)
theorem p607 : Nat.Prime 607 := luc 607 3 [2, 3, 101] ⟨p2, p3, p101, trivial⟩ (by decide +kernel)
theorem p613 : Nat.Prime 613 := luc 613 2 [2, 2, 3, 3, 17] ⟨p2, p2, p3, p3, p17, trivial⟩ (by decide +kernel)
theorem p617 : Nat.Prime 617 := luc 617 3 [2, 2, 2, 7, 11] ⟨p2, p2, p2, p7, p11, trivial⟩ (by decide +kernel)
theorem p619 : Nat.Prime 619 := luc 619 2 [2, 3, 103] ⟨p2, p3, p103, trivial⟩ (by decide +kernel)
theorem p631 : Nat.Prime 631 := luc 631 3 [2, 3, 3, 5, 7] ⟨p2, p3, p3, p5, p7, trivial⟩ (by decide +kernel)
theorem p641 : Nat.Prime 641 := luc 641 3 [2, 2, 2, 2, 2, 2, 2, 5] ⟨p2, p2, p2, p2, p2, p2, p2, p5, trivial⟩ (by decide +kernel)
theorem p643 : Nat.Prime 643 := luc 643 11 [2, 3, 107] ⟨p2, p3, p107, trivial⟩ (by decide +kernel)
theorem p647 : Nat.Prime 647 := luc 647 5 [2, 17, 19] ⟨p2, p17, p19, trivial⟩ (by decide +kernel)
theorem p653 : Nat.Prime 653 := luc 653 2 [2, 2, 163] ⟨p2, p2, p163, trivial⟩ (by decide +kernel)
theorem p659 : Nat.Prime 659 := luc 659 2 [2, 7, 47] ⟨p2, p7, p47, trivial⟩ (by decide +kernel)
theorem p661 : Nat.Prime 661 := luc 661 2 [2, 2, 3, 5, 11] ⟨p2, p2, p3, p5, p11, trivial⟩ (by decide +kernel)
theorem p673 : Nat.Prime 673 := luc 673 5 [2, 2, 2, 2, 2, 3, 7] ⟨p2, p2, p2, p2, p2, p3, p7, trivial⟩ (by decide +kernel)
theorem p677 : Nat.Prime 677 := luc 677 2 [2, 2, 13, 13] ⟨p2, p2, p13, p13, trivial⟩ (by decide +kernel)
theorem p683 : Nat.Prime 683 := luc 683 5 [2, 11, 31] ⟨p2, p11, p31, trivial⟩ (by decide +kernel)
theorem p691 : Nat.Prime 691 := luc 691 3 [2, 3, 5, 23] ⟨p2, p3, p5, p23, trivial⟩ (by decide +kernel)
theorem p701 : Nat.Prime 701 := luc 701 2 [2, 2, 5, 5, 7] ⟨p2, p2, p5, p5, p7, trivial⟩ (by decide +kernel)
theorem p709 : Nat.Prime 709 := luc 709 2 [2, 2, 3, 59] ⟨p2, p2, p3, p59, trivial⟩ (by decide +kernel)
theorem p719 : Nat.Prime 719 := luc 719 11 [2, 359] ⟨p2, p359, trivial⟩ (by decide +kernel)
theorem p727 : Nat.Prime 727 := luc 727 5 [2, 3, 11, 11] ⟨p2, p3, p11, p11, trivial⟩ (by decide +kernel)
theorem p739 : Nat.Prime 739 := luc 739 3 [2, 3, 3, 41] ⟨p2, p3, p3, p41, trivial⟩ (by decide +kernel)
theorem p743 : Nat.Prime 743 := luc 743 5 [2, 7, 53] ⟨p2, p7, p53, trivial⟩ (by decide +kernel)
theorem p761 : Nat.Prime 761 := luc 761 6 [2, 2, 2, 5, 19] ⟨p2, p2, p2, p5, p19, trivial⟩ (by decide +kernel)
theorem p769 : Nat.Prime 769 := luc 769 11 [2, 2, 2, 2, 2, 2, 2, 2, 3] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p3, trivial⟩ (by decide +kernel)
theorem p787 : Nat.Prime 787 := luc 787 2 [2, 3, 131] ⟨p2, p3, p131, trivial⟩ (by decide +kernel)
theorem p797 : Nat.Prime 797 := luc 797 2 [2, 2, 199] ⟨p2, p2, p199, trivial⟩ (by decide +kernel)
theorem p809 : Nat.Prime 809 := luc 809 3 [2, 2, 2, 101] ⟨p2, p2, p2, p101, trivial⟩ (by decide +kernel)
theorem p811 : Nat.Prime 811 := luc 811 3 [2, 3, 3, 3, 3, 5] ⟨p2, p3, p3, p3, p3, p5, trivial⟩ (by decide +kernel)
theorem p821 : Nat.Prime 821 := luc 821 2 [2, 2, 5, 41] ⟨p2, p2, p5, p41, trivial⟩ (by decide +kernel)
theorem p823 : Nat.Prime 823 := luc 823 3 [2, 3, 137] ⟨p2, p3, p137, trivial⟩ (by decide +kernel)
theorem p827 : Nat.Prime 827 := luc 827 2 [2, 7, 59] ⟨p2, p7, p59, trivial⟩ (by decide +kernel)
theorem p839 : Nat.Prime 839 := luc 839 11 [2, 419] ⟨p2, p419, trivial⟩ (by decide +kernel)
theorem p853 : Nat.Prime 853 := luc 853 2 [2, 2, 3, 71] ⟨p2, p2, p3, p71, trivial⟩ (by decide +kernel)
theorem p859 : Nat.Prime 859 := luc 859 2 [2, 3, 11, 13] ⟨p2, p3, p11, p13, trivial⟩ (by decide +kernel)
theorem p863 : Nat.Prime 863 := luc 863 5 [2, 431] ⟨p2, p431, trivial⟩ (by decide +kernel)
theorem p877 : Nat.Prime 877 := luc 877 2 [2, 2, 3, 73] ⟨p2, p2, p3, p73, trivial⟩ (by decide +kernel)
theorem p883 : Nat.Prime 883 := luc 883 2 [2, 3, 3, 7, 7] ⟨p2, p3, p3, p7, p7, trivial⟩ (by decide +kernel)
theorem p919 : Nat.Prime 919 := luc 919 7 [2, 3, 3, 3, 17] ⟨p2, p3, p3, p3, p17, trivial⟩ (by decide +kernel)
theorem p929 : Nat.Prime 929 := luc 929 3 [2, 2, 2, 2, 2, 29] ⟨p2, p2, p2, p2, p2, p29, trivial⟩ (by decide +kernel)
theorem p937 : Nat.Prime 937 := luc 937 5 [2, 2, 2, 3, 3, 13] ⟨p2, p2, p2, p3, p3, p13, trivial⟩ (by decide +kernel)
theorem p953 : Nat.Prime 953 := luc 953 3 [2, 2, 2, 7, 17] ⟨p2, p2, p2, p7, p17, trivial⟩ (by decide +kernel)
theorem p967 : Nat.Prime 967 := luc 967 5 [2, 3, 7, 23] ⟨p2, p3, p7, p23, trivial⟩ (by decide +kernel)
theorem p971 : Nat.Prime 971 := luc 971 6 [2, 5, 97] ⟨p2, p5, p97, trivial⟩ (by decide +kernel)
theorem p977 : Nat.Prime 977 := luc 977 3 [2, 2, 2, 2, 61] ⟨p2, p2, p2, p2, p61, trivial⟩ (by decide +kernel)
theorem p997 : Nat.Prime 997 := luc 997 7 [2, 2, 3, 83] ⟨p2, p2, p3, p83, trivial⟩ (by decide +kernel)
theorem p1009 : Nat.Prime 1009 := luc 1009 11 [2, 2, 2, 2, 3, 3, 7] ⟨p2, p2, p2, p2, p3, p3, p7, trivial⟩ (by decide +kernel)
theorem p1013 : Nat.Prime 1013 := luc 1013 3 [2, 2, 11, 23] ⟨p2, p2, p11, p23, trivial⟩ (by decide +kernel)
theorem p1019 : Nat.Prime 1019 := luc 1019 2 [2, 509] ⟨p2, p509, trivial⟩ (by decide +kernel)
theorem p1033 : Nat.Prime 1033 := luc 1033 5 [2, 2, 2, 3, 43] ⟨p2, p2, p2, p3, p43, trivial⟩ (by decide +kernel)
theorem p1039 : Nat.Prime 1039 := luc 1039 3 [2, 3, 173] ⟨p2, p3, p173, trivial⟩ (by decide +kernel)
theorem p1051 : Nat.Prime 1051 := luc 1051 7 [2, 3, 5, 5, 7] ⟨p2, p3, p5, p5, p7, trivial⟩ (by decide +kernel)
theorem p1061 : Nat.Prime 1061 := luc 1061 2 [2, 2, 5, 53] ⟨p2, p2, p5, p53, trivial⟩ (by decide +kernel)
theorem p1063 : Nat.Prime 1063 := luc 1063 3 [2, 3, 3, 59] ⟨p2, p3, p3, p59, trivial⟩ (by decide +kernel)
theorem p1087 : Nat.Prime 1087 := luc 1087 3 [2, 3, 181] ⟨p2, p3, p181, trivial⟩ (by decide +kernel)
theorem p1091 : Nat.Prime 1091 := luc 1091 2 [2, 5, 109] ⟨p2, p5, p109, trivial⟩ (by decide +kernel)
theorem p1093 : Nat.Prime 1093 := luc 1093 5 [2, 2, 3, 7, 13] ⟨p2, p2, p3, p7, p13, trivial⟩ (by decide +kernel)
theorem p1097 : Nat.Prime 1097 := luc 1097 3 [2, 2, 2, 137] ⟨p2, p2, p2, p137, trivial⟩ (by decide +kernel)
theorem p1109 : Nat.Prime 1109 := luc 1109 2 [2, 2, 277] ⟨p2, p2, p277, trivial⟩ (by decide +kernel)
theorem p1123 : Nat.Prime 1123 := luc 1123 2 [2, 3, 11, 17] ⟨p2, p3, p11, p17, trivial⟩ (by decide +kernel)
theorem p1151 : Nat.Prime 1151 := luc 1151 17 [2, 5, 5, 23] ⟨p2, p5, p5, p23, trivial⟩ (by decide +kernel)
theorem p1153 : Nat.Prime 1153 := luc 1153 5 [2, 2, 2, 2, 2, 2, 2, 3, 3] ⟨p2, p2, p2, p2, p2, p2, p2, p3, p3, trivial⟩ (by decide +kernel)
theorem p1171 : Nat.Prime 1171 := luc 1171 2 [2, 3, 3, 5, 13] ⟨p2, p3, p3, p5, p13, trivial⟩ (by decide +kernel)
theorem p1187 : Nat.Prime 1187 := luc 1187 2 [2, 593] ⟨p2, p593, trivial⟩ (by decide +kernel)
theorem p1193 : Nat.Prime 1193 := luc 1193 3 [2, 2, 2, 149] ⟨p2, p2, p2, p149, trivial⟩ (by decide +kernel)
theorem p1201 : Nat.Prime 1201 := luc 1201 11 [2, 2, 2, 2, 3, 5, 5] ⟨p2, p2, p2, p2, p3, p5, p5, trivial⟩ (by decide +kernel)
theorem p1217 : Nat.Prime 1217 := luc 1217 3 [2, 2, 2, 2, 2, 2, 19] ⟨p2, p2, p2, p2, p2, p2, p19, trivial⟩ (by decide +kernel)
theorem p1229 : Nat.Prime 1229 := luc 1229 2 [2, 2, 307] ⟨p2, p2, p307, trivial⟩ (by decide +kernel)
theorem p1231 : Nat.Prime 1231 := luc 1231 3 [2, 3, 5, 41] ⟨p2, p3, p5, p41, trivial⟩ (by decide +kernel)
theorem p1249 : Nat.Prime 1249 := luc 1249 7 [2, 2, 2, 2, 2, 3, 13] ⟨p2, p2, p2, p2, p2, p3, p13, trivial⟩ (by decide +kernel)
theorem p1297 : Nat.Prime 1297 := luc 1297 10 [2, 2, 2, 2, 3, 3, 3, 3] ⟨p2, p2, p2, p2, p3, p3, p3, p3, trivial⟩ (by decide +kernel)
theorem p1301 : Nat.Prime 1301 := luc 1301 2 [2, 2, 5, 5, 13] ⟨p2, p2, p5, p5, p13, trivial⟩ (by decide +kernel)
theorem p1303 : Nat.Prime 1303 := luc 1303 6 [2, 3, 7, 31] ⟨p2, p3, p7, p31, trivial⟩ (by decide +kernel)
theorem p1307 : Nat.Prime 1307 := luc 1307 2 [2, 653] ⟨p2, p653, trivial⟩ (by decide +kernel)
theorem p1327 : Nat.Prime 1327 := luc 1327 3 [2, 3, 13, 17] ⟨p2, p3, p13, p17, trivial⟩ (by decide +kernel)
theorem p1367 : Nat.Prime 1367 := luc 1367 5 [2, 683] ⟨p2, p683, trivial⟩ (by decide +kernel)
theorem p1381 : Nat.Prime 1381 := luc 1381 2 [2, 2, 3, 5, 23] ⟨p2, p2, p3, p5, p23, trivial⟩ (by decide +kernel)
theorem p1409 : Nat.Prime 1409 := luc 1409 3 [2, 2, 2, 2, 2, 2, 2, 11] ⟨p2, p2, p2, p2, p2, p2, p2, p11, trivial⟩ (by decide +kernel)
theorem p1423 : Nat.Prime 1423 := luc 1423 3 [2, 3, 3, 79] ⟨p2, p3, p3, p79, trivial⟩ (by decide +kernel)
theorem p1433 : Nat.Prime 1433 := luc 1433 3 [2, 2, 2, 179] ⟨p2, p2, p2, p179, trivial⟩ (by decide +kernel)
theorem p1439 : Nat.Prime 1439 := luc 1439 7 [2, 719] ⟨p2, p719, trivial⟩ (by decide +kernel)
theorem p1489 : Nat.Prime 1489 := luc 1489 14 [2, 2, 2, 2, 3, 31] ⟨p2, p2, p2, p2, p3, p31, trivial⟩ (by decide +kernel)
theorem p1499 : Nat.Prime 1499 := luc 1499 2 [2, 7, 107] ⟨p2, p7, p107, trivial⟩ (by decide +kernel)
theorem p1523 : Nat.Prime 1523 := luc 1523 2 [2, 761] ⟨p2, p761, trivial⟩ (by decide +kernel)
theorem p1553 : Nat.Prime 1553 := luc 1553 3 [2, 2, 2, 2, 97] ⟨p2, p2, p2, p2, p97, trivial⟩ (by decide +kernel)
theorem p1559 : Nat.Prime 1559 := luc 1559 19 [2, 19, 41] ⟨p2, p19, p41, trivial⟩ (by decide +kernel)
theorem p1567 : Nat.Prime 1567 := luc 1567 3 [2, 3, 3, 3, 29] ⟨p2, p3, p3, p3, p29, trivial⟩ (by decide +kernel)
theorem p1583 : Nat.Prime 1583 := luc 1583 5 [2, 7, 113] ⟨p2, p7, p113, trivial⟩ (by decide +kernel)
theorem p1609 : Nat.Prime 1609 := luc 1609 7 [2, 2, 2, 3, 67] ⟨p2, p2, p2, p3, p67, trivial⟩ (by decide +kernel)
theorem p1613 : Nat.Prime 1613 := luc 1613 3 [2, 2, 13, 31] ⟨p2, p2, p13, p31, trivial⟩ (by decide +kernel)
theorem p1619 : Nat.Prime 1619 := luc 1619 2 [2, 809] ⟨p2, p809, trivial⟩ (by decide +kernel)
theorem p1621 : Nat.Prime 1621 := luc 1621 2 [2, 2, 3, 3, 3, 3, 5] ⟨p2, p2, p3, p3, p3, p3, p5, trivial⟩ (by decide +kernel)
theorem p1627 : Nat.Prime 1627 := luc 1627 3 [2, 3, 271] ⟨p2, p3, p271, trivial⟩ (by decide +kernel)
theorem p1637 : Nat.Prime 1637 := luc 1637 2 [2, 2, 409] ⟨p2, p2, p409, trivial⟩ (by decide +kernel)
theorem p1667 : Nat.Prime 1667 := luc 1667 2 [2, 7, 7, 17] ⟨p2, p7, p7, p17, trivial⟩ (by decide +kernel)
theorem p1669 : Nat.Prime 1669 := luc 1669 2 [2, 2, 3, 139] ⟨p2, p2, p3, p139, trivial⟩ (by decide +kernel)
theorem p1697 : Nat.Prime 1697 := luc 1697 3 [2, 2, 2, 2, 2, 53] ⟨p2, p2, p2, p2, p2, p53, trivial⟩ (by decide +kernel)
theorem p1699 : Nat.Prime 1699 := luc 1699 3 [2, 3, 283] ⟨p2, p3, p283, trivial⟩ (by decide +kernel)
theorem p1721 : Nat.Prime 1721 := luc 1721 3 [2, 2, 2, 5, 43] ⟨p2, p2, p2, p5, p43, trivial⟩ (by decide +kernel)
theorem p1723 : Nat.Prime 1723 := luc 1723 3 [2, 3, 7, 41] ⟨p2, p3, p7, p41, trivial⟩ (by decide +kernel)
theorem p1733 : Nat.Prime 1733 := luc 1733 2 [2, 2, 433] ⟨p2, p2, p433, trivial⟩ (by decide +kernel)
theorem p1753 : Nat.Prime 1753 := luc 1753 7 [2, 2, 2, 3, 73] ⟨p2, p2, p2, p3, p73, trivial⟩ (by decide +kernel)
theorem p1777 : Nat.Prime 1777 := luc 1777 5 [2, 2, 2, 2, 3, 37] ⟨p2, p2, p2, p2, p3, p37, trivial⟩ (by decide +kernel)
theorem p1787 : Nat.Prime 1787 := luc 1787 2 [2, 19, 47] ⟨p2, p19, p47, trivial⟩ (by decide +kernel)
theorem p1789 : Nat.Prime 1789 := luc 1789 6 [2, 2, 3, 149] ⟨p2, p2, p3, p149, trivial⟩ (by decide +kernel)
theorem p1801 : Nat.Prime 1801 := luc 1801 11 [2, 2, 2, 3, 3, 5, 5] ⟨p2, p2, p2, p3, p3, p5, p5, trivial⟩ (by decide +kernel)
theorem p1831 : Nat.Prime 1831 := luc 1831 3 [2, 3, 5, 61] ⟨p2, p3, p5, p61, trivial⟩ (by decide +kernel)
theorem p1847 : Nat.Prime 1847 := luc 1847 5 [2, 13, 71] ⟨p2, p13, p71, trivial⟩ (by decide +kernel)
theorem p1879 : Nat.Prime 1879 := luc 1879 6 [2, 3, 313] ⟨p2, p3, p313, trivial⟩ (by decide +kernel)
theorem p1889 : Nat.Prime 1889 := luc 1889 3 [2, 2, 2, 2, 2, 59] ⟨p2, p2, p2, p2, p2, p59, trivial⟩ (by decide +kernel)
theorem p1901 : Nat.Prime 1901 := luc 1901 2 [2, 2, 5, 5, 19] ⟨p2, p2, p5, p5, p19, trivial⟩ (by decide +kernel)
theorem p1907 : Nat.Prime 1907 := luc 1907 2 [2, 953] ⟨p2, p953, trivial⟩ (by decide +kernel)
theorem p1931 : Nat.Prime 1931 := luc 1931 2 [2, 5, 193] ⟨p2, p5, p193, trivial⟩ (by decide +kernel)
theorem p1949 : Nat.Prime 1949 := luc 1949 2 [2, 2, 487] ⟨p2, p2, p487, trivial⟩ (by decide +kernel)
theorem p1973 : Nat.Prime 1973 := luc 1973 2 [2, 2, 17, 29] ⟨p2, p2, p17, p29, trivial⟩ (by decide +kernel)
theorem p1987 : Nat.Prime 1987 := luc 1987 2 [2, 3, 331] ⟨p2, p3, p331, trivial⟩ (by decide +kernel)
theorem p2017 : Nat.Prime 2017 := luc 2017 5 [2, 2, 2, 2, 2, 3, 3, 7] ⟨p2, p2, p2, p2, p2, p3, p3, p7, trivial⟩ (by decide +kernel)
theorem p2027 : Nat.Prime 2027 := luc 2027 2 [2, 1013] ⟨p2, p1013, trivial⟩ (by decide +kernel)
theorem p2029 : Nat.Prime 2029 := luc 2029 2 [2, 2, 3, 13, 13] ⟨p2, p2, p3, p13, p13, trivial⟩ (by decide +kernel)
theorem p2039 : Nat.Prime 2039 := luc 2039 7 [2, 1019] ⟨p2, p1019, trivial⟩ (by decide +kernel)
theorem p2069 : Nat.Prime 2069 := luc 2069 2 [2, 2, 11, 47] ⟨p2, p2, p11, p47, trivial⟩ (by decide +kernel)
theorem p2089 : Nat.Prime 2089 := luc 2089 7 [2, 2, 2, 3, 3, 29] ⟨p2, p2, p2, p3, p3, p29, trivial⟩ (by decide +kernel)
theorem p2113 : Nat.Prime 2113 := luc 2113 5 [2, 2, 2, 2, 2, 2, 3, 11] ⟨p2, p2, p2, p2, p2, p2, p3, p11, trivial⟩ (by decide +kernel)
theorem p2137 : Nat.Prime 2137 := luc 2137 10 [2, 2, 2, 3, 89] ⟨p2, p2, p2, p3, p89, trivial⟩ (by decide +kernel)
theorem p2141 : Nat.Prime 2141 := luc 2141 2 [2, 2, 5, 107] ⟨p2, p2, p5, p107, trivial⟩ (by decide +kernel)
theorem p2153 : Nat.Prime 2153 := luc 2153 3 [2, 2, 2, 269] ⟨p2, p2, p2, p269, trivial⟩ (by decide +kernel)
theorem p2161 : Nat.Prime 2161 := luc 2161 23 [2, 2, 2, 2, 3, 3, 3, 5] ⟨p2, p2, p2, p2, p3, p3, p3, p5, trivial⟩ (by decide +kernel)
theorem p2221 : Nat.Prime 2221 := luc 2221 2 [2, 2, 3, 5, 37] ⟨p2, p2, p3, p5, p37, trivial⟩ (by decide +kernel)
theorem p2273 : Nat.Prime 2273 := luc 2273 3 [2, 2, 2, 2, 2, 71] ⟨p2, p2, p2, p2, p2, p71, trivial⟩ (by decide +kernel)
theorem p2281 : Nat.Prime 2281 := luc 2281 7 [2, 2, 2, 3, 5, 19] ⟨p2, p2, p2, p3, p5, p19, trivial⟩ (by decide +kernel)
theorem p2287 : Nat.Prime 2287 := luc 2287 19 [2, 3, 3, 127] ⟨p2, p3, p3, p127, trivial⟩ (by decide +kernel)
theorem p2293 : Nat.Prime 2293 := luc 2293 2 [2, 2, 3, 191] ⟨p2, p2, p3, p191, trivial⟩ (by decide +kernel)
theorem p2297 : Nat.Prime 2297 := luc 2297 5 [2, 2, 2, 7, 41] ⟨p2, p2, p2, p7, p41, trivial⟩ (by decide +kernel)
theorem p2309 : Nat.Prime 2309 := luc 2309 2 [2, 2, 577] ⟨p2, p2, p577, trivial⟩ (by decide +kernel)
theorem p2311 : Nat.Prime 2311 := luc 2311 3 [2, 3, 5, 7, 11] ⟨p2, p3, p5, p7, p11, trivial⟩ (by decide +kernel)
theorem p2333 : Nat.Prime 2333 := luc 2333 2 [2, 2, 11, 53] ⟨p2, p2, p11, p53, trivial⟩ (by decide +kernel)
theorem p2339 : Nat.Prime 2339 := luc 2339 2 [2, 7, 167] ⟨p2, p7, p167, trivial⟩ (by decide +kernel)
theorem p2377 : Nat.Prime 2377 := luc 2377 5 [2, 2, 2, 3, 3, 3, 11] ⟨p2, p2, p2, p3, p3, p3, p11, trivial⟩ (by decide +kernel)
theorem p2383 : Nat.Prime 2383 := luc 2383 5 [2, 3, 397] ⟨p2, p3, p397, trivial⟩ (by decide +kernel)
theorem p2389 : Nat.Prime 2389 := luc 2389 2 [2, 2, 3, 199] ⟨p2, p2, p3, p199, trivial⟩ (by decide +kernel)
theorem p2411 : Nat.Prime 2411 := luc 2411 6 [2, 5, 241] ⟨p2, p5, p241, trivial⟩ (by decide +kernel)
theorem p2417 : Nat.Prime 2417 := luc 2417 3 [2, 2, 2, 2, 151] ⟨p2, p2, p2, p2, p151, trivial⟩ (by decide +kernel)
theorem p2459 : Nat.Prime 2459 := luc 2459 2 [2, 1229] ⟨p2, p1229, trivial⟩ (by decide +kernel)
theorem p2467 : Nat.Prime 2467 := luc 2467 2 [2, 3, 3, 137] ⟨p2, p3, p3, p137, trivial⟩ (by decide +kernel)
theorem p2477 : Nat.Prime 2477 := luc 2477 2 [2, 2, 619] ⟨p2, p2, p619, trivial⟩ (by decide +kernel)
theorem p2503 : Nat.Prime 2503 := luc 2503 3 [2, 3, 3, 139] ⟨p2, p3, p3, p139, trivial⟩ (by decide +kernel)
theorem p2539 : Nat.Prime 2539 := luc 2539 2 [2, 3, 3, 3, 47] ⟨p2, p3, p3, p3, p47, trivial⟩ (by decide +kernel)
theorem p2549 : Nat.Prime 2549 := luc 2549 2 [2, 2, 7, 7, 13] ⟨p2, p2, p7, p7, p13, trivial⟩ (by decide +kernel)
theorem p2557 : Nat.Prime 2557 := luc 2557 2 [2, 2, 3, 3, 71] ⟨p2, p2, p3, p3, p71, trivial⟩ (by decide +kernel)
theorem p2609 : Nat.Prime 2609 := luc 2609 3 [2, 2, 2, 2, 163] ⟨p2, p2, p2, p2, p163, trivial⟩ (by decide +kernel)
theorem p2657 : Nat.Prime 2657 := luc 2657 3 [2, 2, 2, 2, 2, 83] ⟨p2, p2, p2, p2, p2, p83, trivial⟩ (by decide +kernel)
theorem p2671 : Nat.Prime 2671 := luc 2671 7 [2, 3, 5, 89] ⟨p2, p3, p5, p89, trivial⟩ (by decide +kernel)
theorem p2677 : Nat.Prime 2677 := luc 2677 2 [2, 2, 3, 223] ⟨p2, p2, p3, p223, trivial⟩ (by decide +kernel)
theorem p2683 : Nat.Prime 2683 := luc 2683 2 [2, 3, 3, 149] ⟨p2, p3, p3, p149, trivial⟩ (by decide +kernel)
theorem p2687 : Nat.Prime 2687 := luc 2687 5 [2, 17, 79] ⟨p2, p17, p79, trivial⟩ (by decide +kernel)
theorem p2707 : Nat.Prime 2707 := luc 2707 2 [2, 3, 11, 41] ⟨p2, p3, p11, p41, trivial⟩ (by decide +kernel)
theorem p2711 : Nat.Prime 2711 := luc 2711 7 [2, 5, 271] ⟨p2, p5, p271, trivial⟩ (by decide +kernel)
theorem p2719 : Nat.Prime 2719 := luc 2719 3 [2, 3, 3, 151] ⟨p2, p3, p3, p151, trivial⟩ (by decide +kernel)
theorem p2731 : Nat.Prime 2731 := luc 2731 3 [2, 3, 5, 7, 13] ⟨p2, p3, p5, p7, p13, trivial⟩ (by decide +kernel)
theorem p2789 : Nat.Prime 2789 := luc 2789 2 [2, 2, 17, 41] ⟨p2, p2, p17, p41, trivial⟩ (by decide +kernel)
theorem p2801 : Nat.Prime 2801 := luc 2801 3 [2, 2, 2, 2, 5, 5, 7] ⟨p2, p2, p2, p2, p5, p5, p7, trivial⟩ (by decide +kernel)
theorem p2819 : Nat.Prime 2819 := luc 2819 2 [2, 1409] ⟨p2, p1409, trivial⟩ (by decide +kernel)
theorem p2837 : Nat.Prime 2837 := luc 2837 2 [2, 2, 709] ⟨p2, p2, p709, trivial⟩ (by decide +kernel)
theorem p2843 : Nat.Prime 2843 := luc 2843 2 [2, 7, 7, 29] ⟨p2, p7, p7, p29, trivial⟩ (by decide +kernel)
theorem p2861 : Nat.Prime 2861 := luc 2861 2 [2, 2, 5, 11, 13] ⟨p2, p2, p5, p11, p13, trivial⟩ (by decide +kernel)
theorem p2953 : Nat.Prime 2953 := luc 2953 13 [2, 2, 2, 3, 3, 41] ⟨p2, p2, p2, p3, p3, p41, trivial⟩ (by decide +kernel)
theorem p2957 : Nat.Prime 2957 := luc 2957 2 [2, 2, 739] ⟨p2, p2, p739, trivial⟩ (by decide +kernel)
theorem p2969 : Nat.Prime 2969 := luc 2969 3 [2, 2, 2, 7, 53] ⟨p2, p2, p2, p7, p53, trivial⟩ (by decide +kernel)
theorem p2999 : Nat.Prime 2999 := luc 2999 17 [2, 1499] ⟨p2, p1499, trivial⟩ (by decide +kernel)
theorem p3001 : Nat.Prime 3001 := luc 3001 14 [2, 2, 2, 3, 5, 5, 5] ⟨p2, p2, p2, p3, p5, p5, p5, trivial⟩ (by decide +kernel)
theorem p3019 : Nat.Prime 3019 := luc 3019 2 [2, 3, 503] ⟨p2, p3, p503, trivial⟩ (by decide +kernel)
theorem p3067 : Nat.Prime 3067 := luc 3067 2 [2, 3, 7, 73] ⟨p2, p3, p7, p73, trivial⟩ (by decide +kernel)
theorem p3079 : Nat.Prime 3079 := luc 3079 6 [2, 3, 3, 3, 3, 19] ⟨p2, p3, p3, p3, p3, p19, trivial⟩ (by decide +kernel)
theorem p3137 : Nat.Prime 3137 := luc 3137 3 [2, 2, 2, 2, 2, 2, 7, 7] ⟨p2, p2, p2, p2, p2, p2, p7, p7, trivial⟩ (by decide +kernel)
theorem p3167 : Nat.Prime 3167 := luc 3167 5 [2, 1583] ⟨p2, p1583, trivial⟩ (by decide +kernel)
theorem p3191 : Nat.Prime 3191 := luc 3191 11 [2, 5, 11, 29] ⟨p2, p5, p11, p29, trivial⟩ (by decide +kernel)
theorem p3313 : Nat.Prime 3313 := luc 3313 10 [2, 2, 2, 2, 3, 3, 23] ⟨p2, p2, p2, p2, p3, p3, p23, trivial⟩ (by decide +kernel)
theorem p3319 : Nat.Prime 3319 := luc 3319 6 [2, 3, 7, 79] ⟨p2, p3, p7, p79, trivial⟩ (by decide +kernel)
theorem p3463 : Nat.Prime 3463 := luc 3463 3 [2, 3, 577] ⟨p2, p3, p577, trivial⟩ (by decide +kernel)
theorem p3467 : Nat.Prime 3467 := luc 3467 2 [2, 1733] ⟨p2, p1733, trivial⟩ (by decide +kernel)
theorem p3539 : Nat.Prime 3539 := luc 3539 2 [2, 29, 61] ⟨p2, p29, p61, trivial⟩ (by decide +kernel)
theorem p3541 : Nat.Prime 3541 := luc 3541 7 [2, 2, 3, 5, 59] ⟨p2, p2, p3, p5, p59, trivial⟩ (by decide +kernel)
theorem p3557 : Nat.Prime 3557 := luc 3557 2 [2, 2, 7, 127] ⟨p2, p2, p7, p127, trivial⟩ (by decide +kernel)
theorem p3571 : Nat.Prime 3571 := luc 3571 2 [2, 3, 5, 7, 17] ⟨p2, p3, p5, p7, p17, trivial⟩ (by decide +kernel)
theorem p3631 : Nat.Prime 3631 := luc 3631 15 [2, 3, 5, 11, 11] ⟨p2, p3, p5, p11, p11, trivial⟩ (by decide +kernel)
theorem p3637 : Nat.Prime 3637 := luc 3637 2 [2, 2, 3, 3, 101] ⟨p2, p2, p3, p3, p101, trivial⟩ (by decide +kernel)
theorem p3671 : Nat.Prime 3671 := luc 3671 13 [2, 5, 367] ⟨p2, p5, p367, trivial⟩ (by decide +kernel)
theorem p3739 : Nat.Prime 3739 := luc 3739 7 [2, 3, 7, 89] ⟨p2, p3, p7, p89, trivial⟩ (by decide +kernel)
theorem p3769 : Nat.Prime 3769 := luc 3769 7 [2, 2, 2, 3, 157] ⟨p2, p2, p2, p3, p157, trivial⟩ (by decide +kernel)
theorem p3793 : Nat.Prime 3793 := luc 3793 5 [2, 2, 2, 2, 3, 79] ⟨p2, p2, p2, p2, p3, p79, trivial⟩ (by decide +kernel)
theorem p3803 : Nat.Prime 3803 := luc 3803 2 [2, 1901] ⟨p2, p1901, trivial⟩ (by decide +kernel)
theorem p3823 : Nat.Prime 3823 := luc 3823 3 [2, 3, 7, 7, 13] ⟨p2, p3, p7, p7, p13, trivial⟩ (by decide +kernel)
theorem p3853 : Nat.Prime 3853 := luc 3853 2 [2, 2, 3, 3, 107] ⟨p2, p2, p3, p3, p107, trivial⟩ (by decide +kernel)
theorem p3877 : Nat.Prime 3877 := luc 3877 2 [2, 2, 3, 17, 19] ⟨p2, p2, p3, p17, p19, trivial⟩ (by decide +kernel)
theorem p3881 : Nat.Prime 3881 := luc 3881 13 [2, 2, 2, 5, 97] ⟨p2, p2, p2, p5, p97, trivial⟩ (by decide +kernel)
theorem p3919 : Nat.Prime 3919 := luc 3919 3 [2, 3, 653] ⟨p2, p3, p653, trivial⟩ (by decide +kernel)
theorem p3943 : Nat.Prime 3943 := luc 3943 3 [2, 3, 3, 3, 73] ⟨p2, p3, p3, p3, p73, trivial⟩ (by decide +kernel)
theorem p4013 : Nat.Prime 4013 := luc 4013 2 [2, 2, 17, 59] ⟨p2, p2, p17, p59, trivial⟩ (by decide +kernel)
theorem p4019 : Nat.Prime 4019 := luc 4019 2 [2, 7, 7, 41] ⟨p2, p7, p7, p41, trivial⟩ (by decide +kernel)
theorem p4027 : Nat.Prime 4027 := luc 4027 3 [2, 3, 11, 61] ⟨p2, p3, p11, p61, trivial⟩ (by decide +kernel)
theorem p4139 : Nat.Prime 4139 := luc 4139 2 [2, 2069] ⟨p2, p2069, trivial⟩ (by decide +kernel)
theorem p4153 : Nat.Prime 4153 := luc 4153 5 [2, 2, 2, 3, 173] ⟨p2, p2, p2, p3, p173, trivial⟩ (by decide +kernel)
theorem p4217 : Nat.Prime 4217 := luc 4217 3 [2, 2, 2, 17, 31] ⟨p2, p2, p2, p17, p31, trivial⟩ (by decide +kernel)
theorem p4219 : Nat.Prime 4219 := luc 4219 2 [2, 3, 19, 37] ⟨p2, p3, p19, p37, trivial⟩ (by decide +kernel)
theorem p4297 : Nat.Prime 4297 := luc 4297 5 [2, 2, 2, 3, 179] ⟨p2, p2, p2, p3, p179, trivial⟩ (by decide +kernel)
theorem p4349 : Nat.Prime 4349 := luc 4349 2 [2, 2, 1087] ⟨p2, p2, p1087, trivial⟩ (by decide +kernel)
theorem p4373 : Nat.Prime 4373 := luc 4373 2 [2, 2, 1093] ⟨p2, p2, p1093, trivial⟩ (by decide +kernel)
theorem p4421 : Nat.Prime 4421 := luc 4421 3 [2, 2, 5, 13, 17] ⟨p2, p2, p5, p13, p17, trivial⟩ (by decide +kernel)
theorem p4423 : Nat.Prime 4423 := luc 4423 3 [2, 3, 11, 67] ⟨p2, p3, p11, p67, trivial⟩ (by decide +kernel)
theorem p4519 : Nat.Prime 4519 := luc 4519 3 [2, 3, 3, 251] ⟨p2, p3, p3, p251, trivial⟩ (by decide +kernel)
theorem p4547 : Nat.Prime 4547 := luc 4547 2 [2, 2273] ⟨p2, p2273, trivial⟩ (by decide +kernel)
theorem p4643 : Nat.Prime 4643 := luc 4643 5 [2, 11, 211] ⟨p2, p11, p211, trivial⟩ (by decide +kernel)
theorem p4651 : Nat.Prime 4651 := luc 4651 3 [2, 3, 5, 5, 31] ⟨p2, p3, p5, p5, p31, trivial⟩ (by decide +kernel)
theorem p4679 : Nat.Prime 4679 := luc 4679 11 [2, 2339] ⟨p2, p2339, trivial⟩ (by decide +kernel)
theorem p4723 : Nat.Prime 4723 := luc 4723 2 [2, 3, 787] ⟨p2, p3, p787, trivial⟩ (by decide +kernel)
theorem p4751 : Nat.Prime 4751 := luc 4751 19 [2, 5, 5, 5, 19] ⟨p2, p5, p5, p5, p19, trivial⟩ (by decide +kernel)
theorem p4793 : Nat.Prime 4793 := luc 4793 3 [2, 2, 2, 599] ⟨p2, p2, p2, p599, trivial⟩ (by decide +kernel)
theorem p4831 : Nat.Prime 4831 := luc 4831 3 [2, 3, 5, 7, 23] ⟨p2, p3, p5, p7, p23, trivial⟩ (by decide +kernel)
theorem p4919 : Nat.Prime 4919 := luc 4919 13 [2, 2459] ⟨p2, p2459, trivial⟩ (by decide +kernel)
theorem p4967 : Nat.Prime 4967 := luc 4967 5 [2, 13, 191] ⟨p2, p13, p191, trivial⟩ (by decide +kernel)
theorem p4993 : Nat.Prime 4993 := luc 4993 5 [2, 2, 2, 2, 2, 2, 2, 3, 13] ⟨p2, p2, p2, p2, p2, p2, p2, p3, p13, trivial⟩ (by decide +kernel)
theorem p5113 : Nat.Prime 5113 := luc 5113 19 [2, 2, 2, 3, 3, 71] ⟨p2, p2, p2, p3, p3, p71, trivial⟩ (by decide +kernel)
theorem p5153 : Nat.Prime 5153 := luc 5153 5 [2, 2, 2, 2, 2, 7, 23] ⟨p2, p2, p2, p2, p2, p7, p23, trivial⟩ (by decide +kernel)
theorem p5171 : Nat.Prime 5171 := luc 5171 2 [2, 5, 11, 47] ⟨p2, p5, p11, p47, trivial⟩ (by decide +kernel)
theorem p5179 : Nat.Prime 5179 := luc 5179 2 [2, 3, 863] ⟨p2, p3, p863, trivial⟩ (by decide +kernel)
theorem p5231 : Nat.Prime 5231 := luc 5231 7 [2, 5, 523] ⟨p2, p5, p523, trivial⟩ (by decide +kernel)
theorem p5273 : Nat.Prime 5273 := luc 5273 3 [2, 2, 2, 659] ⟨p2, p2, p2, p659, trivial⟩ (by decide +kernel)
theorem p5303 : Nat.Prime 5303 := luc 5303 5 [2, 11, 241] ⟨p2, p11, p241, trivial⟩ (by decide +kernel)
theorem p5309 : Nat.Prime 5309 := luc 5309 2 [2, 2, 1327] ⟨p2, p2, p1327, trivial⟩ (by decide +kernel)
theorem p5333 : Nat.Prime 5333 := luc 5333 2 [2, 2, 31, 43] ⟨p2, p2, p31, p43, trivial⟩ (by decide +kernel)
theorem p5347 : Nat.Prime 5347 := luc 5347 3 [2, 3, 3, 3, 3, 3, 11] ⟨p2, p3, p3, p3, p3, p3, p11, trivial⟩ (by decide +kernel)
theorem p5419 : Nat.Prime 5419 := luc 5419 3 [2, 3, 3, 7, 43] ⟨p2, p3, p3, p7, p43, trivial⟩ (by decide +kernel)
theorem p5623 : Nat.Prime 5623 := luc 5623 5 [2, 3, 937] ⟨p2, p3, p937, trivial⟩ (by decide +kernel)
theorem p5653 : Nat.Prime 5653 := luc 5653 5 [2, 2, 3, 3, 157] ⟨p2, p2, p3, p3, p157, trivial⟩ (by decide +kernel)
theorem p5741 : Nat.Prime 5741 := luc 5741 2 [2, 2, 5, 7, 41] ⟨p2, p2, p5, p7, p41, trivial⟩ (by decide +kernel)
theorem p5827 : Nat.Prime 5827 := luc 5827 2 [2, 3, 971] ⟨p2, p3, p971, trivial⟩ (by decide +kernel)
theorem p5881 : Nat.Prime 5881 := luc 5881 31 [2, 2, 2, 3, 5, 7, 7] ⟨p2, p2, p2, p3, p5, p7, p7, trivial⟩ (by decide +kernel)
theorem p5897 : Nat.Prime 5897 := luc 5897 3 [2, 2, 2, 11, 67] ⟨p2, p2, p2, p11, p67, trivial⟩ (by decide +kernel)
theorem p5987 : Nat.Prime 5987 := luc 5987 2 [2, 41, 73] ⟨p2, p41, p73, trivial⟩ (by decide +kernel)
theorem p6043 : Nat.Prime 6043 := luc 6043 5 [2, 3, 19, 53] ⟨p2, p3, p19, p53, trivial⟩ (by decide +kernel)
theorem p6053 : Nat.Prime 6053 := luc 6053 2 [2, 2, 17, 89] ⟨p2, p2, p17, p89, trivial⟩ (by decide +kernel)
theorem p6131 : Nat.Prime 6131 := luc 6131 2 [2, 5, 613] ⟨p2, p5, p613, trivial⟩ (by decide +kernel)
theorem p6133 : Nat.Prime 6133 := luc 6133 5 [2, 2, 3, 7, 73] ⟨p2, p2, p3, p7, p73, trivial⟩ (by decide +kernel)
theorem p6151 : Nat.Prime 6151 := luc 6151 3 [2, 3, 5, 5, 41] ⟨p2, p3, p5, p5, p41, trivial⟩ (by decide +kernel)
theorem p6247 : Nat.Prime 6247 := luc 6247 5 [2, 3, 3, 347] ⟨p2, p3, p3, p347, trivial⟩ (by decide +kernel)
theorem p6263 : Nat.Prime 6263 := luc 6263 5 [2, 31, 101] ⟨p2, p31, p101, trivial⟩ (by decide +kernel)
theorem p6269 : Nat.Prime 6269 := luc 6269 2 [2, 2, 1567] ⟨p2, p2, p1567, trivial⟩ (by decide +kernel)
theorem p6277 : Nat.Prime 6277 := luc 6277 2 [2, 2, 3, 523] ⟨p2, p2, p3, p523, trivial⟩ (by decide +kernel)
theorem p6287 : Nat.Prime 6287 := luc 6287 7 [2, 7, 449] ⟨p2, p7, p449, trivial⟩ (by decide +kernel)
theorem p6449 : Nat.Prime 6449 := luc 6449 3 [2, 2, 2, 2, 13, 31] ⟨p2, p2, p2, p2, p13, p31, trivial⟩ (by decide +kernel)
theorem p6451 : Nat.Prime 6451 := luc 6451 3 [2, 3, 5, 5, 43] ⟨p2, p3, p5, p5, p43, trivial⟩ (by decide +kernel)
theorem p6473 : Nat.Prime 6473 := luc 6473 3 [2, 2, 2, 809] ⟨p2, p2, p2, p809, trivial⟩ (by decide +kernel)
theorem p6577 : Nat.Prime 6577 := luc 6577 5 [2, 2, 2, 2, 3, 137] ⟨p2, p2, p2, p2, p3, p137, trivial⟩ (by decide +kernel)
theorem p6701 : Nat.Prime 6701 := luc 6701 2 [2, 2, 5, 5, 67] ⟨p2, p2, p5, p5, p67, trivial⟩ (by decide +kernel)
theorem p6733 : Nat.Prime 6733 := luc 6733 2 [2, 2, 3, 3, 11, 17] ⟨p2, p2, p3, p3, p11, p17, trivial⟩ (by decide +kernel)
theorem p6761 : Nat.Prime 6761 := luc 6761 3 [2, 2, 2, 5, 13, 13] ⟨p2, p2, p2, p5, p13, p13, trivial⟩ (by decide +kernel)
theorem p6763 : Nat.Prime 6763 := luc 6763 2 [2, 3, 7, 7, 23] ⟨p2, p3, p7, p7, p23, trivial⟩ (by decide +kernel)
theorem p6829 : Nat.Prime 6829 := luc 6829 2 [2, 2, 3, 569] ⟨p2, p2, p3, p569, trivial⟩ (by decide +kernel)
theorem p6841 : Nat.Prime 6841 := luc 6841 22 [2, 2, 2, 3, 3, 5, 19] ⟨p2, p2, p2, p3, p3, p5, p19, trivial⟩ (by decide +kernel)
theorem p6991 : Nat.Prime 6991 := luc 6991 6 [2, 3, 5, 233] ⟨p2, p3, p5, p233, trivial⟩ (by decide +kernel)
theorem p7043 : Nat.Prime 7043 := luc 7043 2 [2, 7, 503] ⟨p2, p7, p503, trivial⟩ (by decide +kernel)
theorem p7057 : Nat.Prime 7057 := luc 7057 5 [2, 2, 2, 2, 3, 3, 7, 7] ⟨p2, p2, p2, p2, p3, p3, p7, p7, trivial⟩ (by decide +kernel)
theorem p7109 : Nat.Prime 7109 := luc 7109 2 [2, 2, 1777] ⟨p2, p2, p1777, trivial⟩ (by decide +kernel)
theorem p7159 : Nat.Prime 7159 := luc 7159 3 [2, 3, 1193] ⟨p2, p3, p1193, trivial⟩ (by decide +kernel)
theorem p7229 : Nat.Prime 7229 := luc 7229 2 [2, 2, 13, 139] ⟨p2, p2, p13, p139, trivial⟩ (by decide +kernel)
theorem p7243 : Nat.Prime 7243 := luc 7243 2 [2, 3, 17, 71] ⟨p2, p3, p17, p71, trivial⟩ (by decide +kernel)
theorem p7321 : Nat.Prime 7321 := luc 7321 7 [2, 2, 2, 3, 5, 61] ⟨p2, p2, p2, p3, p5, p61, trivial⟩ (by decide +kernel)
theorem p7517 : Nat.Prime 7517 := luc 7517 2 [2, 2, 1879] ⟨p2, p2, p1879, trivial⟩ (by decide +kernel)
theorem p7649 : Nat.Prime 7649 := luc 7649 3 [2, 2, 2, 2, 2, 239] ⟨p2, p2, p2, p2, p2, p239, trivial⟩ (by decide +kernel)
theorem p7757 : Nat.Prime 7757 := luc 7757 2 [2, 2, 7, 277] ⟨p2, p2, p7, p277, trivial⟩ (by decide +kernel)
theorem p7817 : Nat.Prime 7817 := luc 7817 3 [2, 2, 2, 977] ⟨p2, p2, p2, p977, trivial⟩ (by decide +kernel)
theorem p7829 : Nat.Prime 7829 := luc 7829 2 [2, 2, 19, 103] ⟨p2, p2, p19, p103, trivial⟩ (by decide +kernel)
theorem p7841 : Nat.Prime 7841 := luc 7841 12 [2, 2, 2, 2, 2, 5, 7, 7] ⟨p2, p2, p2, p2, p2, p5, p7, p7, trivial⟩ (by decide +kernel)
theorem p7993 : Nat.Prime 7993 := luc 7993 5 [2, 2, 2, 3, 3, 3, 37] ⟨p2, p2, p2, p3, p3, p3, p37, trivial⟩ (by decide +kernel)
theorem p8039 : Nat.Prime 8039 := luc 8039 11 [2, 4019] ⟨p2, p4019, trivial⟩ (by decide +kernel)
theorem p8171 : Nat.Prime 8171 := luc 8171 2 [2, 5, 19, 43] ⟨p2, p5, p19, p43, trivial⟩ (by decide +kernel)
theorem p8287 : Nat.Prime 8287 := luc 8287 3 [2, 3, 1381] ⟨p2, p3, p1381, trivial⟩ (by decide +kernel)
theorem p8467 : Nat.Prime 8467 := luc 8467 2 [2, 3, 17, 83] ⟨p2, p3, p17, p83, trivial⟩ (by decide +kernel)
theorem p8537 : Nat.Prime 8537 := luc 8537 3 [2, 2, 2, 11, 97] ⟨p2, p2, p2, p11, p97, trivial⟩ (by decide +kernel)
theorem p8641 : Nat.Prime 8641 := luc 8641 17 [2, 2, 2, 2, 2, 2, 3, 3, 3, 5] ⟨p2, p2, p2, p2, p2, p2, p3, p3, p3, p5, trivial⟩ (by decide +kernel)
theorem p8663 : Nat.Prime 8663 := luc 8663 5 [2, 61, 71] ⟨p2, p61, p71, trivial⟩ (by decide +kernel)
theorem p8741 : Nat.Prime 8741 := luc 8741 2 [2, 2, 5, 19, 23] ⟨p2, p2, p5, p19, p23, trivial⟩ (by decide +kernel)
theorem p8747 : Nat.Prime 8747 := luc 8747 2 [2, 4373] ⟨p2, p4373, trivial⟩ (by decide +kernel)
theorem p8779 : Nat.Prime 8779 := luc 8779 11 [2, 3, 7, 11, 19] ⟨p2, p3, p7, p11, p19, trivial⟩ (by decide +kernel)
theorem p9221 : Nat.Prime 9221 := luc 9221 2 [2, 2, 5, 461] ⟨p2, p2, p5, p461, trivial⟩ (by decide +kernel)
theorem p9293 : Nat.Prime 9293 := luc 9293 2 [2, 2, 23, 101] ⟨p2, p2, p23, p101, trivial⟩ (by decide +kernel)
theorem p9319 : Nat.Prime 9319 := luc 9319 3 [2, 3, 1553] ⟨p2, p3, p1553, trivial⟩ (by decide +kernel)
theorem p9479 : Nat.Prime 9479 := luc 9479 7 [2, 7, 677] ⟨p2, p7, p677, trivial⟩ (by decide +kernel)
theorem p9539 : Nat.Prime 9539 := luc 9539 2 [2, 19, 251] ⟨p2, p19, p251, trivial⟩ (by decide +kernel)
theorem p9661 : Nat.Prime 9661 := luc 9661 2 [2, 2, 3, 5, 7, 23] ⟨p2, p2, p3, p5, p7, p23, trivial⟩ (by decide +kernel)
theorem p9787 : Nat.Prime 9787 := luc 9787 3 [2, 3, 7, 233] ⟨p2, p3, p7, p233, trivial⟩ (by decide +kernel)
theorem p9811 : Nat.Prime 9811 := luc 9811 3 [2, 3, 3, 5, 109] ⟨p2, p3, p3, p5, p109, trivial⟩ (by decide +kernel)
theorem p9839 : Nat.Prime 9839 := luc 9839 7 [2, 4919] ⟨p2, p4919, trivial⟩ (by decide +kernel)
theorem p9871 : Nat.Prime 9871 := luc 9871 3 [2, 3, 5, 7, 47] ⟨p2, p3, p5, p7, p47, trivial⟩ (by decide +kernel)
theorem p10067 : Nat.Prime 10067 := luc 10067 2 [2, 7, 719] ⟨p2, p7, p719, trivial⟩ (by decide +kernel)
theorem p10099 : Nat.Prime 10099 := luc 10099 2 [2, 3, 3, 3, 11, 17] ⟨p2, p3, p3, p3, p11, p17, trivial⟩ (by decide +kernel)
theorem p10271 : Nat.Prime 10271 := luc 10271 7 [2, 5, 13, 79] ⟨p2, p5, p13, p79, trivial⟩ (by decide +kernel)
theorem p10303 : Nat.Prime 10303 := luc 10303 3 [2, 3, 17, 101] ⟨p2, p3, p17, p101, trivial⟩ (by decide +kernel)
theorem p10501 : Nat.Prime 10501 := luc 10501 2 [2, 2, 3, 5, 5, 5, 7] ⟨p2, p2, p3, p5, p5, p5, p7, trivial⟩ (by decide +kernel)
theorem p10613 : Nat.Prime 10613 := luc 10613 2 [2, 2, 7, 379] ⟨p2, p2, p7, p379, trivial⟩ (by decide +kernel)
theorem p10627 : Nat.Prime 10627 := luc 10627 5 [2, 3, 7, 11, 23] ⟨p2, p3, p7, p11, p23, trivial⟩ (by decide +kernel)
theorem p10733 : Nat.Prime 10733 := luc 10733 2 [2, 2, 2683] ⟨p2, p2, p2683, trivial⟩ (by decide +kernel)
theorem p10771 : Nat.Prime 10771 := luc 10771 3 [2, 3, 5, 359] ⟨p2, p3, p5, p359, trivial⟩ (by decide +kernel)
theorem p10781 : Nat.Prime 10781 := luc 10781 10 [2, 2, 5, 7, 7, 11] ⟨p2, p2, p5, p7, p7, p11, trivial⟩ (by decide +kernel)
theorem p10837 : Nat.Prime 10837 := luc 10837 2 [2, 2, 3, 3, 7, 43] ⟨p2, p2, p3, p3, p7, p43, trivial⟩ (by decide +kernel)
theorem p10937 : Nat.Prime 10937 := luc 10937 3 [2, 2, 2, 1367] ⟨p2, p2, p2, p1367, trivial⟩ (by decide +kernel)
theorem p11027 : Nat.Prime 11027 := luc 11027 2 [2, 37, 149] ⟨p2, p37, p149, trivial⟩ (by decide +kernel)
theorem p11087 : Nat.Prime 11087 := luc 11087 5 [2, 23, 241] ⟨p2, p23, p241, trivial⟩ (by decide +kernel)
theorem p11257 : Nat.Prime 11257 := luc 11257 10 [2, 2, 2, 3, 7, 67] ⟨p2, p2, p2, p3, p7, p67, trivial⟩ (by decide +kernel)
theorem p11491 : Nat.Prime 11491 := luc 11491 3 [2, 3, 5, 383] ⟨p2, p3, p5, p383, trivial⟩ (by decide +kernel)
theorem p11519 : Nat.Prime 11519 := luc 11519 7 [2, 13, 443] ⟨p2, p13, p443, trivial⟩ (by decide +kernel)
theorem p11689 : Nat.Prime 11689 := luc 11689 7 [2, 2, 2, 3, 487] ⟨p2, p2, p2, p3, p487, trivial⟩ (by decide +kernel)
theorem p11719 : Nat.Prime 11719 := luc 11719 6 [2, 3, 3, 3, 7, 31] ⟨p2, p3, p3, p3, p7, p31, trivial⟩ (by decide +kernel)
theorem p11863 : Nat.Prime 11863 := luc 11863 3 [2, 3, 3, 659] ⟨p2, p3, p3, p659, trivial⟩ (by decide +kernel)
theorem p11927 : Nat.Prime 11927 := luc 11927 5 [2, 67, 89] ⟨p2, p67, p89, trivial⟩ (by decide +kernel)
theorem p11933 : Nat.Prime 11933 := luc 11933 2 [2, 2, 19, 157] ⟨p2, p2, p19, p157, trivial⟩ (by decide +kernel)
theorem p12073 : Nat.Prime 12073 := luc 12073 7 [2, 2, 2, 3, 503] ⟨p2, p2, p2, p3, p503, trivial⟩ (by decide +kernel)
theorem p12107 : Nat.Prime 12107 := luc 12107 2 [2, 6053] ⟨p2, p6053, trivial⟩ (by decide +kernel)
theorem p12163 : Nat.Prime 12163 := luc 12163 5 [2, 3, 2027] ⟨p2, p3, p2027, trivial⟩ (by decide +kernel)
theorem p12601 : Nat.Prime 12601 := luc 12601 11 [2, 2, 2, 3, 3, 5, 5, 7] ⟨p2, p2, p2, p3, p3, p5, p5, p7, trivial⟩ (by decide +kernel)
theorem p12889 : Nat.Prime 12889 := luc 12889 13 [2, 2, 2, 3, 3, 179] ⟨p2, p2, p2, p3, p3, p179, trivial⟩ (by decide +kernel)
theorem p12899 : Nat.Prime 12899 := luc 12899 2 [2, 6449] ⟨p2, p6449, trivial⟩ (by decide +kernel)
theorem p13093 : Nat.Prime 13093 := luc 13093 6 [2, 2, 3, 1091] ⟨p2, p2, p3, p1091, trivial⟩ (by decide +kernel)
theorem p13151 : Nat.Prime 13151 := luc 13151 13 [2, 5, 5, 263] ⟨p2, p5, p5, p263, trivial⟩ (by decide +kernel)
theorem p13451 : Nat.Prime 13451 := luc 13451 2 [2, 5, 5, 269] ⟨p2, p5, p5, p269, trivial⟩ (by decide +kernel)
theorem p13457 : Nat.Prime 13457 := luc 13457 3 [2, 2, 2, 2, 29, 29] ⟨p2, p2, p2, p2, p29, p29, trivial⟩ (by decide +kernel)
theorem p13553 : Nat.Prime 13553 := luc 13553 3 [2, 2, 2, 2, 7, 11, 11] ⟨p2, p2, p2, p2, p7, p11, p11, trivial⟩ (by decide +kernel)
theorem p13591 : Nat.Prime 13591 := luc 13591 3 [2, 3, 3, 5, 151] ⟨p2, p3, p3, p5, p151, trivial⟩ (by decide +kernel)
theorem p13669 : Nat.Prime 13669 := luc 13669 6 [2, 2, 3, 17, 67] ⟨p2, p2, p3, p17, p67, trivial⟩ (by decide +kernel)
theorem p13691 : Nat.Prime 13691 := luc 13691 2 [2, 5, 37, 37] ⟨p2, p5, p37, p37, trivial⟩ (by decide +kernel)
theorem p13697 : Nat.Prime 13697 := luc 13697 3 [2, 2, 2, 2, 2, 2, 2, 107] ⟨p2, p2, p2, p2, p2, p2, p2, p107, trivial⟩ (by decide +kernel)
theorem p13721 : Nat.Prime 13721 := luc 13721 3 [2, 2, 2, 5, 7, 7, 7] ⟨p2, p2, p2, p5, p7, p7, p7, trivial⟩ (by decide +kernel)
theorem p13729 : Nat.Prime 13729 := luc 13729 23 [2, 2, 2, 2, 2, 3, 11, 13] ⟨p2, p2, p2, p2, p2, p3, p11, p13, trivial⟩ (by decide +kernel)
theorem p14177 : Nat.Prime 14177 := luc 14177 3 [2, 2, 2, 2, 2, 443] ⟨p2, p2, p2, p2, p2, p443, trivial⟩ (by decide +kernel)
theorem p14221 : Nat.Prime 14221 := luc 14221 2 [2, 2, 3, 3, 5, 79] ⟨p2, p2, p3, p3, p5, p79, trivial⟩ (by decide +kernel)
theorem p14407 : Nat.Prime 14407 := luc 14407 19 [2, 3, 7, 7, 7, 7] ⟨p2, p3, p7, p7, p7, p7, trivial⟩ (by decide +kernel)
theorem p14419 : Nat.Prime 14419 := luc 14419 2 [2, 3, 3, 3, 3, 89] ⟨p2, p3, p3, p3, p3, p89, trivial⟩ (by decide +kernel)
theorem p14503 : Nat.Prime 14503 := luc 14503 3 [2, 3, 2417] ⟨p2, p3, p2417, trivial⟩ (by decide +kernel)
theorem p14813 : Nat.Prime 14813 := luc 14813 2 [2, 2, 7, 23, 23] ⟨p2, p2, p7, p23, p23, trivial⟩ (by decide +kernel)
theorem p14957 : Nat.Prime 14957 := luc 14957 2 [2, 2, 3739] ⟨p2, p2, p3739, trivial⟩ (by decide +kernel)
theorem p15173 : Nat.Prime 15173 := luc 15173 2 [2, 2, 3793] ⟨p2, p2, p3793, trivial⟩ (by decide +kernel)
theorem p15241 : Nat.Prime 15241 := luc 15241 11 [2, 2, 2, 3, 5, 127] ⟨p2, p2, p2, p3, p5, p127, trivial⟩ (by decide +kernel)
theorem p15269 : Nat.Prime 15269 := luc 15269 2 [2, 2, 11, 347] ⟨p2, p2, p11, p347, trivial⟩ (by decide +kernel)
theorem p15299 : Nat.Prime 15299 := luc 15299 2 [2, 7649] ⟨p2, p7649, trivial⟩ (by decide +kernel)
theorem p15413 : Nat.Prime 15413 := luc 15413 2 [2, 2, 3853] ⟨p2, p2, p3853, trivial⟩ (by decide +kernel)
theorem p15497 : Nat.Prime 15497 := luc 15497 3 [2, 2, 2, 13, 149] ⟨p2, p2, p2, p13, p149, trivial⟩ (by decide +kernel)
theorem p15683 : Nat.Prime 15683 := luc 15683 2 [2, 7841] ⟨p2, p7841, trivial⟩ (by decide +kernel)
theorem p15749 : Nat.Prime 15749 := luc 15749 2 [2, 2, 31, 127] ⟨p2, p2, p31, p127, trivial⟩ (by decide +kernel)
theorem p15881 : Nat.Prime 15881 := luc 15881 3 [2, 2, 2, 5, 397] ⟨p2, p2, p2, p5, p397, trivial⟩ (by decide +kernel)
theorem p15887 : Nat.Prime 15887 := luc 15887 5 [2, 13, 13, 47] ⟨p2, p13, p13, p47, trivial⟩ (by decide +kernel)
theorem p16361 : Nat.Prime 16361 := luc 16361 3 [2, 2, 2, 5, 409] ⟨p2, p2, p2, p5, p409, trivial⟩ (by decide +kernel)
theorem p16381 : Nat.Prime 16381 := luc 16381 2 [2, 2, 3, 3, 5, 7, 13] ⟨p2, p2, p3, p3, p5, p7, p13, trivial⟩ (by decide +kernel)
theorem p16421 : Nat.Prime 16421 := luc 16421 2 [2, 2, 5, 821] ⟨p2, p2, p5, p821, trivial⟩ (by decide +kernel)
theorem p16823 : Nat.Prime 16823 := luc 16823 5 [2, 13, 647] ⟨p2, p13, p647, trivial⟩ (by decide +kernel)
theorem p17207 : Nat.Prime 17207 := luc 17207 5 [2, 7, 1229] ⟨p2, p7, p1229, trivial⟩ (by decide +kernel)
theorem p17231 : Nat.Prime 17231 := luc 17231 13 [2, 5, 1723] ⟨p2, p5, p1723, trivial⟩ (by decide +kernel)
theorem p17291 : Nat.Prime 17291 := luc 17291 6 [2, 5, 7, 13, 19] ⟨p2, p5, p7, p13, p19, trivial⟩ (by decide +kernel)
theorem p17489 : Nat.Prime 17489 := luc 17489 3 [2, 2, 2, 2, 1093] ⟨p2, p2, p2, p2, p1093, trivial⟩ (by decide +kernel)
theorem p17491 : Nat.Prime 17491 := luc 17491 3 [2, 3, 5, 11, 53] ⟨p2, p3, p5, p11, p53, trivial⟩ (by decide +kernel)
theorem p17891 : Nat.Prime 17891 := luc 17891 2 [2, 5, 1789] ⟨p2, p5, p1789, trivial⟩ (by decide +kernel)
theorem p17987 : Nat.Prime 17987 := luc 17987 5 [2, 17, 23, 23] ⟨p2, p17, p23, p23, trivial⟩ (by decide +kernel)
theorem p18427 : Nat.Prime 18427 := luc 18427 2 [2, 3, 37, 83] ⟨p2, p3, p37, p83, trivial⟩ (by decide +kernel)
theorem p18443 : Nat.Prime 18443 := luc 18443 2 [2, 9221] ⟨p2, p9221, trivial⟩ (by decide +kernel)
theorem p18793 : Nat.Prime 18793 := luc 18793 5 [2, 2, 2, 3, 3, 3, 3, 29] ⟨p2, p2, p2, p3, p3, p3, p3, p29, trivial⟩ (by decide +kernel)
theorem p18869 : Nat.Prime 18869 := luc 18869 2 [2, 2, 53, 89] ⟨p2, p2, p53, p89, trivial⟩ (by decide +kernel)
theorem p18959 : Nat.Prime 18959 := luc 18959 13 [2, 9479] ⟨p2, p9479, trivial⟩ (by decide +kernel)
theorem p19009 : Nat.Prime 19009 := luc 19009 23 [2, 2, 2, 2, 2, 2, 3, 3, 3, 11] ⟨p2, p2, p2, p2, p2, p2, p3, p3, p3, p11, trivial⟩ (by decide +kernel)
theorem p19081 : Nat.Prime 19081 := luc 19081 17 [2, 2, 2, 3, 3, 5, 53] ⟨p2, p2, p2, p3, p3, p5, p53, trivial⟩ (by decide +kernel)
theorem p20029 : Nat.Prime 20029 := luc 20029 2 [2, 2, 3, 1669] ⟨p2, p2, p3, p1669, trivial⟩ (by decide +kernel)
theorem p20051 : Nat.Prime 20051 := luc 20051 2 [2, 5, 5, 401] ⟨p2, p5, p5, p401, trivial⟩ (by decide +kernel)
theorem p20129 : Nat.Prime 20129 := luc 20129 3 [2, 2, 2, 2, 2, 17, 37] ⟨p2, p2, p2, p2, p2, p17, p37, trivial⟩ (by decide +kernel)
theorem p20407 : Nat.Prime 20407 := luc 20407 5 [2, 3, 19, 179] ⟨p2, p3, p19, p179, trivial⟩ (by decide +kernel)
theorem p21089 : Nat.Prime 21089 := luc 21089 3 [2, 2, 2, 2, 2, 659] ⟨p2, p2, p2, p2, p2, p659, trivial⟩ (by decide +kernel)
theorem p21319 : Nat.Prime 21319 := luc 21319 14 [2, 3, 11, 17, 19] ⟨p2, p3, p11, p17, p19, trivial⟩ (by decide +kernel)
theorem p21563 : Nat.Prime 21563 := luc 21563 2 [2, 10781] ⟨p2, p10781, trivial⟩ (by decide +kernel)
theorem p21589 : Nat.Prime 21589 := luc 21589 2 [2, 2, 3, 7, 257] ⟨p2, p2, p3, p7, p257, trivial⟩ (by decide +kernel)
theorem p21893 : Nat.Prime 21893 := luc 21893 2 [2, 2, 13, 421] ⟨p2, p2, p13, p421, trivial⟩ (by decide +kernel)
theorem p21997 : Nat.Prime 21997 := luc 21997 7 [2, 2, 3, 3, 13, 47] ⟨p2, p2, p3, p3, p13, p47, trivial⟩ (by decide +kernel)
theorem p22091 : Nat.Prime 22091 := luc 22091 2 [2, 5, 47, 47] ⟨p2, p5, p47, p47, trivial⟩ (by decide +kernel)
theorem p22291 : Nat.Prime 22291 := luc 22291 3 [2, 3, 5, 743] ⟨p2, p3, p5, p743, trivial⟩ (by decide +kernel)
theorem p22697 : Nat.Prime 22697 := luc 22697 3 [2, 2, 2, 2837] ⟨p2, p2, p2, p2837, trivial⟩ (by decide +kernel)
theorem p23677 : Nat.Prime 23677 := luc 23677 5 [2, 2, 3, 1973] ⟨p2, p2, p3, p1973, trivial⟩ (by decide +kernel)
theorem p23857 : Nat.Prime 23857 := luc 23857 5 [2, 2, 2, 2, 3, 7, 71] ⟨p2, p2, p2, p2, p3, p7, p71, trivial⟩ (by decide +kernel)
theorem p23929 : Nat.Prime 23929 := luc 23929 7 [2, 2, 2, 3, 997] ⟨p2, p2, p2, p3, p997, trivial⟩ (by decide +kernel)
theorem p24091 : Nat.Prime 24091 := luc 24091 7 [2, 3, 5, 11, 73] ⟨p2, p3, p5, p11, p73, trivial⟩ (by decide +kernel)
theorem p25037 : Nat.Prime 25037 := luc 25037 2 [2, 2, 11, 569] ⟨p2, p2, p11, p569, trivial⟩ (by decide +kernel)
theorem p25391 : Nat.Prime 25391 := luc 25391 7 [2, 5, 2539] ⟨p2, p5, p2539, trivial⟩ (by decide +kernel)
theorem p25471 : Nat.Prime 25471 := luc 25471 6 [2, 3, 3, 5, 283] ⟨p2, p3, p3, p5, p283, trivial⟩ (by decide +kernel)
theorem p25799 : Nat.Prime 25799 := luc 25799 7 [2, 12899] ⟨p2, p12899, trivial⟩ (by decide +kernel)
theorem p25939 : Nat.Prime 25939 := luc 25939 3 [2, 3, 3, 11, 131] ⟨p2, p3, p3, p11, p131, trivial⟩ (by decide +kernel)
theorem p26309 : Nat.Prime 26309 := luc 26309 2 [2, 2, 6577] ⟨p2, p2, p6577, trivial⟩ (by decide +kernel)
theorem p26317 : Nat.Prime 26317 := luc 26317 6 [2, 2, 3, 3, 17, 43] ⟨p2, p2, p3, p3, p17, p43, trivial⟩ (by decide +kernel)
theorem p26903 : Nat.Prime 26903 := luc 26903 5 [2, 13451] ⟨p2, p13451, trivial⟩ (by decide +kernel)
theorem p27107 : Nat.Prime 27107 := luc 27107 2 [2, 13553] ⟨p2, p13553, trivial⟩ (by decide +kernel)
theorem p27397 : Nat.Prime 27397 := luc 27397 2 [2, 2, 3, 3, 761] ⟨p2, p2, p3, p3, p761, trivial⟩ (by decide +kernel)
theorem p27457 : Nat.Prime 27457 := luc 27457 7 [2, 2, 2, 2, 2, 2, 3, 11, 13] ⟨p2, p2, p2, p2, p2, p2, p3, p11, p13, trivial⟩ (by decide +kernel)
theorem p27541 : Nat.Prime 27541 := luc 27541 19 [2, 2, 3, 3, 3, 3, 5, 17] ⟨p2, p2, p3, p3, p3, p3, p5, p17, trivial⟩ (by decide +kernel)
theorem p27791 : Nat.Prime 27791 := luc 27791 7 [2, 5, 7, 397] ⟨p2, p5, p7, p397, trivial⟩ (by decide +kernel)
theorem p29129 : Nat.Prime 29129 := luc 29129 3 [2, 2, 2, 11, 331] ⟨p2, p2, p2, p11, p331, trivial⟩ (by decide +kernel)
theorem p29297 : Nat.Prime 29297 := luc 29297 3 [2, 2, 2, 2, 1831] ⟨p2, p2, p2, p2, p1831, trivial⟩ (by decide +kernel)
theorem p29581 : Nat.Prime 29581 := luc 29581 10 [2, 2, 3, 5, 17, 29] ⟨p2, p2, p3, p5, p17, p29, trivial⟩ (by decide +kernel)
theorem p29803 : Nat.Prime 29803 := luc 29803 7 [2, 3, 4967] ⟨p2, p3, p4967, trivial⟩ (by decide +kernel)
theorem p30211 : Nat.Prime 30211 := luc 30211 2 [2, 3, 5, 19, 53] ⟨p2, p3, p5, p19, p53, trivial⟩ (by decide +kernel)
theorem p30269 : Nat.Prime 30269 := luc 30269 3 [2, 2, 7, 23, 47] ⟨p2, p2, p7, p23, p47, trivial⟩ (by decide +kernel)
theorem p30713 : Nat.Prime 30713 := luc 30713 3 [2, 2, 2, 11, 349] ⟨p2, p2, p2, p11, p349, trivial⟩ (by decide +kernel)
theorem p31189 : Nat.Prime 31189 := luc 31189 13 [2, 2, 3, 23, 113] ⟨p2, p2, p3, p23, p113, trivial⟩ (by decide +kernel)
theorem p31963 : Nat.Prime 31963 := luc 31963 2 [2, 3, 7, 761] ⟨p2, p3, p7, p761, trivial⟩ (by decide +kernel)
theorem p32143 : Nat.Prime 32143 := luc 32143 6 [2, 3, 11, 487] ⟨p2, p3, p11, p487, trivial⟩ (by decide +kernel)
theorem p32609 : Nat.Prime 32609 := luc 32609 3 [2, 2, 2, 2, 2, 1019] ⟨p2, p2, p2, p2, p2, p1019, trivial⟩ (by decide +kernel)
theorem p32843 : Nat.Prime 32843 := luc 32843 2 [2, 16421] ⟨p2, p16421, trivial⟩ (by decide +kernel)
theorem p33083 : Nat.Prime 33083 := luc 33083 2 [2, 7, 17, 139] ⟨p2, p7, p17, p139, trivial⟩ (by decide +kernel)
theorem p33601 : Nat.Prime 33601 := luc 33601 29 [2, 2, 2, 2, 2, 2, 3, 5, 5, 7] ⟨p2, p2, p2, p2, p2, p2, p3, p5, p5, p7, trivial⟩ (by decide +kernel)
theorem p33739 : Nat.Prime 33739 := luc 33739 2 [2, 3, 5623] ⟨p2, p3, p5623, trivial⟩ (by decide +kernel)
theorem p34403 : Nat.Prime 34403 := luc 34403 2 [2, 103, 167] ⟨p2, p103, p167, trivial⟩ (by decide +kernel)
theorem p34631 : Nat.Prime 34631 := luc 34631 7 [2, 5, 3463] ⟨p2, p5, p3463, trivial⟩ (by decide +kernel)
theorem p35401 : Nat.Prime 35401 := luc 35401 13 [2, 2, 2, 3, 5, 5, 59] ⟨p2, p2, p2, p3, p5, p5, p59, trivial⟩ (by decide +kernel)
theorem p36307 : Nat.Prime 36307 := luc 36307 2 [2, 3, 3, 2017] ⟨p2, p3, p3, p2017, trivial⟩ (by decide +kernel)
theorem p36739 : Nat.Prime 36739 := luc 36739 2 [2, 3, 3, 13, 157] ⟨p2, p3, p3, p13, p157, trivial⟩ (by decide +kernel)
theorem p36887 : Nat.Prime 36887 := luc 36887 5 [2, 18443] ⟨p2, p18443, trivial⟩ (by decide +kernel)
theorem p37691 : Nat.Prime 37691 := luc 37691 6 [2, 5, 3769] ⟨p2, p5, p3769, trivial⟩ (by decide +kernel)
theorem p38197 : Nat.Prime 38197 := luc 38197 2 [2, 2, 3, 3, 1061] ⟨p2, p2, p3, p3, p1061, trivial⟩ (by decide +kernel)
theorem p40177 : Nat.Prime 40177 := luc 40177 10 [2, 2, 2, 2, 3, 3, 3, 3, 31] ⟨p2, p2, p2, p2, p3, p3, p3, p3, p31, trivial⟩ (by decide +kernel)
theorem p40763 : Nat.Prime 40763 := luc 40763 2 [2, 89, 229] ⟨p2, p89, p229, trivial⟩ (by decide +kernel)
theorem p40933 : Nat.Prime 40933 := luc 40933 2 [2, 2, 3, 3, 3, 379] ⟨p2, p2, p3, p3, p3, p379, trivial⟩ (by decide +kernel)
theorem p41263 : Nat.Prime 41263 := luc 41263 5 [2, 3, 13, 23, 23] ⟨p2, p3, p13, p23, p23, trivial⟩ (by decide +kernel)
theorem p41617 : Nat.Prime 41617 := luc 41617 5 [2, 2, 2, 2, 3, 3, 17, 17] ⟨p2, p2, p2, p2, p3, p3, p17, p17, trivial⟩ (by decide +kernel)
theorem p42473 : Nat.Prime 42473 := luc 42473 3 [2, 2, 2, 5309] ⟨p2, p2, p2, p5309, trivial⟩ (by decide +kernel)
theorem p42509 : Nat.Prime 42509 := luc 42509 2 [2, 2, 10627] ⟨p2, p2, p10627, trivial⟩ (by decide +kernel)
theorem p42787 : Nat.Prime 42787 := luc 42787 5 [2, 3, 3, 2377] ⟨p2, p3, p3, p2377, trivial⟩ (by decide +kernel)
theorem p43261 : Nat.Prime 43261 := luc 43261 2 [2, 2, 3, 5, 7, 103] ⟨p2, p2, p3, p5, p7, p103, trivial⟩ (by decide +kernel)
theorem p43313 : Nat.Prime 43313 := luc 43313 3 [2, 2, 2, 2, 2707] ⟨p2, p2, p2, p2, p2707, trivial⟩ (by decide +kernel)
theorem p43801 : Nat.Prime 43801 := luc 43801 31 [2, 2, 2, 3, 5, 5, 73] ⟨p2, p2, p2, p3, p5, p5, p73, trivial⟩ (by decide +kernel)
theorem p46181 : Nat.Prime 46181 := luc 46181 2 [2, 2, 5, 2309] ⟨p2, p2, p5, p2309, trivial⟩ (by decide +kernel)
theorem p47297 : Nat.Prime 47297 := luc 47297 3 [2, 2, 2, 2, 2, 2, 739] ⟨p2, p2, p2, p2, p2, p2, p739, trivial⟩ (by decide +kernel)
theorem p48221 : Nat.Prime 48221 := luc 48221 2 [2, 2, 5, 2411] ⟨p2, p2, p5, p2411, trivial⟩ (by decide +kernel)
theorem p52313 : Nat.Prime 52313 := luc 52313 3 [2, 2, 2, 13, 503] ⟨p2, p2, p2, p13, p503, trivial⟩ (by decide +kernel)
theorem p54181 : Nat.Prime 54181 := luc 54181 2 [2, 2, 3, 3, 5, 7, 43] ⟨p2, p2, p3, p3, p5, p7, p43, trivial⟩ (by decide +kernel)
theorem p54413 : Nat.Prime 54413 := luc 54413 2 [2, 2, 61, 223] ⟨p2, p2, p61, p223, trivial⟩ (by decide +kernel)
theorem p54917 : Nat.Prime 54917 := luc 54917 2 [2, 2, 13729] ⟨p2, p2, p13729, trivial⟩ (by decide +kernel)
theorem p56149 : Nat.Prime 56149 := luc 56149 6 [2, 2, 3, 4679] ⟨p2, p2, p3, p4679, trivial⟩ (by decide +kernel)
theorem p56813 : Nat.Prime 56813 := luc 56813 3 [2, 2, 7, 2029] ⟨p2, p2, p7, p2029, trivial⟩ (by decide +kernel)
theorem p57973 : Nat.Prime 57973 := luc 57973 5 [2, 2, 3, 4831] ⟨p2, p2, p3, p4831, trivial⟩ (by decide +kernel)
theorem p58231 : Nat.Prime 58231 := luc 58231 6 [2, 3, 3, 5, 647] ⟨p2, p3, p3, p5, p647, trivial⟩ (by decide +kernel)
theorem p58763 : Nat.Prime 58763 := luc 58763 2 [2, 11, 2671] ⟨p2, p11, p2671, trivial⟩ (by decide +kernel)
theorem p59581 : Nat.Prime 59581 := luc 59581 6 [2, 2, 3, 3, 5, 331] ⟨p2, p2, p3, p3, p5, p331, trivial⟩ (by decide +kernel)
theorem p59723 : Nat.Prime 59723 := luc 59723 2 [2, 13, 2297] ⟨p2, p13, p2297, trivial⟩ (by decide +kernel)
theorem p60509 : Nat.Prime 60509 := luc 60509 2 [2, 2, 7, 2161] ⟨p2, p2, p7, p2161, trivial⟩ (by decide +kernel)
theorem p60659 : Nat.Prime 60659 := luc 60659 2 [2, 13, 2333] ⟨p2, p13, p2333, trivial⟩ (by decide +kernel)
theorem p60901 : Nat.Prime 60901 := luc 60901 2 [2, 2, 3, 5, 5, 7, 29] ⟨p2, p2, p3, p5, p5, p7, p29, trivial⟩ (by decide +kernel)
theorem p62459 : Nat.Prime 62459 := luc 62459 6 [2, 11, 17, 167] ⟨p2, p11, p17, p167, trivial⟩ (by decide +kernel)
theorem p64037 : Nat.Prime 64037 := luc 64037 2 [2, 2, 7, 2287] ⟨p2, p2, p7, p2287, trivial⟩ (by decide +kernel)
theorem p64373 : Nat.Prime 64373 := luc 64373 2 [2, 2, 7, 11, 11, 19] ⟨p2, p2, p7, p11, p11, p19, trivial⟩ (by decide +kernel)
theorem p65551 : Nat.Prime 65551 := luc 65551 6 [2, 3, 5, 5, 19, 23] ⟨p2, p3, p5, p5, p19, p23, trivial⟩ (by decide +kernel)
theorem p67103 : Nat.Prime 67103 := luc 67103 5 [2, 7, 4793] ⟨p2, p7, p4793, trivial⟩ (by decide +kernel)
theorem p67631 : Nat.Prime 67631 := luc 67631 7 [2, 5, 6763] ⟨p2, p5, p6763, trivial⟩ (by decide +kernel)
theorem p67943 : Nat.Prime 67943 := luc 67943 5 [2, 7, 23, 211] ⟨p2, p7, p23, p211, trivial⟩ (by decide +kernel)
theorem p68543 : Nat.Prime 68543 := luc 68543 5 [2, 43, 797] ⟨p2, p43, p797, trivial⟩ (by decide +kernel)
theorem p69661 : Nat.Prime 69661 := luc 69661 6 [2, 2, 3, 3, 3, 3, 5, 43] ⟨p2, p2, p3, p3, p3, p3, p5, p43, trivial⟩ (by decide +kernel)
theorem p69911 : Nat.Prime 69911 := luc 69911 7 [2, 5, 6991] ⟨p2, p5, p6991, trivial⟩ (by decide +kernel)
theorem p70573 : Nat.Prime 70573 := luc 70573 2 [2, 2, 3, 5881] ⟨p2, p2, p3, p5881, trivial⟩ (by decide +kernel)
theorem p72367 : Nat.Prime 72367 := luc 72367 3 [2, 3, 7, 1723] ⟨p2, p3, p7, p1723, trivial⟩ (by decide +kernel)
theorem p74167 : Nat.Prime 74167 := luc 74167 5 [2, 3, 47, 263] ⟨p2, p3, p47, p263, trivial⟩ (by decide +kernel)
theorem p74471 : Nat.Prime 74471 := luc 74471 11 [2, 5, 11, 677] ⟨p2, p5, p11, p677, trivial⟩ (by decide +kernel)
theorem p76471 : Nat.Prime 76471 := luc 76471 6 [2, 3, 5, 2549] ⟨p2, p3, p5, p2549, trivial⟩ (by decide +kernel)
theorem p76631 : Nat.Prime 76631 := luc 76631 7 [2, 5, 79, 97] ⟨p2, p5, p79, p97, trivial⟩ (by decide +kernel)
theorem p77479 : Nat.Prime 77479 := luc 77479 6 [2, 3, 37, 349] ⟨p2, p3, p37, p349, trivial⟩ (by decide +kernel)
theorem p77621 : Nat.Prime 77621 := luc 77621 2 [2, 2, 5, 3881] ⟨p2, p2, p5, p3881, trivial⟩ (by decide +kernel)
theorem p78713 : Nat.Prime 78713 := luc 78713 3 [2, 2, 2, 9839] ⟨p2, p2, p2, p9839, trivial⟩ (by decide +kernel)
theorem p79159 : Nat.Prime 79159 := luc 79159 3 [2, 3, 79, 167] ⟨p2, p3, p79, p167, trivial⟩ (by decide +kernel)
theorem p79333 : Nat.Prime 79333 := luc 79333 5 [2, 2, 3, 11, 601] ⟨p2, p2, p3, p11, p601, trivial⟩ (by decide +kernel)
theorem p81071 : Nat.Prime 81071 := luc 81071 7 [2, 5, 11, 11, 67] ⟨p2, p5, p11, p11, p67, trivial⟩ (by decide +kernel)
theorem p81527 : Nat.Prime 81527 := luc 81527 5 [2, 40763] ⟨p2, p40763, trivial⟩ (by decide +kernel)
theorem p81547 : Nat.Prime 81547 := luc 81547 3 [2, 3, 13591] ⟨p2, p3, p13591, trivial⟩ (by decide +kernel)
theorem p82787 : Nat.Prime 82787 := luc 82787 2 [2, 11, 53, 71] ⟨p2, p11, p53, p71, trivial⟩ (by decide +kernel)
theorem p84947 : Nat.Prime 84947 := luc 84947 2 [2, 42473] ⟨p2, p42473, trivial⟩ (by decide +kernel)
theorem p85103 : Nat.Prime 85103 := luc 85103 5 [2, 17, 2503] ⟨p2, p17, p2503, trivial⟩ (by decide +kernel)
theorem p85837 : Nat.Prime 85837 := luc 85837 2 [2, 2, 3, 23, 311] ⟨p2, p2, p3, p23, p311, trivial⟩ (by decide +kernel)
theorem p86077 : Nat.Prime 86077 := luc 86077 5 [2, 2, 3, 3, 3, 797] ⟨p2, p2, p3, p3, p3, p797, trivial⟩ (by decide +kernel)
theorem p86263 : Nat.Prime 86263 := luc 86263 3 [2, 3, 11, 1307] ⟨p2, p3, p11, p1307, trivial⟩ (by decide +kernel)
theorem p92363 : Nat.Prime 92363 := luc 92363 2 [2, 46181] ⟨p2, p46181, trivial⟩ (by decide +kernel)
theorem p93557 : Nat.Prime 93557 := luc 93557 2 [2, 2, 19, 1231] ⟨p2, p2, p19, p1231, trivial⟩ (by decide +kernel)
theorem p93701 : Nat.Prime 93701 := luc 93701 2 [2, 2, 5, 5, 937] ⟨p2, p2, p5, p5, p937, trivial⟩ (by decide +kernel)
theorem p94291 : Nat.Prime 94291 := luc 94291 2 [2, 3, 5, 7, 449] ⟨p2, p3, p5, p7, p449, trivial⟩ (by decide +kernel)
theorem p95891 : Nat.Prime 95891 := luc 95891 2 [2, 5, 43, 223] ⟨p2, p5, p43, p223, trivial⟩ (by decide +kernel)
theorem p96443 : Nat.Prime 96443 := luc 96443 2 [2, 48221] ⟨p2, p48221, trivial⟩ (by decide +kernel)
theorem p98711 : Nat.Prime 98711 := luc 98711 13 [2, 5, 9871] ⟨p2, p5, p9871, trivial⟩ (by decide +kernel)
theorem p100493 : Nat.Prime 100493 := luc 100493 2 [2, 2, 7, 37, 97] ⟨p2, p2, p7, p37, p97, trivial⟩ (by decide +kernel)
theorem p101209 : Nat.Prime 101209 := luc 101209 7 [2, 2, 2, 3, 4217] ⟨p2, p2, p2, p3, p4217, trivial⟩ (by decide +kernel)
theorem p102103 : Nat.Prime 102103 := luc 102103 5 [2, 3, 7, 11, 13, 17] ⟨p2, p3, p7, p11, p13, p17, trivial⟩ (by decide +kernel)
theorem p105239 : Nat.Prime 105239 := luc 105239 14 [2, 7, 7517] ⟨p2, p7, p7517, trivial⟩ (by decide +kernel)
theorem p109589 : Nat.Prime 109589 := luc 109589 2 [2, 2, 27397] ⟨p2, p2, p27397, trivial⟩ (by decide +kernel)
theorem p109619 : Nat.Prime 109619 := luc 109619 2 [2, 23, 2383] ⟨p2, p23, p2383, trivial⟩ (by decide +kernel)
theorem p109831 : Nat.Prime 109831 := luc 109831 3 [2, 3, 5, 7, 523] ⟨p2, p3, p5, p7, p523, trivial⟩ (by decide +kernel)
theorem p112249 : Nat.Prime 112249 := luc 112249 26 [2, 2, 2, 3, 3, 1559] ⟨p2, p2, p2, p3, p3, p1559, trivial⟩ (by decide +kernel)
theorem p113167 : Nat.Prime 113167 := luc 113167 3 [2, 3, 3, 6287] ⟨p2, p3, p3, p6287, trivial⟩ (by decide +kernel)
theorem p113417 : Nat.Prime 113417 := luc 113417 3 [2, 2, 2, 14177] ⟨p2, p2, p2, p14177, trivial⟩ (by decide +kernel)
theorem p118717 : Nat.Prime 118717 := luc 118717 5 [2, 2, 3, 13, 761] ⟨p2, p2, p3, p13, p761, trivial⟩ (by decide +kernel)
theorem p119657 : Nat.Prime 119657 := luc 119657 3 [2, 2, 2, 14957] ⟨p2, p2, p2, p14957, trivial⟩ (by decide +kernel)
theorem p119971 : Nat.Prime 119971 := luc 119971 3 [2, 3, 3, 5, 31, 43] ⟨p2, p3, p3, p5, p31, p43, trivial⟩ (by decide +kernel)
theorem p120619 : Nat.Prime 120619 := luc 120619 10 [2, 3, 3, 6701] ⟨p2, p3, p3, p6701, trivial⟩ (by decide +kernel)
theorem p121019 : Nat.Prime 121019 := luc 121019 2 [2, 60509] ⟨p2, p60509, trivial⟩ (by decide +kernel)
theorem p121313 : Nat.Prime 121313 := luc 121313 3 [2, 2, 2, 2, 2, 17, 223] ⟨p2, p2, p2, p2, p2, p17, p223, trivial⟩ (by decide +kernel)
theorem p121631 : Nat.Prime 121631 := luc 121631 22 [2, 5, 12163] ⟨p2, p5, p12163, trivial⟩ (by decide +kernel)
theorem p124919 : Nat.Prime 124919 := luc 124919 7 [2, 62459] ⟨p2, p62459, trivial⟩ (by decide +kernel)
theorem p126257 : Nat.Prime 126257 := luc 126257 3 [2, 2, 2, 2, 13, 607] ⟨p2, p2, p2, p2, p13, p607, trivial⟩ (by decide +kernel)
theorem p128747 : Nat.Prime 128747 := luc 128747 2 [2, 64373] ⟨p2, p64373, trivial⟩ (by decide +kernel)
theorem p129379 : Nat.Prime 129379 := luc 129379 3 [2, 3, 21563] ⟨p2, p3, p21563, trivial⟩ (by decide +kernel)
theorem p135841 : Nat.Prime 135841 := luc 135841 7 [2, 2, 2, 2, 2, 3, 5, 283] ⟨p2, p2, p2, p2, p2, p3, p5, p283, trivial⟩ (by decide +kernel)
theorem p136189 : Nat.Prime 136189 := luc 136189 2 [2, 2, 3, 3, 3, 13, 97] ⟨p2, p2, p3, p3, p3, p13, p97, trivial⟩ (by decide +kernel)
theorem p137087 : Nat.Prime 137087 := luc 137087 5 [2, 68543] ⟨p2, p68543, trivial⟩ (by decide +kernel)
theorem p138959 : Nat.Prime 138959 := luc 138959 7 [2, 17, 61, 67] ⟨p2, p17, p61, p67, trivial⟩ (by decide +kernel)
theorem p140617 : Nat.Prime 140617 := luc 140617 43 [2, 2, 2, 3, 3, 3, 3, 7, 31] ⟨p2, p2, p2, p3, p3, p3, p3, p7, p31, trivial⟩ (by decide +kernel)
theorem p140629 : Nat.Prime 140629 := luc 140629 2 [2, 2, 3, 11719] ⟨p2, p2, p3, p11719, trivial⟩ (by decide +kernel)
theorem p142357 : Nat.Prime 142357 := luc 142357 5 [2, 2, 3, 11863] ⟨p2, p2, p3, p11863, trivial⟩ (by decide +kernel)
theorem p146309 : Nat.Prime 146309 := luc 146309 2 [2, 2, 79, 463] ⟨p2, p2, p79, p463, trivial⟩ (by decide +kernel)
theorem p147331 : Nat.Prime 147331 := luc 147331 10 [2, 3, 3, 5, 1637] ⟨p2, p3, p3, p5, p1637, trivial⟩ (by decide +kernel)
theorem p148471 : Nat.Prime 148471 := luc 148471 3 [2, 3, 5, 7, 7, 101] ⟨p2, p3, p5, p7, p7, p101, trivial⟩ (by decide +kernel)
theorem p156833 : Nat.Prime 156833 := luc 156833 3 [2, 2, 2, 2, 2, 13, 13, 29] ⟨p2, p2, p2, p2, p2, p13, p13, p29, trivial⟩ (by decide +kernel)
theorem p157427 : Nat.Prime 157427 := luc 157427 2 [2, 78713] ⟨p2, p78713, trivial⟩ (by decide +kernel)
theorem p157733 : Nat.Prime 157733 := luc 157733 2 [2, 2, 47, 839] ⟨p2, p2, p47, p839, trivial⟩ (by decide +kernel)
theorem p161033 : Nat.Prime 161033 := luc 161033 3 [2, 2, 2, 20129] ⟨p2, p2, p2, p20129, trivial⟩ (by decide +kernel)
theorem p162143 : Nat.Prime 162143 := luc 162143 5 [2, 81071] ⟨p2, p81071, trivial⟩ (by decide +kernel)
theorem p163781 : Nat.Prime 163781 := luc 163781 2 [2, 2, 5, 19, 431] ⟨p2, p2, p5, p19, p431, trivial⟩ (by decide +kernel)
theorem p164653 : Nat.Prime 164653 := luc 164653 2 [2, 2, 3, 13721] ⟨p2, p2, p3, p13721, trivial⟩ (by decide +kernel)
theorem p167341 : Nat.Prime 167341 := luc 167341 7 [2, 2, 3, 5, 2789] ⟨p2, p2, p3, p5, p2789, trivial⟩ (by decide +kernel)
theorem p168991 : Nat.Prime 168991 := luc 168991 3 [2, 3, 5, 43, 131] ⟨p2, p3, p5, p43, p131, trivial⟩ (by decide +kernel)
theorem p169399 : Nat.Prime 169399 := luc 169399 3 [2, 3, 3, 3, 3137] ⟨p2, p3, p3, p3, p3137, trivial⟩ (by decide +kernel)
theorem p170029 : Nat.Prime 170029 := luc 170029 2 [2, 2, 3, 3, 4723] ⟨p2, p2, p3, p3, p4723, trivial⟩ (by decide +kernel)
theorem p175783 : Nat.Prime 175783 := luc 175783 3 [2, 3, 29297] ⟨p2, p3, p29297, trivial⟩ (by decide +kernel)
theorem p176599 : Nat.Prime 176599 := luc 176599 3 [2, 3, 3, 9811] ⟨p2, p3, p3, p9811, trivial⟩ (by decide +kernel)
theorem p178819 : Nat.Prime 178819 := luc 178819 2 [2, 3, 29803] ⟨p2, p3, p29803, trivial⟩ (by decide +kernel)
theorem p182549 : Nat.Prime 182549 := luc 182549 2 [2, 2, 47, 971] ⟨p2, p2, p47, p971, trivial⟩ (by decide +kernel)
theorem p184631 : Nat.Prime 184631 := luc 184631 13 [2, 5, 37, 499] ⟨p2, p5, p37, p499, trivial⟩ (by decide +kernel)
theorem p187171 : Nat.Prime 187171 := luc 187171 22 [2, 3, 5, 17, 367] ⟨p2, p3, p5, p17, p367, trivial⟩ (by decide +kernel)
theorem p197423 : Nat.Prime 197423 := luc 197423 5 [2, 98711] ⟨p2, p98711, trivial⟩ (by decide +kernel)
theorem p199559 : Nat.Prime 199559 := luc 199559 29 [2, 113, 883] ⟨p2, p113, p883, trivial⟩ (by decide +kernel)
theorem p200987 : Nat.Prime 200987 := luc 200987 2 [2, 100493] ⟨p2, p100493, trivial⟩ (by decide +kernel)
theorem p207293 : Nat.Prime 207293 := luc 207293 2 [2, 2, 29, 1787] ⟨p2, p2, p29, p1787, trivial⟩ (by decide +kernel)
theorem p210403 : Nat.Prime 210403 := luc 210403 2 [2, 3, 3, 11689] ⟨p2, p3, p3, p11689, trivial⟩ (by decide +kernel)
theorem p211811 : Nat.Prime 211811 := luc 211811 2 [2, 5, 59, 359] ⟨p2, p5, p59, p359, trivial⟩ (by decide +kernel)
theorem p219143 : Nat.Prime 219143 := luc 219143 5 [2, 7, 11, 1423] ⟨p2, p7, p11, p1423, trivial⟩ (by decide +kernel)
theorem p223507 : Nat.Prime 223507 := luc 223507 11 [2, 3, 3, 3, 4139] ⟨p2, p3, p3, p3, p4139, trivial⟩ (by decide +kernel)
theorem p228913 : Nat.Prime 228913 := luc 228913 5 [2, 2, 2, 2, 3, 19, 251] ⟨p2, p2, p2, p2, p3, p19, p251, trivial⟩ (by decide +kernel)
theorem p229703 : Nat.Prime 229703 := luc 229703 5 [2, 11, 53, 197] ⟨p2, p11, p53, p197, trivial⟩ (by decide +kernel)
theorem p229753 : Nat.Prime 229753 := luc 229753 11 [2, 2, 2, 3, 3, 3191] ⟨p2, p2, p2, p3, p3, p3191, trivial⟩ (by decide +kernel)
theorem p231379 : Nat.Prime 231379 := luc 231379 2 [2, 3, 7, 7, 787] ⟨p2, p3, p7, p7, p787, trivial⟩ (by decide +kernel)
theorem p234653 : Nat.Prime 234653 := luc 234653 2 [2, 2, 11, 5333] ⟨p2, p2, p11, p5333, trivial⟩ (by decide +kernel)
theorem p243263 : Nat.Prime 243263 := luc 243263 5 [2, 121631] ⟨p2, p121631, trivial⟩ (by decide +kernel)
theorem p251561 : Nat.Prime 251561 := luc 251561 6 [2, 2, 2, 5, 19, 331] ⟨p2, p2, p2, p5, p19, p331, trivial⟩ (by decide +kernel)
theorem p253361 : Nat.Prime 253361 := luc 253361 3 [2, 2, 2, 2, 5, 3167] ⟨p2, p2, p2, p2, p5, p3167, trivial⟩ (by decide +kernel)
theorem p261347 : Nat.Prime 261347 := luc 261347 2 [2, 149, 877] ⟨p2, p149, p877, trivial⟩ (by decide +kernel)
theorem p262657 : Nat.Prime 262657 := luc 262657 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 19] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p3, p3, p19, trivial⟩ (by decide +kernel)
theorem p273641 : Nat.Prime 273641 := luc 273641 3 [2, 2, 2, 5, 6841] ⟨p2, p2, p2, p5, p6841, trivial⟩ (by decide +kernel)
theorem p273941 : Nat.Prime 273941 := luc 273941 2 [2, 2, 5, 13697] ⟨p2, p2, p5, p13697, trivial⟩ (by decide +kernel)
theorem p275573 : Nat.Prime 275573 := luc 275573 2 [2, 2, 11, 6263] ⟨p2, p2, p11, p6263, trivial⟩ (by decide +kernel)
theorem p277919 : Nat.Prime 277919 := luc 277919 11 [2, 138959] ⟨p2, p138959, trivial⟩ (by decide +kernel)
theorem p280303 : Nat.Prime 280303 := luc 280303 6 [2, 3, 11, 31, 137] ⟨p2, p3, p11, p31, p137, trivial⟩ (by decide +kernel)
theorem p286753 : Nat.Prime 286753 := luc 286753 5 [2, 2, 2, 2, 2, 3, 29, 103] ⟨p2, p2, p2, p2, p2, p3, p29, p103, trivial⟩ (by decide +kernel)
theorem p289469 : Nat.Prime 289469 := luc 289469 2 [2, 2, 72367] ⟨p2, p2, p72367, trivial⟩ (by decide +kernel)
theorem p318313 : Nat.Prime 318313 := luc 318313 5 [2, 2, 2, 3, 3, 4421] ⟨p2, p2, p2, p3, p3, p4421, trivial⟩ (by decide +kernel)
theorem p322039 : Nat.Prime 322039 := luc 322039 3 [2, 3, 3, 17891] ⟨p2, p3, p3, p17891, trivial⟩ (by decide +kernel)
theorem p327343 : Nat.Prime 327343 := luc 327343 5 [2, 3, 89, 613] ⟨p2, p3, p89, p613, trivial⟩ (by decide +kernel)
theorem p330413 : Nat.Prime 330413 := luc 330413 2 [2, 2, 17, 43, 113] ⟨p2, p2, p17, p43, p113, trivial⟩ (by decide +kernel)
theorem p352579 : Nat.Prime 352579 := luc 352579 13 [2, 3, 58763] ⟨p2, p3, p58763, trivial⟩ (by decide +kernel)
theorem p357169 : Nat.Prime 357169 := luc 357169 13 [2, 2, 2, 2, 3, 7, 1063] ⟨p2, p2, p2, p2, p3, p7, p1063, trivial⟩ (by decide +kernel)
theorem p359599 : Nat.Prime 359599 := luc 359599 7 [2, 3, 73, 821] ⟨p2, p3, p73, p821, trivial⟩ (by decide +kernel)
theorem p361531 : Nat.Prime 361531 := luc 361531 3 [2, 3, 3, 3, 5, 13, 103] ⟨p2, p3, p3, p3, p5, p13, p103, trivial⟩ (by decide +kernel)
theorem p369263 : Nat.Prime 369263 := luc 369263 5 [2, 184631] ⟨p2, p184631, trivial⟩ (by decide +kernel)
theorem p391399 : Nat.Prime 391399 := luc 391399 6 [2, 3, 7, 9319] ⟨p2, p3, p7, p9319, trivial⟩ (by decide +kernel)
theorem p420041 : Nat.Prime 420041 := luc 420041 3 [2, 2, 2, 5, 10501] ⟨p2, p2, p2, p5, p10501, trivial⟩ (by decide +kernel)
theorem p435779 : Nat.Prime 435779 := luc 435779 6 [2, 7, 17, 1831] ⟨p2, p7, p17, p1831, trivial⟩ (by decide +kernel)
theorem p448111 : Nat.Prime 448111 := luc 448111 15 [2, 3, 3, 5, 13, 383] ⟨p2, p3, p3, p5, p13, p383, trivial⟩ (by decide +kernel)
theorem p458863 : Nat.Prime 458863 := luc 458863 5 [2, 3, 31, 2467] ⟨p2, p3, p31, p2467, trivial⟩ (by decide +kernel)
theorem p476929 : Nat.Prime 476929 := luc 476929 11 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 23] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p3, p3, p3, p3, p23, trivial⟩ (by decide +kernel)
theorem p482051 : Nat.Prime 482051 := luc 482051 2 [2, 5, 5, 31, 311] ⟨p2, p5, p5, p31, p311, trivial⟩ (by decide +kernel)
theorem p485161 : Nat.Prime 485161 := luc 485161 28 [2, 2, 2, 3, 5, 13, 311] ⟨p2, p2, p2, p3, p5, p13, p311, trivial⟩ (by decide +kernel)
theorem p486527 : Nat.Prime 486527 := luc 486527 5 [2, 243263] ⟨p2, p243263, trivial⟩ (by decide +kernel)
theorem p497729 : Nat.Prime 497729 := luc 497729 3 [2, 2, 2, 2, 2, 2, 7, 11, 101] ⟨p2, p2, p2, p2, p2, p2, p7, p11, p101, trivial⟩ (by decide +kernel)
theorem p497839 : Nat.Prime 497839 := luc 497839 6 [2, 3, 11, 19, 397] ⟨p2, p3, p11, p19, p397, trivial⟩ (by decide +kernel)
theorem p514561 : Nat.Prime 514561 := luc 514561 14 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 67] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p5, p67, trivial⟩ (by decide +kernel)
theorem p516127 : Nat.Prime 516127 := luc 516127 5 [2, 3, 13, 13, 509] ⟨p2, p3, p13, p13, p509, trivial⟩ (by decide +kernel)
theorem p518137 : Nat.Prime 518137 := luc 518137 15 [2, 2, 2, 3, 21589] ⟨p2, p2, p2, p3, p21589, trivial⟩ (by decide +kernel)
theorem p518737 : Nat.Prime 518737 := luc 518737 5 [2, 2, 2, 2, 3, 101, 107] ⟨p2, p2, p2, p2, p3, p101, p107, trivial⟩ (by decide +kernel)
theorem p522637 : Nat.Prime 522637 := luc 522637 5 [2, 2, 3, 97, 449] ⟨p2, p2, p3, p97, p449, trivial⟩ (by decide +kernel)
theorem p531877 : Nat.Prime 531877 := luc 531877 5 [2, 2, 3, 127, 349] ⟨p2, p2, p3, p127, p349, trivial⟩ (by decide +kernel)
theorem p546479 : Nat.Prime 546479 := luc 546479 17 [2, 19, 73, 197] ⟨p2, p19, p73, p197, trivial⟩ (by decide +kernel)
theorem p550903 : Nat.Prime 550903 := luc 550903 3 [2, 3, 11, 17, 491] ⟨p2, p3, p11, p17, p491, trivial⟩ (by decide +kernel)
theorem p560029 : Nat.Prime 560029 := luc 560029 2 [2, 2, 3, 7, 59, 113] ⟨p2, p2, p3, p7, p59, p113, trivial⟩ (by decide +kernel)
theorem p569711 : Nat.Prime 569711 := luc 569711 7 [2, 5, 23, 2477] ⟨p2, p5, p23, p2477, trivial⟩ (by decide +kernel)
theorem p571933 : Nat.Prime 571933 := luc 571933 2 [2, 2, 3, 3, 15887] ⟨p2, p2, p3, p3, p15887, trivial⟩ (by decide +kernel)
theorem p574813 : Nat.Prime 574813 := luc 574813 5 [2, 2, 3, 3, 7, 2281] ⟨p2, p2, p3, p3, p7, p2281, trivial⟩ (by decide +kernel)
theorem p576167 : Nat.Prime 576167 := luc 576167 5 [2, 31, 9293] ⟨p2, p31, p9293, trivial⟩ (by decide +kernel)
theorem p625483 : Nat.Prime 625483 := luc 625483 3 [2, 3, 3, 3, 3, 3, 3, 3, 11, 13] ⟨p2, p3, p3, p3, p3, p3, p3, p3, p11, p13, trivial⟩ (by decide +kernel)
theorem p636721 : Nat.Prime 636721 := luc 636721 13 [2, 2, 2, 2, 3, 5, 7, 379] ⟨p2, p2, p2, p2, p3, p5, p7, p379, trivial⟩ (by decide +kernel)
theorem p647551 : Nat.Prime 647551 := luc 647551 3 [2, 3, 3, 5, 5, 1439] ⟨p2, p3, p3, p5, p5, p1439, trivial⟩ (by decide +kernel)
theorem p658613 : Nat.Prime 658613 := luc 658613 2 [2, 2, 164653] ⟨p2, p2, p164653, trivial⟩ (by decide +kernel)
theorem p672787 : Nat.Prime 672787 := luc 672787 2 [2, 3, 3, 3, 3, 4153] ⟨p2, p3, p3, p3, p3, p4153, trivial⟩ (by decide +kernel)
theorem p682901 : Nat.Prime 682901 := luc 682901 2 [2, 2, 5, 5, 6829] ⟨p2, p2, p5, p5, p6829, trivial⟩ (by decide +kernel)
theorem p722123 : Nat.Prime 722123 := luc 722123 2 [2, 127, 2843] ⟨p2, p127, p2843, trivial⟩ (by decide +kernel)
theorem p730633 : Nat.Prime 730633 := luc 730633 10 [2, 2, 2, 3, 7, 4349] ⟨p2, p2, p2, p3, p7, p4349, trivial⟩ (by decide +kernel)
theorem p757297 : Nat.Prime 757297 := luc 757297 5 [2, 2, 2, 2, 3, 3, 3, 1753] ⟨p2, p2, p2, p2, p3, p3, p3, p1753, trivial⟩ (by decide +kernel)
theorem p763429 : Nat.Prime 763429 := luc 763429 6 [2, 2, 3, 113, 563] ⟨p2, p2, p3, p113, p563, trivial⟩ (by decide +kernel)
theorem p836189 : Nat.Prime 836189 := luc 836189 2 [2, 2, 23, 61, 149] ⟨p2, p2, p23, p61, p149, trivial⟩ (by decide +kernel)
theorem p851813 : Nat.Prime 851813 := luc 851813 2 [2, 2, 13, 16381] ⟨p2, p2, p13, p16381, trivial⟩ (by decide +kernel)
theorem p874651 : Nat.Prime 874651 := luc 874651 3 [2, 3, 5, 5, 7, 7, 7, 17] ⟨p2, p3, p5, p5, p7, p7, p7, p17, trivial⟩ (by decide +kernel)
theorem p929749 : Nat.Prime 929749 := luc 929749 6 [2, 2, 3, 77479] ⟨p2, p2, p3, p77479, trivial⟩ (by decide +kernel)
theorem p982687 : Nat.Prime 982687 := luc 982687 3 [2, 3, 163781] ⟨p2, p3, p163781, trivial⟩ (by decide +kernel)
theorem p990313 : Nat.Prime 990313 := luc 990313 5 [2, 2, 2, 3, 41263] ⟨p2, p2, p2, p3, p41263, trivial⟩ (by decide +kernel)
theorem p996781 : Nat.Prime 996781 := luc 996781 2 [2, 2, 3, 5, 37, 449] ⟨p2, p2, p3, p5, p37, p449, trivial⟩ (by decide +kernel)
theorem p999749 : Nat.Prime 999749 := luc 999749 2 [2, 2, 109, 2293] ⟨p2, p2, p109, p2293, trivial⟩ (by decide +kernel)
theorem p1018679 : Nat.Prime 1018679 := luc 1018679 7 [2, 47, 10837] ⟨p2, p47, p10837, trivial⟩ (by decide +kernel)
theorem p1056203 : Nat.Prime 1056203 := luc 1056203 2 [2, 7, 37, 2039] ⟨p2, p7, p37, p2039, trivial⟩ (by decide +kernel)
theorem p1109113 : Nat.Prime 1109113 := luc 1109113 7 [2, 2, 2, 3, 37, 1249] ⟨p2, p2, p2, p3, p37, p1249, trivial⟩ (by decide +kernel)
theorem p1116431 : Nat.Prime 1116431 := luc 1116431 7 [2, 5, 7, 41, 389] ⟨p2, p5, p7, p41, p389, trivial⟩ (by decide +kernel)
theorem p1137673 : Nat.Prime 1137673 := luc 1137673 5 [2, 2, 2, 3, 3, 3, 23, 229] ⟨p2, p2, p2, p3, p3, p3, p23, p229, trivial⟩ (by decide +kernel)
theorem p1145299 : Nat.Prime 1145299 := luc 1145299 2 [2, 3, 7, 11, 37, 67] ⟨p2, p3, p7, p11, p37, p67, trivial⟩ (by decide +kernel)
theorem p1148507 : Nat.Prime 1148507 := luc 1148507 2 [2, 151, 3803] ⟨p2, p151, p3803, trivial⟩ (by decide +kernel)
theorem p1157171 : Nat.Prime 1157171 := luc 1157171 2 [2, 5, 7, 61, 271] ⟨p2, p5, p7, p61, p271, trivial⟩ (by decide +kernel)
theorem p1199711 : Nat.Prime 1199711 := luc 1199711 7 [2, 5, 119971] ⟨p2, p5, p119971, trivial⟩ (by decide +kernel)
theorem p1200383 : Nat.Prime 1200383 := luc 1200383 5 [2, 19, 31, 1019] ⟨p2, p19, p31, p1019, trivial⟩ (by decide +kernel)
theorem p1215457 : Nat.Prime 1215457 := luc 1215457 5 [2, 2, 2, 2, 2, 3, 11, 1151] ⟨p2, p2, p2, p2, p2, p3, p11, p1151, trivial⟩ (by decide +kernel)
theorem p1226801 : Nat.Prime 1226801 := luc 1226801 3 [2, 2, 2, 2, 5, 5, 3067] ⟨p2, p2, p2, p2, p5, p5, p3067, trivial⟩ (by decide +kernel)
theorem p1262869 : Nat.Prime 1262869 := luc 1262869 2 [2, 2, 3, 105239] ⟨p2, p2, p3, p105239, trivial⟩ (by decide +kernel)
theorem p1365043 : Nat.Prime 1365043 := luc 1365043 3 [2, 3, 7, 7, 4643] ⟨p2, p3, p7, p7, p4643, trivial⟩ (by decide +kernel)
theorem p1378219 : Nat.Prime 1378219 := luc 1378219 10 [2, 3, 229703] ⟨p2, p3, p229703, trivial⟩ (by decide +kernel)
theorem p1386773 : Nat.Prime 1386773 := luc 1386773 2 [2, 2, 19, 71, 257] ⟨p2, p2, p19, p71, p257, trivial⟩ (by decide +kernel)
theorem p1474141 : Nat.Prime 1474141 := luc 1474141 2 [2, 2, 3, 5, 79, 311] ⟨p2, p2, p3, p5, p79, p311, trivial⟩ (by decide +kernel)
theorem p1507427 : Nat.Prime 1507427 := luc 1507427 2 [2, 53, 14221] ⟨p2, p53, p14221, trivial⟩ (by decide +kernel)
theorem p1562707 : Nat.Prime 1562707 := luc 1562707 2 [2, 3, 3, 3, 43, 673] ⟨p2, p3, p3, p3, p43, p673, trivial⟩ (by decide +kernel)
theorem p1564067 : Nat.Prime 1564067 := luc 1564067 2 [2, 7, 47, 2377] ⟨p2, p7, p47, p2377, trivial⟩ (by decide +kernel)
theorem p1591417 : Nat.Prime 1591417 := luc 1591417 15 [2, 2, 2, 3, 3, 23, 31, 31] ⟨p2, p2, p2, p3, p3, p23, p31, p31, trivial⟩ (by decide +kernel)
theorem p1615651 : Nat.Prime 1615651 := luc 1615651 2 [2, 3, 5, 5, 10771] ⟨p2, p3, p5, p5, p10771, trivial⟩ (by decide +kernel)
theorem p1626379 : Nat.Prime 1626379 := luc 1626379 2 [2, 3, 13, 29, 719] ⟨p2, p3, p13, p29, p719, trivial⟩ (by decide +kernel)
theorem p1703627 : Nat.Prime 1703627 := luc 1703627 2 [2, 851813] ⟨p2, p851813, trivial⟩ (by decide +kernel)
theorem p1745599 : Nat.Prime 1745599 := luc 1745599 3 [2, 3, 107, 2719] ⟨p2, p3, p107, p2719, trivial⟩ (by decide +kernel)
theorem p1767973 : Nat.Prime 1767973 := luc 1767973 2 [2, 2, 3, 147331] ⟨p2, p2, p3, p147331, trivial⟩ (by decide +kernel)
theorem p1822481 : Nat.Prime 1822481 := luc 1822481 3 [2, 2, 2, 2, 5, 11, 19, 109] ⟨p2, p2, p2, p2, p5, p11, p19, p109, trivial⟩ (by decide +kernel)
theorem p1838989 : Nat.Prime 1838989 := luc 1838989 7 [2, 2, 3, 3, 23, 2221] ⟨p2, p2, p3, p3, p23, p2221, trivial⟩ (by decide +kernel)
theorem p1899473 : Nat.Prime 1899473 := luc 1899473 3 [2, 2, 2, 2, 118717] ⟨p2, p2, p2, p2, p118717, trivial⟩ (by decide +kernel)
theorem p1942771 : Nat.Prime 1942771 := luc 1942771 10 [2, 3, 5, 31, 2089] ⟨p2, p3, p5, p31, p2089, trivial⟩ (by decide +kernel)
theorem p2000953 : Nat.Prime 2000953 := luc 2000953 5 [2, 2, 2, 3, 3, 27791] ⟨p2, p2, p2, p3, p3, p27791, trivial⟩ (by decide +kernel)
theorem p2050777 : Nat.Prime 2050777 := luc 2050777 5 [2, 2, 2, 3, 3, 7, 13, 313] ⟨p2, p2, p2, p3, p3, p7, p13, p313, trivial⟩ (by decide +kernel)
theorem p2072549 : Nat.Prime 2072549 := luc 2072549 2 [2, 2, 518137] ⟨p2, p2, p518137, trivial⟩ (by decide +kernel)
theorem p2089831 : Nat.Prime 2089831 := luc 2089831 3 [2, 3, 5, 69661] ⟨p2, p3, p5, p69661, trivial⟩ (by decide +kernel)
theorem p2114771 : Nat.Prime 2114771 := luc 2114771 7 [2, 5, 7, 30211] ⟨p2, p5, p7, p30211, trivial⟩ (by decide +kernel)
theorem p2201669 : Nat.Prime 2201669 := luc 2201669 2 [2, 2, 7, 7, 47, 239] ⟨p2, p2, p7, p7, p47, p239, trivial⟩ (by decide +kernel)
theorem p2385829 : Nat.Prime 2385829 := luc 2385829 2 [2, 2, 3, 3, 3, 22091] ⟨p2, p2, p3, p3, p3, p22091, trivial⟩ (by decide +kernel)
theorem p2394313 : Nat.Prime 2394313 := luc 2394313 5 [2, 2, 2, 3, 67, 1489] ⟨p2, p2, p2, p3, p67, p1489, trivial⟩ (by decide +kernel)
theorem p2488319 : Nat.Prime 2488319 := luc 2488319 7 [2, 7, 7, 25391] ⟨p2, p7, p7, p25391, trivial⟩ (by decide +kernel)
theorem p2577943 : Nat.Prime 2577943 := luc 2577943 3 [2, 3, 3, 197, 727] ⟨p2, p3, p3, p197, p727, trivial⟩ (by decide +kernel)
theorem p2701579 : Nat.Prime 2701579 := luc 2701579 2 [2, 3, 11, 40933] ⟨p2, p3, p11, p40933, trivial⟩ (by decide +kernel)
theorem p2728819 : Nat.Prime 2728819 := luc 2728819 7 [2, 3, 3, 19, 79, 101] ⟨p2, p3, p3, p19, p79, p101, trivial⟩ (by decide +kernel)
theorem p2815649 : Nat.Prime 2815649 := luc 2815649 3 [2, 2, 2, 2, 2, 11, 19, 421] ⟨p2, p2, p2, p2, p2, p11, p19, p421, trivial⟩ (by decide +kernel)
theorem p2824651 : Nat.Prime 2824651 := luc 2824651 2 [2, 3, 3, 5, 5, 6277] ⟨p2, p3, p3, p5, p5, p6277, trivial⟩ (by decide +kernel)
theorem p2843153 : Nat.Prime 2843153 := luc 2843153 3 [2, 2, 2, 2, 13, 13669] ⟨p2, p2, p2, p2, p13, p13669, trivial⟩ (by decide +kernel)
theorem p2846339 : Nat.Prime 2846339 := luc 2846339 2 [2, 11, 129379] ⟨p2, p11, p129379, trivial⟩ (by decide +kernel)
theorem p2934973 : Nat.Prime 2934973 := luc 2934973 2 [2, 2, 3, 3, 81527] ⟨p2, p2, p3, p3, p81527, trivial⟩ (by decide +kernel)
theorem p3055093 : Nat.Prime 3055093 := luc 3055093 2 [2, 2, 3, 29, 8779] ⟨p2, p2, p3, p29, p8779, trivial⟩ (by decide +kernel)
theorem p3067747 : Nat.Prime 3067747 := luc 3067747 2 [2, 3, 11, 53, 877] ⟨p2, p3, p11, p53, p877, trivial⟩ (by decide +kernel)
theorem p3180013 : Nat.Prime 3180013 := luc 3180013 5 [2, 2, 3, 11, 24091] ⟨p2, p2, p3, p11, p24091, trivial⟩ (by decide +kernel)
theorem p3404983 : Nat.Prime 3404983 := luc 3404983 5 [2, 3, 7, 81071] ⟨p2, p3, p7, p81071, trivial⟩ (by decide +kernel)
theorem p3486233 : Nat.Prime 3486233 := luc 3486233 3 [2, 2, 2, 435779] ⟨p2, p2, p2, p435779, trivial⟩ (by decide +kernel)
theorem p3611711 : Nat.Prime 3611711 := luc 3611711 11 [2, 5, 19, 19009] ⟨p2, p5, p19, p19009, trivial⟩ (by decide +kernel)
theorem p3928669 : Nat.Prime 3928669 := luc 3928669 2 [2, 2, 3, 19, 17231] ⟨p2, p2, p3, p19, p17231, trivial⟩ (by decide +kernel)
theorem p4030339 : Nat.Prime 4030339 := luc 4030339 2 [2, 3, 13, 163, 317] ⟨p2, p3, p13, p163, p317, trivial⟩ (by decide +kernel)
theorem p4072613 : Nat.Prime 4072613 := luc 4072613 2 [2, 2, 19, 41, 1307] ⟨p2, p2, p19, p41, p1307, trivial⟩ (by decide +kernel)
theorem p4373027 : Nat.Prime 4373027 := luc 4373027 2 [2, 7, 29, 10771] ⟨p2, p7, p29, p10771, trivial⟩ (by decide +kernel)
theorem p4605659 : Nat.Prime 4605659 := luc 4605659 2 [2, 23, 59, 1697] ⟨p2, p23, p59, p1697, trivial⟩ (by decide +kernel)
theorem p4651813 : Nat.Prime 4651813 := luc 4651813 2 [2, 2, 3, 3, 11, 17, 691] ⟨p2, p2, p3, p3, p11, p17, p691, trivial⟩ (by decide +kernel)
theorem p4722121 : Nat.Prime 4722121 := luc 4722121 14 [2, 2, 2, 3, 3, 5, 13, 1009] ⟨p2, p2, p2, p3, p3, p5, p13, p1009, trivial⟩ (by decide +kernel)
theorem p4780543 : Nat.Prime 4780543 := luc 4780543 3 [2, 3, 13, 167, 367] ⟨p2, p3, p13, p167, p367, trivial⟩ (by decide +kernel)
theorem p4879499 : Nat.Prime 4879499 := luc 4879499 2 [2, 13, 53, 3541] ⟨p2, p13, p53, p3541, trivial⟩ (by decide +kernel)
theorem p5090339 : Nat.Prime 5090339 := luc 5090339 2 [2, 11, 231379] ⟨p2, p11, p231379, trivial⟩ (by decide +kernel)
theorem p5692471 : Nat.Prime 5692471 := luc 5692471 6 [2, 3, 5, 7, 27107] ⟨p2, p3, p5, p7, p27107, trivial⟩ (by decide +kernel)
theorem p5757239 : Nat.Prime 5757239 := luc 5757239 11 [2, 563, 5113] ⟨p2, p563, p5113, trivial⟩ (by decide +kernel)
theorem p5787107 : Nat.Prime 5787107 := luc 5787107 2 [2, 13, 17, 13093] ⟨p2, p13, p17, p13093, trivial⟩ (by decide +kernel)
theorem p6011561 : Nat.Prime 6011561 := luc 6011561 3 [2, 2, 2, 5, 137, 1097] ⟨p2, p2, p2, p5, p137, p1097, trivial⟩ (by decide +kernel)
theorem p6306961 : Nat.Prime 6306961 := luc 6306961 7 [2, 2, 2, 2, 3, 5, 11, 2389] ⟨p2, p2, p2, p2, p3, p5, p11, p2389, trivial⟩ (by decide +kernel)
theorem p6343033 : Nat.Prime 6343033 := luc 6343033 10 [2, 2, 2, 3, 23, 11491] ⟨p2, p2, p2, p3, p23, p11491, trivial⟩ (by decide +kernel)
theorem p6365669 : Nat.Prime 6365669 := luc 6365669 2 [2, 2, 1591417] ⟨p2, p2, p1591417, trivial⟩ (by decide +kernel)
theorem p6618047 : Nat.Prime 6618047 := luc 6618047 5 [2, 1217, 2719] ⟨p2, p1217, p2719, trivial⟩ (by decide +kernel)
theorem p6785111 : Nat.Prime 6785111 := luc 6785111 7 [2, 5, 433, 1567] ⟨p2, p5, p433, p1567, trivial⟩ (by decide +kernel)
theorem p6972467 : Nat.Prime 6972467 := luc 6972467 2 [2, 3486233] ⟨p2, p3486233, trivial⟩ (by decide +kernel)
theorem p7360807 : Nat.Prime 7360807 := luc 7360807 3 [2, 3, 1226801] ⟨p2, p3, p1226801, trivial⟩ (by decide +kernel)
theorem p7941767 : Nat.Prime 7941767 := luc 7941767 5 [2, 7, 29, 31, 631] ⟨p2, p7, p29, p31, p631, trivial⟩ (by decide +kernel)
theorem p8066339 : Nat.Prime 8066339 := luc 8066339 6 [2, 7, 576167] ⟨p2, p7, p576167, trivial⟩ (by decide +kernel)
theorem p8203109 : Nat.Prime 8203109 := luc 8203109 2 [2, 2, 2050777] ⟨p2, p2, p2050777, trivial⟩ (by decide +kernel)
theorem p8426819 : Nat.Prime 8426819 := luc 8426819 2 [2, 47, 157, 571] ⟨p2, p47, p157, p571, trivial⟩ (by decide +kernel)
theorem p8593883 : Nat.Prime 8593883 := luc 8593883 2 [2, 11, 31, 12601] ⟨p2, p11, p31, p12601, trivial⟩ (by decide +kernel)
theorem p9220583 : Nat.Prime 9220583 := luc 9220583 5 [2, 7, 658613] ⟨p2, p7, p658613, trivial⟩ (by decide +kernel)
theorem p9235531 : Nat.Prime 9235531 := luc 9235531 3 [2, 3, 3, 5, 89, 1153] ⟨p2, p3, p3, p5, p89, p1153, trivial⟩ (by decide +kernel)
theorem p9466829 : Nat.Prime 9466829 := luc 9466829 2 [2, 2, 7, 199, 1699] ⟨p2, p2, p7, p199, p1699, trivial⟩ (by decide +kernel)
theorem p9633961 : Nat.Prime 9633961 := luc 9633961 11 [2, 2, 2, 3, 3, 5, 7, 3823] ⟨p2, p2, p2, p3, p3, p5, p7, p3823, trivial⟩ (by decide +kernel)
theorem p9639863 : Nat.Prime 9639863 := luc 9639863 5 [2, 683, 7057] ⟨p2, p683, p7057, trivial⟩ (by decide +kernel)
theorem p9758999 : Nat.Prime 9758999 := luc 9758999 41 [2, 4879499] ⟨p2, p4879499, trivial⟩ (by decide +kernel)
theorem p9952961 : Nat.Prime 9952961 := luc 9952961 3 [2, 2, 2, 2, 2, 2, 5, 19, 1637] ⟨p2, p2, p2, p2, p2, p2, p5, p19, p1637, trivial⟩ (by decide +kernel)
theorem p10049959 : Nat.Prime 10049959 := luc 10049959 6 [2, 3, 3, 17, 32843] ⟨p2, p3, p3, p17, p32843, trivial⟩ (by decide +kernel)
theorem p10747337 : Nat.Prime 10747337 := luc 10747337 3 [2, 2, 2, 67, 20051] ⟨p2, p2, p2, p67, p20051, trivial⟩ (by decide +kernel)
theorem p10930573 : Nat.Prime 10930573 := luc 10930573 2 [2, 2, 3, 3, 3, 101209] ⟨p2, p2, p3, p3, p3, p101209, trivial⟩ (by decide +kernel)
theorem p10934887 : Nat.Prime 10934887 := luc 10934887 6 [2, 3, 1822481] ⟨p2, p3, p1822481, trivial⟩ (by decide +kernel)
theorem p11051393 : Nat.Prime 11051393 := luc 11051393 5 [2, 2, 2, 2, 2, 2, 2, 11, 47, 167] ⟨p2, p2, p2, p2, p2, p2, p2, p11, p47, p167, trivial⟩ (by decide +kernel)
theorem p11706473 : Nat.Prime 11706473 := luc 11706473 3 [2, 2, 2, 17, 86077] ⟨p2, p2, p2, p17, p86077, trivial⟩ (by decide +kernel)
theorem p11857931 : Nat.Prime 11857931 := luc 11857931 6 [2, 5, 7, 169399] ⟨p2, p5, p7, p169399, trivial⟩ (by decide +kernel)
theorem p12398843 : Nat.Prime 12398843 := luc 12398843 2 [2, 239, 25939] ⟨p2, p239, p25939, trivial⟩ (by decide +kernel)
theorem p13078309 : Nat.Prime 13078309 := luc 13078309 6 [2, 2, 3, 19, 19, 3019] ⟨p2, p2, p3, p19, p19, p3019, trivial⟩ (by decide +kernel)
theorem p13309357 : Nat.Prime 13309357 := luc 13309357 5 [2, 2, 3, 1109113] ⟨p2, p2, p3, p1109113, trivial⟩ (by decide +kernel)
theorem p13570223 : Nat.Prime 13570223 := luc 13570223 5 [2, 6785111] ⟨p2, p6785111, trivial⟩ (by decide +kernel)
theorem p13843877 : Nat.Prime 13843877 := luc 13843877 2 [2, 2, 433, 7993] ⟨p2, p2, p433, p7993, trivial⟩ (by decide +kernel)
theorem p13906439 : Nat.Prime 13906439 := luc 13906439 7 [2, 7, 13, 109, 701] ⟨p2, p7, p13, p109, p701, trivial⟩ (by decide +kernel)
theorem p13939493 : Nat.Prime 13939493 := luc 13939493 2 [2, 2, 7, 497839] ⟨p2, p2, p7, p497839, trivial⟩ (by decide +kernel)
theorem p14689039 : Nat.Prime 14689039 := luc 14689039 3 [2, 3, 7, 13, 26903] ⟨p2, p3, p7, p13, p26903, trivial⟩ (by decide +kernel)
theorem p15737927 : Nat.Prime 15737927 := luc 15737927 5 [2, 53, 148471] ⟨p2, p53, p148471, trivial⟩ (by decide +kernel)
theorem p16918169 : Nat.Prime 16918169 := luc 16918169 3 [2, 2, 2, 2114771] ⟨p2, p2, p2, p2114771, trivial⟩ (by decide +kernel)
theorem p17473889 : Nat.Prime 17473889 := luc 17473889 3 [2, 2, 2, 2, 2, 53, 10303] ⟨p2, p2, p2, p2, p2, p53, p10303, trivial⟩ (by decide +kernel)
theorem p17837377 : Nat.Prime 17837377 := luc 17837377 15 [2, 2, 2, 2, 2, 2, 3, 61, 1523] ⟨p2, p2, p2, p2, p2, p2, p3, p61, p1523, trivial⟩ (by decide +kernel)
theorem p18441167 : Nat.Prime 18441167 := luc 18441167 5 [2, 9220583] ⟨p2, p9220583, trivial⟩ (by decide +kernel)
theorem p19674511 : Nat.Prime 19674511 := luc 19674511 3 [2, 3, 5, 97, 6761] ⟨p2, p3, p5, p97, p6761, trivial⟩ (by decide +kernel)
theorem p20009531 : Nat.Prime 20009531 := luc 20009531 2 [2, 5, 2000953] ⟨p2, p5, p2000953, trivial⟩ (by decide +kernel)
theorem p20274521 : Nat.Prime 20274521 := luc 20274521 3 [2, 2, 2, 5, 7, 19, 37, 103] ⟨p2, p2, p2, p5, p7, p19, p37, p103, trivial⟩ (by decide +kernel)
theorem p22413931 : Nat.Prime 22413931 := luc 22413931 2 [2, 3, 5, 7, 11, 31, 313] ⟨p2, p3, p5, p7, p11, p31, p313, trivial⟩ (by decide +kernel)
theorem p23790589 : Nat.Prime 23790589 := luc 23790589 2 [2, 2, 3, 379, 5231] ⟨p2, p2, p3, p379, p5231, trivial⟩ (by decide +kernel)
theorem p24797687 : Nat.Prime 24797687 := luc 24797687 5 [2, 12398843] ⟨p2, p12398843, trivial⟩ (by decide +kernel)
theorem p24899377 : Nat.Prime 24899377 := luc 24899377 5 [2, 2, 2, 2, 3, 518737] ⟨p2, p2, p2, p2, p3, p518737, trivial⟩ (by decide +kernel)
theorem p26203951 : Nat.Prime 26203951 := luc 26203951 3 [2, 3, 3, 5, 5, 58231] ⟨p2, p3, p3, p5, p5, p58231, trivial⟩ (by decide +kernel)
theorem p28721587 : Nat.Prime 28721587 := luc 28721587 3 [2, 3, 239, 20029] ⟨p2, p3, p239, p20029, trivial⟩ (by decide +kernel)
theorem p32267903 : Nat.Prime 32267903 := luc 32267903 5 [2, 41, 61, 6451] ⟨p2, p41, p61, p6451, trivial⟩ (by decide +kernel)
theorem p34746449 : Nat.Prime 34746449 := luc 34746449 3 [2, 2, 2, 2, 11, 197423] ⟨p2, p2, p2, p2, p11, p197423, trivial⟩ (by decide +kernel)
theorem p34947779 : Nat.Prime 34947779 := luc 34947779 2 [2, 17473889] ⟨p2, p17473889, trivial⟩ (by decide +kernel)
theorem p34984217 : Nat.Prime 34984217 := luc 34984217 3 [2, 2, 2, 4373027] ⟨p2, p2, p2, p4373027, trivial⟩ (by decide +kernel)
theorem p35633219 : Nat.Prime 35633219 := luc 35633219 2 [2, 677, 26317] ⟨p2, p677, p26317, trivial⟩ (by decide +kernel)
theorem p36246667 : Nat.Prime 36246667 := luc 36246667 2 [2, 3, 23, 262657] ⟨p2, p3, p23, p262657, trivial⟩ (by decide +kernel)
theorem p36458581 : Nat.Prime 36458581 := luc 36458581 2 [2, 2, 3, 5, 83, 7321] ⟨p2, p2, p3, p5, p83, p7321, trivial⟩ (by decide +kernel)
theorem p37384891 : Nat.Prime 37384891 := luc 37384891 2 [2, 3, 5, 23, 54181] ⟨p2, p3, p5, p23, p54181, trivial⟩ (by decide +kernel)
theorem p38125547 : Nat.Prime 38125547 := luc 38125547 2 [2, 29, 67, 9811] ⟨p2, p29, p67, p9811, trivial⟩ (by decide +kernel)
theorem p40033291 : Nat.Prime 40033291 := luc 40033291 2 [2, 3, 5, 11, 121313] ⟨p2, p3, p5, p11, p121313, trivial⟩ (by decide +kernel)
theorem p40042397 : Nat.Prime 40042397 := luc 40042397 2 [2, 2, 107, 93557] ⟨p2, p2, p107, p93557, trivial⟩ (by decide +kernel)
theorem p40126951 : Nat.Prime 40126951 := luc 40126951 3 [2, 3, 3, 5, 5, 23, 3877] ⟨p2, p3, p3, p5, p5, p23, p3877, trivial⟩ (by decide +kernel)
theorem p42077939 : Nat.Prime 42077939 := luc 42077939 6 [2, 7, 661, 4547] ⟨p2, p7, p661, p4547, trivial⟩ (by decide +kernel)
theorem p43006547 : Nat.Prime 43006547 := luc 43006547 2 [2, 11, 11, 71, 2503] ⟨p2, p11, p11, p71, p2503, trivial⟩ (by decide +kernel)
theorem p43213789 : Nat.Prime 43213789 := luc 43213789 6 [2, 2, 3, 3, 1200383] ⟨p2, p2, p3, p3, p1200383, trivial⟩ (by decide +kernel)
theorem p45442651 : Nat.Prime 45442651 := luc 45442651 3 [2, 3, 5, 5, 11, 27541] ⟨p2, p3, p5, p5, p11, p27541, trivial⟩ (by decide +kernel)
theorem p45980687 : Nat.Prime 45980687 := luc 45980687 5 [2, 79, 233, 1249] ⟨p2, p79, p233, p1249, trivial⟩ (by decide +kernel)
theorem p52596673 : Nat.Prime 52596673 := luc 52596673 5 [2, 2, 2, 2, 2, 2, 3, 273941] ⟨p2, p2, p2, p2, p2, p2, p3, p273941, trivial⟩ (by decide +kernel)
theorem p52674887 : Nat.Prime 52674887 := luc 52674887 5 [2, 11, 2394313] ⟨p2, p11, p2394313, trivial⟩ (by decide +kernel)
theorem p53462957 : Nat.Prime 53462957 := luc 53462957 2 [2, 2, 83, 161033] ⟨p2, p2, p83, p161033, trivial⟩ (by decide +kernel)
theorem p55219447 : Nat.Prime 55219447 := luc 55219447 5 [2, 3, 3, 3067747] ⟨p2, p3, p3, p3067747, trivial⟩ (by decide +kernel)
theorem p55568003 : Nat.Prime 55568003 := luc 55568003 2 [2, 7, 17, 29, 83, 97] ⟨p2, p7, p17, p29, p83, p97, trivial⟩ (by decide +kernel)
theorem p55992061 : Nat.Prime 55992061 := luc 55992061 2 [2, 2, 3, 3, 3, 3, 3, 5, 41, 281] ⟨p2, p2, p3, p3, p3, p3, p3, p5, p41, p281, trivial⟩ (by decide +kernel)
theorem p59717767 : Nat.Prime 59717767 := luc 59717767 3 [2, 3, 9952961] ⟨p2, p3, p9952961, trivial⟩ (by decide +kernel)
theorem p60023389 : Nat.Prime 60023389 := luc 60023389 6 [2, 2, 3, 29, 173, 997] ⟨p2, p2, p3, p29, p173, p997, trivial⟩ (by decide +kernel)
theorem p62601179 : Nat.Prime 62601179 := luc 62601179 2 [2, 41, 763429] ⟨p2, p41, p763429, trivial⟩ (by decide +kernel)
theorem p62999179 : Nat.Prime 62999179 := luc 62999179 2 [2, 3, 11, 17, 56149] ⟨p2, p3, p11, p17, p56149, trivial⟩ (by decide +kernel)
theorem p63580417 : Nat.Prime 63580417 := luc 63580417 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 82787] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p3, p82787, trivial⟩ (by decide +kernel)
theorem p69709399 : Nat.Prime 69709399 := luc 69709399 6 [2, 3, 11, 1056203] ⟨p2, p3, p11, p1056203, trivial⟩ (by decide +kernel)
theorem p73541801 : Nat.Prime 73541801 := luc 73541801 3 [2, 2, 2, 5, 5, 71, 5179] ⟨p2, p2, p2, p5, p5, p71, p5179, trivial⟩ (by decide +kernel)
theorem p74382083 : Nat.Prime 74382083 := luc 74382083 2 [2, 31, 1199711] ⟨p2, p31, p1199711, trivial⟩ (by decide +kernel)
theorem p75269281 : Nat.Prime 75269281 := luc 75269281 7 [2, 2, 2, 2, 2, 3, 5, 191, 821] ⟨p2, p2, p2, p2, p2, p3, p5, p191, p821, trivial⟩ (by decide +kernel)
theorem p77077489 : Nat.Prime 77077489 := luc 77077489 7 [2, 2, 2, 2, 3, 73, 21997] ⟨p2, p2, p2, p2, p3, p73, p21997, trivial⟩ (by decide +kernel)
theorem p79150601 : Nat.Prime 79150601 := luc 79150601 3 [2, 2, 2, 5, 5, 373, 1061] ⟨p2, p2, p2, p5, p5, p373, p1061, trivial⟩ (by decide +kernel)
theorem p84155879 : Nat.Prime 84155879 := luc 84155879 11 [2, 42077939] ⟨p2, p42077939, trivial⟩ (by decide +kernel)
theorem p84561937 : Nat.Prime 84561937 := luc 84561937 5 [2, 2, 2, 2, 3, 439, 4013] ⟨p2, p2, p2, p2, p3, p439, p4013, trivial⟩ (by decide +kernel)
theorem p85533739 : Nat.Prime 85533739 := luc 85533739 7 [2, 3, 127, 112249] ⟨p2, p3, p127, p112249, trivial⟩ (by decide +kernel)
theorem p87278869 : Nat.Prime 87278869 := luc 87278869 2 [2, 2, 3, 3, 821, 2953] ⟨p2, p2, p3, p3, p821, p2953, trivial⟩ (by decide +kernel)
theorem p88144751 : Nat.Prime 88144751 := luc 88144751 13 [2, 5, 5, 5, 352579] ⟨p2, p5, p5, p5, p352579, trivial⟩ (by decide +kernel)
theorem p90926569 : Nat.Prime 90926569 := luc 90926569 7 [2, 2, 2, 3, 3, 1262869] ⟨p2, p2, p2, p3, p3, p1262869, trivial⟩ (by decide +kernel)
theorem p93934889 : Nat.Prime 93934889 := luc 93934889 3 [2, 2, 2, 769, 15269] ⟨p2, p2, p2, p769, p15269, trivial⟩ (by decide +kernel)
theorem p96341911 : Nat.Prime 96341911 := luc 96341911 6 [2, 3, 5, 7, 149, 3079] ⟨p2, p3, p5, p7, p149, p3079, trivial⟩ (by decide +kernel)
theorem p96895681 : Nat.Prime 96895681 := luc 96895681 29 [2, 2, 2, 2, 2, 2, 3, 5, 7, 14419] ⟨p2, p2, p2, p2, p2, p2, p3, p5, p7, p14419, trivial⟩ (by decide +kernel)
theorem p100467379 : Nat.Prime 100467379 := luc 100467379 10 [2, 3, 3, 3, 3, 3, 11, 18793] ⟨p2, p3, p3, p3, p3, p3, p11, p18793, trivial⟩ (by decide +kernel)
theorem p105404447 : Nat.Prime 105404447 := luc 105404447 5 [2, 7, 23, 327343] ⟨p2, p7, p23, p327343, trivial⟩ (by decide +kernel)
theorem p107152271 : Nat.Prime 107152271 := luc 107152271 13 [2, 5, 41, 261347] ⟨p2, p5, p41, p261347, trivial⟩ (by decide +kernel)
theorem p111680857 : Nat.Prime 111680857 := luc 111680857 5 [2, 2, 2, 3, 3, 3, 3, 3, 7, 29, 283] ⟨p2, p2, p2, p3, p3, p3, p3, p3, p7, p29, p283, trivial⟩ (by decide +kernel)
theorem p113237063 : Nat.Prime 113237063 := luc 113237063 5 [2, 7243, 7817] ⟨p2, p7243, p7817, trivial⟩ (by decide +kernel)
theorem p114304163 : Nat.Prime 114304163 := luc 114304163 2 [2, 7, 7, 587, 1987] ⟨p2, p7, p7, p587, p1987, trivial⟩ (by decide +kernel)
theorem p116095241 : Nat.Prime 116095241 := luc 116095241 3 [2, 2, 2, 5, 79, 36739] ⟨p2, p2, p2, p5, p79, p36739, trivial⟩ (by decide +kernel)
theorem p125202359 : Nat.Prime 125202359 := luc 125202359 7 [2, 62601179] ⟨p2, p62601179, trivial⟩ (by decide +kernel)
theorem p126422291 : Nat.Prime 126422291 := luc 126422291 2 [2, 5, 557, 22697] ⟨p2, p5, p557, p22697, trivial⟩ (by decide +kernel)
theorem p131123411 : Nat.Prime 131123411 := luc 131123411 2 [2, 5, 11, 79, 79, 191] ⟨p2, p5, p11, p79, p79, p191, trivial⟩ (by decide +kernel)
theorem p132616717 : Nat.Prime 132616717 := luc 132616717 2 [2, 2, 3, 11051393] ⟨p2, p2, p3, p11051393, trivial⟩ (by decide +kernel)
theorem p132968153 : Nat.Prime 132968153 := luc 132968153 3 [2, 2, 2, 17, 23, 42509] ⟨p2, p2, p2, p17, p23, p42509, trivial⟩ (by decide +kernel)
theorem p143124257 : Nat.Prime 143124257 := luc 143124257 5 [2, 2, 2, 2, 2, 11, 617, 659] ⟨p2, p2, p2, p2, p2, p11, p617, p659, trivial⟩ (by decide +kernel)
theorem p152232793 : Nat.Prime 152232793 := luc 152232793 5 [2, 2, 2, 3, 6343033] ⟨p2, p2, p2, p3, p6343033, trivial⟩ (by decide +kernel)
theorem p153418571 : Nat.Prime 153418571 := luc 153418571 2 [2, 5, 53, 289469] ⟨p2, p5, p53, p289469, trivial⟩ (by decide +kernel)
theorem p156629219 : Nat.Prime 156629219 := luc 156629219 2 [2, 23, 3404983] ⟨p2, p23, p3404983, trivial⟩ (by decide +kernel)
theorem p158479081 : Nat.Prime 158479081 := luc 158479081 13 [2, 2, 2, 3, 5, 43, 30713] ⟨p2, p2, p2, p3, p5, p43, p30713, trivial⟩ (by decide +kernel)
theorem p176133521 : Nat.Prime 176133521 := luc 176133521 3 [2, 2, 2, 2, 5, 2201669] ⟨p2, p2, p2, p2, p5, p2201669, trivial⟩ (by decide +kernel)
theorem p181212487 : Nat.Prime 181212487 := luc 181212487 3 [2, 3, 7, 7, 13, 17, 2789] ⟨p2, p3, p7, p7, p13, p17, p2789, trivial⟩ (by decide +kernel)
theorem p187289033 : Nat.Prime 187289033 := luc 187289033 3 [2, 2, 2, 7, 61, 109, 503] ⟨p2, p2, p2, p7, p61, p109, p503, trivial⟩ (by decide +kernel)
theorem p202594897 : Nat.Prime 202594897 := luc 202594897 5 [2, 2, 2, 2, 3, 3, 7, 200987] ⟨p2, p2, p2, p2, p3, p3, p7, p200987, trivial⟩ (by decide +kernel)
theorem p214445669 : Nat.Prime 214445669 := luc 214445669 2 [2, 2, 443, 121019] ⟨p2, p2, p443, p121019, trivial⟩ (by decide +kernel)
theorem p218901409 : Nat.Prime 218901409 := luc 218901409 7 [2, 2, 2, 2, 2, 3, 11, 207293] ⟨p2, p2, p2, p2, p2, p3, p11, p207293, trivial⟩ (by decide +kernel)
theorem p228953267 : Nat.Prime 228953267 := luc 228953267 2 [2, 41, 271, 10303] ⟨p2, p41, p271, p10303, trivial⟩ (by decide +kernel)
theorem p237418777 : Nat.Prime 237418777 := luc 237418777 5 [2, 2, 2, 3, 3, 3, 3, 3, 7, 73, 239] ⟨p2, p2, p2, p3, p3, p3, p3, p3, p7, p73, p239, trivial⟩ (by decide +kernel)
theorem p248415221 : Nat.Prime 248415221 := luc 248415221 3 [2, 2, 5, 17, 730633] ⟨p2, p2, p5, p17, p730633, trivial⟩ (by decide +kernel)
theorem p248989577 : Nat.Prime 248989577 := luc 248989577 3 [2, 2, 2, 11, 37, 76471] ⟨p2, p2, p2, p11, p37, p76471, trivial⟩ (by decide +kernel)
theorem p256125739 : Nat.Prime 256125739 := luc 256125739 3 [2, 3, 11, 19, 29, 7043] ⟨p2, p3, p11, p19, p29, p7043, trivial⟩ (by decide +kernel)
theorem p266693311 : Nat.Prime 266693311 := luc 266693311 6 [2, 3, 3, 3, 3, 5, 13, 19, 31, 43] ⟨p2, p3, p3, p3, p3, p5, p13, p19, p31, p43, trivial⟩ (by decide +kernel)
theorem p309031633 : Nat.Prime 309031633 := luc 309031633 20 [2, 2, 2, 2, 3, 3, 3, 7, 7, 13, 1123] ⟨p2, p2, p2, p2, p3, p3, p3, p7, p7, p13, p1123, trivial⟩ (by decide +kernel)
theorem p340423201 : Nat.Prime 340423201 := luc 340423201 11 [2, 2, 2, 2, 2, 3, 3, 5, 5, 13, 3637] ⟨p2, p2, p2, p2, p2, p3, p3, p5, p5, p13, p3637, trivial⟩ (by decide +kernel)
theorem p359940803 : Nat.Prime 359940803 := luc 359940803 2 [2, 13, 13843877] ⟨p2, p13, p13843877, trivial⟩ (by decide +kernel)
theorem p366812239 : Nat.Prime 366812239 := luc 366812239 6 [2, 3, 13, 113, 41617] ⟨p2, p3, p13, p113, p41617, trivial⟩ (by decide +kernel)
theorem p401560087 : Nat.Prime 401560087 := luc 401560087 5 [2, 3, 107, 625483] ⟨p2, p3, p107, p625483, trivial⟩ (by decide +kernel)
theorem p409186103 : Nat.Prime 409186103 := luc 409186103 7 [2, 13, 15737927] ⟨p2, p13, p15737927, trivial⟩ (by decide +kernel)
theorem p454678841 : Nat.Prime 454678841 := luc 454678841 3 [2, 2, 2, 5, 7, 7, 11, 21089] ⟨p2, p2, p2, p5, p7, p7, p11, p21089, trivial⟩ (by decide +kernel)
theorem p454931341 : Nat.Prime 454931341 := luc 454931341 2 [2, 2, 3, 5, 67, 113167] ⟨p2, p2, p3, p5, p67, p113167, trivial⟩ (by decide +kernel)
theorem p470484323 : Nat.Prime 470484323 := luc 470484323 2 [2, 7, 11, 3055093] ⟨p2, p7, p11, p3055093, trivial⟩ (by decide +kernel)
theorem p471556933 : Nat.Prime 471556933 := luc 471556933 2 [2, 2, 3, 7, 11, 73, 6991] ⟨p2, p2, p3, p7, p11, p73, p6991, trivial⟩ (by decide +kernel)
theorem p475113649 : Nat.Prime 475113649 := luc 475113649 7 [2, 2, 2, 2, 3, 151, 65551] ⟨p2, p2, p2, p2, p3, p151, p65551, trivial⟩ (by decide +kernel)
theorem p520256017 : Nat.Prime 520256017 := luc 520256017 19 [2, 2, 2, 2, 3, 3, 7, 516127] ⟨p2, p2, p2, p2, p3, p3, p7, p516127, trivial⟩ (by decide +kernel)
theorem p548923847 : Nat.Prime 548923847 := luc 548923847 5 [2, 17, 59, 273641] ⟨p2, p17, p59, p273641, trivial⟩ (by decide +kernel)
theorem p570145889 : Nat.Prime 570145889 := luc 570145889 3 [2, 2, 2, 2, 2, 13, 457, 2999] ⟨p2, p2, p2, p2, p2, p13, p457, p2999, trivial⟩ (by decide +kernel)
theorem p582924863 : Nat.Prime 582924863 := luc 582924863 5 [2, 13, 37, 137, 4423] ⟨p2, p13, p37, p137, p4423, trivial⟩ (by decide +kernel)
theorem p634043363 : Nat.Prime 634043363 := luc 634043363 2 [2, 181, 859, 2039] ⟨p2, p181, p859, p2039, trivial⟩ (by decide +kernel)
theorem p676038683 : Nat.Prime 676038683 := luc 676038683 2 [2, 11, 401, 76631] ⟨p2, p11, p401, p76631, trivial⟩ (by decide +kernel)
theorem p727155731 : Nat.Prime 727155731 := luc 727155731 2 [2, 5, 7, 71, 146309] ⟨p2, p5, p7, p71, p146309, trivial⟩ (by decide +kernel)
theorem p818372207 : Nat.Prime 818372207 := luc 818372207 5 [2, 409186103] ⟨p2, p409186103, trivial⟩ (by decide +kernel)
theorem p846466391 : Nat.Prime 846466391 := luc 846466391 22 [2, 5, 7, 11, 11, 37, 37, 73] ⟨p2, p5, p7, p11, p11, p37, p37, p73, trivial⟩ (by decide +kernel)
theorem p869707841 : Nat.Prime 869707841 := luc 869707841 3 [2, 2, 2, 2, 2, 2, 5, 79, 34403] ⟨p2, p2, p2, p2, p2, p2, p5, p79, p34403, trivial⟩ (by decide +kernel)
theorem p874032457 : Nat.Prime 874032457 := luc 874032457 10 [2, 2, 2, 3, 11, 103, 32143] ⟨p2, p2, p2, p3, p11, p103, p32143, trivial⟩ (by decide +kernel)
theorem p875100329 : Nat.Prime 875100329 := luc 875100329 3 [2, 2, 2, 19, 5757239] ⟨p2, p2, p2, p19, p5757239, trivial⟩ (by decide +kernel)
theorem p940968647 : Nat.Prime 940968647 := luc 940968647 5 [2, 470484323] ⟨p2, p470484323, trivial⟩ (by decide +kernel)
theorem p1000476551 : Nat.Prime 1000476551 := luc 1000476551 7 [2, 5, 5, 20009531] ⟨p2, p5, p5, p20009531, trivial⟩ (by decide +kernel)
theorem p1065479797 : Nat.Prime 1065479797 := luc 1065479797 2 [2, 2, 3, 3, 19, 31, 109, 461] ⟨p2, p2, p3, p3, p19, p31, p109, p461, trivial⟩ (by decide +kernel)
theorem p1253033753 : Nat.Prime 1253033753 := luc 1253033753 3 [2, 2, 2, 156629219] ⟨p2, p2, p2, p156629219, trivial⟩ (by decide +kernel)
theorem p1393142893 : Nat.Prime 1393142893 := luc 1393142893 2 [2, 2, 3, 116095241] ⟨p2, p2, p3, p116095241, trivial⟩ (by decide +kernel)
theorem p1401153619 : Nat.Prime 1401153619 := luc 1401153619 2 [2, 3, 29, 71, 113417] ⟨p2, p3, p29, p71, p113417, trivial⟩ (by decide +kernel)
theorem p1472711963 : Nat.Prime 1472711963 := luc 1472711963 2 [2, 37, 71, 280303] ⟨p2, p37, p71, p280303, trivial⟩ (by decide +kernel)
theorem p1472769983 : Nat.Prime 1472769983 := luc 1472769983 5 [2, 79, 647, 14407] ⟨p2, p79, p647, p14407, trivial⟩ (by decide +kernel)
theorem p1556642023 : Nat.Prime 1556642023 := luc 1556642023 3 [2, 3, 13, 37, 541, 997] ⟨p2, p3, p13, p37, p541, p997, trivial⟩ (by decide +kernel)
theorem p1573480933 : Nat.Prime 1573480933 := luc 1573480933 2 [2, 2, 3, 131123411] ⟨p2, p2, p3, p131123411, trivial⟩ (by decide +kernel)
theorem p1583012021 : Nat.Prime 1583012021 := luc 1583012021 2 [2, 2, 5, 79150601] ⟨p2, p2, p5, p79150601, trivial⟩ (by decide +kernel)
theorem p1591732403 : Nat.Prime 1591732403 := luc 1591732403 2 [2, 13, 127, 482051] ⟨p2, p13, p127, p482051, trivial⟩ (by decide +kernel)
theorem p1630259219 : Nat.Prime 1630259219 := luc 1630259219 2 [2, 7, 4651, 25037] ⟨p2, p7, p4651, p25037, trivial⟩ (by decide +kernel)
theorem p1763977013 : Nat.Prime 1763977013 := luc 1763977013 2 [2, 2, 7, 62999179] ⟨p2, p2, p7, p62999179, trivial⟩ (by decide +kernel)
theorem p1926093649 : Nat.Prime 1926093649 := luc 1926093649 22 [2, 2, 2, 2, 3, 40126951] ⟨p2, p2, p2, p2, p3, p40126951, trivial⟩ (by decide +kernel)
theorem p2025948971 : Nat.Prime 2025948971 := luc 2025948971 2 [2, 5, 202594897] ⟨p2, p5, p202594897, trivial⟩ (by decide +kernel)
theorem p2039187173 : Nat.Prime 2039187173 := luc 2039187173 2 [2, 2, 11, 101, 458863] ⟨p2, p2, p11, p101, p458863, trivial⟩ (by decide +kernel)
theorem p2100869413 : Nat.Prime 2100869413 := luc 2100869413 2 [2, 2, 3, 691, 253361] ⟨p2, p2, p3, p691, p253361, trivial⟩ (by decide +kernel)
theorem p2261505307 : Nat.Prime 2261505307 := luc 2261505307 2 [2, 3, 41, 137, 67103] ⟨p2, p3, p41, p137, p67103, trivial⟩ (by decide +kernel)
theorem p2506067507 : Nat.Prime 2506067507 := luc 2506067507 2 [2, 1253033753] ⟨p2, p1253033753, trivial⟩ (by decide +kernel)
theorem p2595165409 : Nat.Prime 2595165409 := luc 2595165409 13 [2, 2, 2, 2, 2, 3, 3, 11, 11, 74471] ⟨p2, p2, p2, p2, p2, p3, p3, p11, p11, p74471, trivial⟩ (by decide +kernel)
theorem p2945539967 : Nat.Prime 2945539967 := luc 2945539967 5 [2, 1472769983] ⟨p2, p1472769983, trivial⟩ (by decide +kernel)
theorem p3161309803 : Nat.Prime 3161309803 := luc 3161309803 11 [2, 3, 7, 75269281] ⟨p2, p3, p7, p75269281, trivial⟩ (by decide +kernel)
theorem p3260518439 : Nat.Prime 3260518439 := luc 3260518439 17 [2, 1630259219] ⟨p2, p1630259219, trivial⟩ (by decide +kernel)
theorem p3277848383 : Nat.Prime 3277848383 := luc 3277848383 5 [2, 17491, 93701] ⟨p2, p17491, p93701, trivial⟩ (by decide +kernel)
theorem p3340988549 : Nat.Prime 3340988549 := luc 3340988549 2 [2, 2, 6133, 136189] ⟨p2, p2, p6133, p136189, trivial⟩ (by decide +kernel)
theorem p3461430521 : Nat.Prime 3461430521 := luc 3461430521 11 [2, 2, 2, 5, 17, 5090339] ⟨p2, p2, p2, p5, p17, p5090339, trivial⟩ (by decide +kernel)
theorem p3640027067 : Nat.Prime 3640027067 := luc 3640027067 2 [2, 13, 59, 1123, 2113] ⟨p2, p13, p59, p1123, p2113, trivial⟩ (by decide +kernel)
theorem p4078374347 : Nat.Prime 4078374347 := luc 4078374347 2 [2, 2039187173] ⟨p2, p2039187173, trivial⟩ (by decide +kernel)
theorem p4104919921 : Nat.Prime 4104919921 := luc 4104919921 17 [2, 2, 2, 2, 3, 5, 1699, 10067] ⟨p2, p2, p2, p2, p3, p5, p1699, p10067, trivial⟩ (by decide +kernel)
theorem p4337938351 : Nat.Prime 4337938351 := luc 4337938351 12 [2, 3, 3, 5, 5, 9639863] ⟨p2, p3, p3, p5, p5, p9639863, trivial⟩ (by decide +kernel)
theorem p5226205969 : Nat.Prime 5226205969 := luc 5226205969 7 [2, 2, 2, 2, 3, 3, 3, 19, 636721] ⟨p2, p2, p2, p2, p3, p3, p3, p19, p636721, trivial⟩ (by decide +kernel)
theorem p5295009673 : Nat.Prime 5295009673 := luc 5295009673 5 [2, 2, 2, 3, 3, 73541801] ⟨p2, p2, p2, p3, p3, p73541801, trivial⟩ (by decide +kernel)
theorem p6061032881 : Nat.Prime 6061032881 := luc 6061032881 6 [2, 2, 2, 2, 5, 7, 823, 13151] ⟨p2, p2, p2, p2, p5, p7, p823, p13151, trivial⟩ (by decide +kernel)
theorem p6462200597 : Nat.Prime 6462200597 := luc 6462200597 2 [2, 2, 109, 677, 21893] ⟨p2, p2, p109, p677, p21893, trivial⟩ (by decide +kernel)
theorem p6827372611 : Nat.Prime 6827372611 := luc 6827372611 2 [2, 3, 5, 11927, 19081] ⟨p2, p3, p5, p11927, p19081, trivial⟩ (by decide +kernel)
theorem p7787105281 : Nat.Prime 7787105281 := luc 7787105281 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 168991] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p3, p5, p168991, trivial⟩ (by decide +kernel)
theorem p8016510163 : Nat.Prime 8016510163 := luc 8016510163 2 [2, 3, 31, 31, 47, 29581] ⟨p2, p3, p31, p31, p47, p29581, trivial⟩ (by decide +kernel)
theorem p8152486669 : Nat.Prime 8152486669 := luc 8152486669 2 [2, 2, 3, 3, 103, 811, 2711] ⟨p2, p2, p3, p3, p103, p811, p2711, trivial⟩ (by decide +kernel)
theorem p8465795141 : Nat.Prime 8465795141 := luc 8465795141 7 [2, 2, 5, 11, 1087, 35401] ⟨p2, p2, p5, p11, p1087, p35401, trivial⟩ (by decide +kernel)
theorem p8547075973 : Nat.Prime 8547075973 := luc 8547075973 6 [2, 2, 3, 3, 237418777] ⟨p2, p2, p3, p3, p237418777, trivial⟩ (by decide +kernel)
theorem p8594921831 : Nat.Prime 8594921831 := luc 8594921831 22 [2, 5, 11, 139, 659, 853] ⟨p2, p5, p11, p139, p659, p853, trivial⟩ (by decide +kernel)
theorem p8724441379 : Nat.Prime 8724441379 := luc 8724441379 11 [2, 3, 17, 85533739] ⟨p2, p3, p17, p85533739, trivial⟩ (by decide +kernel)
theorem p9317184853 : Nat.Prime 9317184853 := luc 9317184853 2 [2, 2, 3, 9787, 79333] ⟨p2, p2, p3, p9787, p79333, trivial⟩ (by decide +kernel)
theorem p9657964219 : Nat.Prime 9657964219 := luc 9657964219 13 [2, 3, 7, 2707, 84947] ⟨p2, p3, p7, p2707, p84947, trivial⟩ (by decide +kernel)
theorem p9706874509 : Nat.Prime 9706874509 := luc 9706874509 6 [2, 2, 3, 3, 19, 67, 211811] ⟨p2, p2, p3, p3, p19, p67, p211811, trivial⟩ (by decide +kernel)
theorem p10617423493 : Nat.Prime 10617423493 := luc 10617423493 2 [2, 2, 3, 13, 31, 251, 8747] ⟨p2, p2, p3, p13, p31, p251, p8747, trivial⟩ (by decide +kernel)
theorem p11453281207 : Nat.Prime 11453281207 := luc 11453281207 3 [2, 3, 19, 100467379] ⟨p2, p3, p19, p100467379, trivial⟩ (by decide +kernel)
theorem p11524740137 : Nat.Prime 11524740137 := luc 11524740137 3 [2, 2, 2, 7, 13, 523, 30269] ⟨p2, p2, p2, p7, p13, p523, p30269, trivial⟩ (by decide +kernel)
theorem p17210900297 : Nat.Prime 17210900297 := luc 17210900297 3 [2, 2, 2, 41, 47, 1116431] ⟨p2, p2, p2, p41, p47, p1116431, trivial⟩ (by decide +kernel)
theorem p21761323267 : Nat.Prime 21761323267 := luc 21761323267 3 [2, 3, 47, 113, 682901] ⟨p2, p3, p47, p113, p682901, trivial⟩ (by decide +kernel)
theorem p22357369891 : Nat.Prime 22357369891 := luc 22357369891 3 [2, 3, 3, 5, 248415221] ⟨p2, p3, p3, p5, p248415221, trivial⟩ (by decide +kernel)
theorem p23752985183 : Nat.Prime 23752985183 := luc 23752985183 5 [2, 41, 1847, 156833] ⟨p2, p41, p1847, p156833, trivial⟩ (by decide +kernel)
theorem p24871824017 : Nat.Prime 24871824017 := luc 24871824017 3 [2, 2, 2, 2, 13, 29, 43, 95891] ⟨p2, p2, p2, p2, p13, p29, p43, p95891, trivial⟩ (by decide +kernel)
theorem p25096730423 : Nat.Prime 25096730423 := luc 25096730423 5 [2, 67, 187289033] ⟨p2, p67, p187289033, trivial⟩ (by decide +kernel)
theorem p26348344657 : Nat.Prime 26348344657 := luc 26348344657 5 [2, 2, 2, 2, 3, 548923847] ⟨p2, p2, p2, p2, p3, p548923847, trivial⟩ (by decide +kernel)
theorem p26723946869 : Nat.Prime 26723946869 := luc 26723946869 2 [2, 2, 59, 113237063] ⟨p2, p2, p59, p113237063, trivial⟩ (by decide +kernel)
theorem p28336170871 : Nat.Prime 28336170871 := luc 28336170871 3 [2, 3, 3, 3, 3, 5, 7, 827, 6043] ⟨p2, p3, p3, p3, p3, p5, p7, p827, p6043, trivial⟩ (by decide +kernel)
theorem p29353347173 : Nat.Prime 29353347173 := luc 29353347173 2 [2, 2, 20407, 359599] ⟨p2, p2, p20407, p359599, trivial⟩ (by decide +kernel)
theorem p30373254253 : Nat.Prime 30373254253 := luc 30373254253 2 [2, 2, 3, 3, 11, 641, 119657] ⟨p2, p2, p3, p3, p11, p641, p119657, trivial⟩ (by decide +kernel)
theorem p30542844559 : Nat.Prime 30542844559 := luc 30542844559 3 [2, 3, 53, 8663, 11087] ⟨p2, p3, p53, p8663, p11087, trivial⟩ (by decide +kernel)
theorem p30745988873 : Nat.Prime 30745988873 := luc 30745988873 3 [2, 2, 2, 47, 1033, 79159] ⟨p2, p2, p2, p47, p1033, p79159, trivial⟩ (by decide +kernel)
theorem p32728116521 : Nat.Prime 32728116521 := luc 32728116521 3 [2, 2, 2, 5, 11, 74382083] ⟨p2, p2, p2, p5, p11, p74382083, trivial⟩ (by decide +kernel)
theorem p34486831789 : Nat.Prime 34486831789 := luc 34486831789 13 [2, 2, 3, 17, 89, 1899473] ⟨p2, p2, p3, p17, p89, p1899473, trivial⟩ (by decide +kernel)
theorem p36261446269 : Nat.Prime 36261446269 := luc 36261446269 2 [2, 2, 3, 19, 3631, 43801] ⟨p2, p2, p3, p19, p3631, p43801, trivial⟩ (by decide +kernel)
theorem p38514554093 : Nat.Prime 38514554093 := luc 38514554093 3 [2, 2, 7, 7, 2309, 85103] ⟨p2, p2, p7, p7, p2309, p85103, trivial⟩ (by decide +kernel)
theorem p41729851313 : Nat.Prime 41729851313 := luc 41729851313 3 [2, 2, 2, 2, 17, 153418571] ⟨p2, p2, p2, p2, p17, p153418571, trivial⟩ (by decide +kernel)
theorem p43043214197 : Nat.Prime 43043214197 := luc 43043214197 2 [2, 2, 47, 228953267] ⟨p2, p2, p47, p228953267, trivial⟩ (by decide +kernel)
theorem p46805930531 : Nat.Prime 46805930531 := luc 46805930531 2 [2, 5, 103, 45442651] ⟨p2, p5, p103, p45442651, trivial⟩ (by decide +kernel)
theorem p50712896323 : Nat.Prime 50712896323 := luc 50712896323 2 [2, 3, 3, 11, 256125739] ⟨p2, p3, p3, p11, p256125739, trivial⟩ (by decide +kernel)
theorem p54955869953 : Nat.Prime 54955869953 := luc 54955869953 3 [2, 2, 2, 2, 2, 2, 2, 2, 19, 41, 275573] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p19, p41, p275573, trivial⟩ (by decide +kernel)
theorem p55565044243 : Nat.Prime 55565044243 := luc 55565044243 2 [2, 3, 31, 191, 1564067] ⟨p2, p3, p31, p191, p1564067, trivial⟩ (by decide +kernel)
theorem p57488152069 : Nat.Prime 57488152069 := luc 57488152069 2 [2, 2, 3, 3, 17, 93934889] ⟨p2, p2, p3, p3, p17, p93934889, trivial⟩ (by decide +kernel)
theorem p57860072423 : Nat.Prime 57860072423 := luc 57860072423 5 [2, 60659, 476929] ⟨p2, p60659, p476929, trivial⟩ (by decide +kernel)
theorem p66819770981 : Nat.Prime 66819770981 := luc 66819770981 2 [2, 2, 5, 3340988549] ⟨p2, p2, p5, p3340988549, trivial⟩ (by decide +kernel)
theorem p87244413791 : Nat.Prime 87244413791 := luc 87244413791 13 [2, 5, 8724441379] ⟨p2, p5, p8724441379, trivial⟩ (by decide +kernel)
theorem p97361035487 : Nat.Prime 97361035487 := luc 97361035487 5 [2, 11, 13, 340423201] ⟨p2, p11, p13, p340423201, trivial⟩ (by decide +kernel)
theorem p111389088649 : Nat.Prime 111389088649 := luc 111389088649 17 [2, 2, 2, 3, 31, 9661, 15497] ⟨p2, p2, p2, p3, p31, p9661, p15497, trivial⟩ (by decide +kernel)
theorem p120291240337 : Nat.Prime 120291240337 := luc 120291240337 5 [2, 2, 2, 2, 3, 2506067507] ⟨p2, p2, p2, p2, p3, p2506067507, trivial⟩ (by decide +kernel)
theorem p122865094171 : Nat.Prime 122865094171 := luc 122865094171 3 [2, 3, 3, 5, 7, 13, 673, 22291] ⟨p2, p3, p3, p5, p7, p13, p673, p22291, trivial⟩ (by decide +kernel)
theorem p123831776657 : Nat.Prime 123831776657 := luc 123831776657 3 [2, 2, 2, 2, 7, 29, 38125547] ⟨p2, p2, p2, p2, p7, p29, p38125547, trivial⟩ (by decide +kernel)
theorem p131766480509 : Nat.Prime 131766480509 := luc 131766480509 2 [2, 2, 13, 43, 163, 361531] ⟨p2, p2, p13, p43, p163, p361531, trivial⟩ (by decide +kernel)
theorem p136753215569 : Nat.Prime 136753215569 := luc 136753215569 3 [2, 2, 2, 2, 8547075973] ⟨p2, p2, p2, p2, p8547075973, trivial⟩ (by decide +kernel)
theorem p145045785077 : Nat.Prime 145045785077 := luc 145045785077 2 [2, 2, 36261446269] ⟨p2, p2, p36261446269, trivial⟩ (by decide +kernel)
theorem p155709924541 : Nat.Prime 155709924541 := luc 155709924541 6 [2, 2, 3, 5, 2595165409] ⟨p2, p2, p3, p5, p2595165409, trivial⟩ (by decide +kernel)
theorem p161661790723 : Nat.Prime 161661790723 := luc 161661790723 2 [2, 3, 127, 3313, 64037] ⟨p2, p3, p127, p3313, p64037, trivial⟩ (by decide +kernel)
theorem p172679741999 : Nat.Prime 172679741999 := luc 172679741999 7 [2, 29, 31, 37, 401, 6473] ⟨p2, p29, p31, p37, p401, p6473, trivial⟩ (by decide +kernel)
theorem p173843355943 : Nat.Prime 173843355943 := luc 173843355943 3 [2, 3, 3, 9657964219] ⟨p2, p3, p3, p9657964219, trivial⟩ (by decide +kernel)
theorem p181200101821 : Nat.Prime 181200101821 := luc 181200101821 2 [2, 2, 3, 5, 281, 10747337] ⟨p2, p2, p3, p5, p281, p10747337, trivial⟩ (by decide +kernel)
theorem p185225296939 : Nat.Prime 185225296939 := luc 185225296939 2 [2, 3, 11, 11, 13457, 18959] ⟨p2, p3, p11, p11, p13457, p18959, trivial⟩ (by decide +kernel)
theorem p208732306631 : Nat.Prime 208732306631 := luc 208732306631 7 [2, 5, 2477, 8426819] ⟨p2, p5, p2477, p8426819, trivial⟩ (by decide +kernel)
theorem p211800386921 : Nat.Prime 211800386921 := luc 211800386921 3 [2, 2, 2, 5, 5295009673] ⟨p2, p2, p2, p5, p5295009673, trivial⟩ (by decide +kernel)
theorem p220749477401 : Nat.Prime 220749477401 := luc 220749477401 3 [2, 2, 2, 5, 5, 5897, 187171] ⟨p2, p2, p2, p5, p5, p5897, p187171, trivial⟩ (by decide +kernel)
theorem p243277891463 : Nat.Prime 243277891463 := luc 243277891463 5 [2, 139, 875100329] ⟨p2, p139, p875100329, trivial⟩ (by decide +kernel)
theorem p259243242431 : Nat.Prime 259243242431 := luc 259243242431 23 [2, 5, 463, 55992061] ⟨p2, p5, p463, p55992061, trivial⟩ (by decide +kernel)
theorem p261170556071 : Nat.Prime 261170556071 := luc 261170556071 19 [2, 5, 89, 2677, 109619] ⟨p2, p5, p89, p2677, p109619, trivial⟩ (by decide +kernel)
theorem p307480551019 : Nat.Prime 307480551019 := luc 307480551019 10 [2, 3, 433, 10733, 11027] ⟨p2, p3, p433, p10733, p11027, trivial⟩ (by decide +kernel)
theorem p374438902249 : Nat.Prime 374438902249 := luc 374438902249 17 [2, 2, 2, 3, 3, 59, 88144751] ⟨p2, p2, p2, p3, p3, p59, p88144751, trivial⟩ (by decide +kernel)
theorem p382617218567 : Nat.Prime 382617218567 := luc 382617218567 5 [2, 11, 23, 6269, 120619] ⟨p2, p11, p23, p6269, p120619, trivial⟩ (by decide +kernel)
theorem p443299932571 : Nat.Prime 443299932571 := luc 443299932571 2 [2, 3, 5, 11, 1367, 982687] ⟨p2, p3, p5, p11, p1367, p982687, trivial⟩ (by decide +kernel)
theorem p447501514741 : Nat.Prime 447501514741 := luc 447501514741 2 [2, 2, 3, 5, 7, 1065479797] ⟨p2, p2, p3, p5, p7, p1065479797, trivial⟩ (by decide +kernel)
theorem p574522792079 : Nat.Prime 574522792079 := luc 574522792079 11 [2, 59, 163, 1621, 18427] ⟨p2, p59, p163, p1621, p18427, trivial⟩ (by decide +kernel)
theorem p632360271769 : Nat.Prime 632360271769 := luc 632360271769 13 [2, 2, 2, 3, 26348344657] ⟨p2, p2, p2, p3, p26348344657, trivial⟩ (by decide +kernel)
theorem p703360724887 : Nat.Prime 703360724887 := luc 703360724887 5 [2, 3, 3, 3, 23, 4027, 140629] ⟨p2, p3, p3, p3, p23, p4027, p140629, trivial⟩ (by decide +kernel)
theorem p803058329407 : Nat.Prime 803058329407 := luc 803058329407 3 [2, 3, 61, 15413, 142357] ⟨p2, p3, p61, p15413, p142357, trivial⟩ (by decide +kernel)
theorem p870550825087 : Nat.Prime 870550825087 := luc 870550825087 3 [2, 3, 3, 37, 8287, 157733] ⟨p2, p3, p3, p37, p8287, p157733, trivial⟩ (by decide +kernel)
theorem p936681709507 : Nat.Prime 936681709507 := luc 936681709507 3 [2, 3, 53, 2945539967] ⟨p2, p3, p53, p2945539967, trivial⟩ (by decide +kernel)
theorem p968731666127 : Nat.Prime 968731666127 := luc 968731666127 5 [2, 7, 761, 90926569] ⟨p2, p7, p761, p90926569, trivial⟩ (by decide +kernel)
theorem p995542169387 : Nat.Prime 995542169387 := luc 995542169387 2 [2, 7829, 63580417] ⟨p2, p7829, p63580417, trivial⟩ (by decide +kernel)
theorem p1042559318623 : Nat.Prime 1042559318623 := luc 1042559318623 3 [2, 3, 31, 1187, 4722121] ⟨p2, p3, p31, p1187, p4722121, trivial⟩ (by decide +kernel)
theorem p1061096893553 : Nat.Prime 1061096893553 := luc 1061096893553 3 [2, 2, 2, 2, 1201, 55219447] ⟨p2, p2, p2, p2, p1201, p55219447, trivial⟩ (by decide +kernel)
theorem p1125806793851 : Nat.Prime 1125806793851 := luc 1125806793851 2 [2, 5, 5, 17, 19, 69709399] ⟨p2, p5, p5, p17, p19, p69709399, trivial⟩ (by decide +kernel)
theorem p1131675607079 : Nat.Prime 1131675607079 := luc 1131675607079 17 [2, 331, 6151, 277919] ⟨p2, p331, p6151, p277919, trivial⟩ (by decide +kernel)
theorem p1230529633943 : Nat.Prime 1230529633943 := luc 1230529633943 5 [2, 7, 1303, 2819, 23929] ⟨p2, p7, p1303, p2819, p23929, trivial⟩ (by decide +kernel)
theorem p1377038133461 : Nat.Prime 1377038133461 := luc 1377038133461 3 [2, 2, 5, 11, 619, 1613, 6269] ⟨p2, p2, p5, p11, p619, p1613, p6269, trivial⟩ (by decide +kernel)
theorem p1555888171777 : Nat.Prime 1555888171777 := luc 1555888171777 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 337, 6011561] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p3, p337, p6011561, trivial⟩ (by decide +kernel)
theorem p1733644873199 : Nat.Prime 1733644873199 := luc 1733644873199 7 [2, 7, 123831776657] ⟨p2, p7, p123831776657, trivial⟩ (by decide +kernel)
theorem p1761156867397 : Nat.Prime 1761156867397 := luc 1761156867397 2 [2, 2, 3, 17, 43261, 199559] ⟨p2, p2, p3, p17, p43261, p199559, trivial⟩ (by decide +kernel)
theorem p1854474369497 : Nat.Prime 1854474369497 := luc 1854474369497 3 [2, 2, 2, 7, 7, 19, 248989577] ⟨p2, p2, p2, p7, p7, p19, p248989577, trivial⟩ (by decide +kernel)
theorem p1933946934119 : Nat.Prime 1933946934119 := luc 1933946934119 7 [2, 497729, 1942771] ⟨p2, p497729, p1942771, trivial⟩ (by decide +kernel)
theorem p2086120271317 : Nat.Prime 2086120271317 := luc 2086120271317 2 [2, 2, 3, 173843355943] ⟨p2, p2, p3, p173843355943, trivial⟩ (by decide +kernel)
theorem p2137768666471 : Nat.Prime 2137768666471 := luc 2137768666471 6 [2, 3, 3, 5, 23752985183] ⟨p2, p3, p3, p5, p23752985183, trivial⟩ (by decide +kernel)
theorem p2143681323869 : Nat.Prime 2143681323869 := luc 2143681323869 2 [2, 2, 7, 17, 1667, 2701579] ⟨p2, p2, p7, p17, p1667, p2701579, trivial⟩ (by decide +kernel)
theorem p2478355947377 : Nat.Prime 2478355947377 := luc 2478355947377 3 [2, 2, 2, 2, 19, 8152486669] ⟨p2, p2, p2, p2, p19, p8152486669, trivial⟩ (by decide +kernel)
theorem p2631418169923 : Nat.Prime 2631418169923 := luc 2631418169923 2 [2, 3, 3, 8641, 16918169] ⟨p2, p3, p3, p8641, p16918169, trivial⟩ (by decide +kernel)
theorem p2692167274171 : Nat.Prime 2692167274171 := luc 2692167274171 7 [2, 3, 3, 5, 11, 19, 143124257] ⟨p2, p3, p3, p5, p11, p19, p143124257, trivial⟩ (by decide +kernel)
theorem p3108235355983 : Nat.Prime 3108235355983 := luc 3108235355983 5 [2, 3, 3, 172679741999] ⟨p2, p3, p3, p172679741999, trivial⟩ (by decide +kernel)
theorem p3362961876683 : Nat.Prime 3362961876683 := luc 3362961876683 2 [2, 67, 25096730423] ⟨p2, p67, p25096730423, trivial⟩ (by decide +kernel)
theorem p3947523899411 : Nat.Prime 3947523899411 := luc 3947523899411 2 [2, 5, 7, 13, 4337938351] ⟨p2, p5, p7, p13, p4337938351, trivial⟩ (by decide +kernel)
theorem p4311047971367 : Nat.Prime 4311047971367 := luc 4311047971367 5 [2, 757297, 2846339] ⟨p2, p757297, p2846339, trivial⟩ (by decide +kernel)
theorem p4475015147411 : Nat.Prime 4475015147411 := luc 4475015147411 6 [2, 5, 447501514741] ⟨p2, p5, p447501514741, trivial⟩ (by decide +kernel)
theorem p4789135585973 : Nat.Prime 4789135585973 := luc 4789135585973 2 [2, 2, 211, 241, 3769, 6247] ⟨p2, p2, p211, p241, p3769, p6247, trivial⟩ (by decide +kernel)
theorem p4866771312527 : Nat.Prime 4866771312527 := luc 4866771312527 5 [2, 19, 37, 3461430521] ⟨p2, p19, p37, p3461430521, trivial⟩ (by decide +kernel)
theorem p4888424081309 : Nat.Prime 4888424081309 := luc 4888424081309 2 [2, 2, 17, 439, 1297, 126257] ⟨p2, p2, p17, p439, p1297, p126257, trivial⟩ (by decide +kernel)
theorem p4993012846853 : Nat.Prime 4993012846853 := luc 4993012846853 2 [2, 2, 29, 43043214197] ⟨p2, p2, p29, p43043214197, trivial⟩ (by decide +kernel)
theorem p5337958955359 : Nat.Prime 5337958955359 := luc 5337958955359 6 [2, 3, 71, 313, 40033291] ⟨p2, p3, p71, p313, p40033291, trivial⟩ (by decide +kernel)
theorem p5375462891593 : Nat.Prime 5375462891593 := luc 5375462891593 5 [2, 2, 2, 3, 71, 2311, 1365043] ⟨p2, p2, p2, p3, p71, p2311, p1365043, trivial⟩ (by decide +kernel)
theorem p5673912121403 : Nat.Prime 5673912121403 := luc 5673912121403 2 [2, 7, 19, 41, 520256017] ⟨p2, p7, p19, p41, p520256017, trivial⟩ (by decide +kernel)
theorem p5723036269781 : Nat.Prime 5723036269781 := luc 5723036269781 2 [2, 2, 5, 17, 37, 454931341] ⟨p2, p2, p5, p17, p37, p454931341, trivial⟩ (by decide +kernel)
theorem p5889894689759 : Nat.Prime 5889894689759 := luc 5889894689759 11 [2, 53, 55565044243] ⟨p2, p53, p55565044243, trivial⟩ (by decide +kernel)
theorem p6955957188049 : Nat.Prime 6955957188049 := luc 6955957188049 17 [2, 2, 2, 2, 3, 11, 11, 101, 11857931] ⟨p2, p2, p2, p2, p3, p11, p11, p101, p11857931, trivial⟩ (by decide +kernel)
theorem p7037584777777 : Nat.Prime 7037584777777 := luc 7037584777777 5 [2, 2, 2, 2, 3, 7, 8779, 2385829] ⟨p2, p2, p2, p2, p3, p7, p8779, p2385829, trivial⟩ (by decide +kernel)
theorem p8388845487629 : Nat.Prime 8388845487629 := luc 8388845487629 2 [2, 2, 443, 1613, 2934973] ⟨p2, p2, p443, p1613, p2934973, trivial⟩ (by decide +kernel)
theorem p8717076737693 : Nat.Prime 8717076737693 := luc 8717076737693 2 [2, 2, 36307, 60023389] ⟨p2, p2, p36307, p60023389, trivial⟩ (by decide +kernel)
theorem p8754040067809 : Nat.Prime 8754040067809 := luc 8754040067809 23 [2, 2, 2, 2, 2, 3, 7, 293, 461, 96443] ⟨p2, p2, p2, p2, p2, p3, p7, p293, p461, p96443, trivial⟩ (by decide +kernel)
theorem p9578271171947 : Nat.Prime 9578271171947 := luc 9578271171947 2 [2, 4789135585973] ⟨p2, p4789135585973, trivial⟩ (by decide +kernel)
theorem p9761276717077 : Nat.Prime 9761276717077 := luc 9761276717077 2 [2, 2, 3, 73, 89, 125202359] ⟨p2, p2, p3, p73, p89, p125202359, trivial⟩ (by decide +kernel)
theorem p28150339111109 : Nat.Prime 28150339111109 := luc 28150339111109 2 [2, 2, 7037584777777] ⟨p2, p2, p7037584777777, trivial⟩ (by decide +kernel)
theorem p30598672261831 : Nat.Prime 30598672261831 := luc 30598672261831 3 [2, 3, 5, 31, 109, 199, 353, 4297] ⟨p2, p3, p5, p31, p109, p199, p353, p4297, trivial⟩ (by decide +kernel)
theorem p41938448151227 : Nat.Prime 41938448151227 := luc 41938448151227 2 [2, 11, 79, 137, 176133521] ⟨p2, p11, p79, p137, p176133521, trivial⟩ (by decide +kernel)
theorem p47676620593853 : Nat.Prime 47676620593853 := luc 47676620593853 3 [2, 2, 17, 29, 157, 233, 389, 1699] ⟨p2, p2, p17, p29, p157, p233, p389, p1699, trivial⟩ (by decide +kernel)
theorem p49468404320039 : Nat.Prime 49468404320039 := luc 49468404320039 11 [2, 11, 53, 479, 1559, 56813] ⟨p2, p11, p53, p479, p1559, p56813, trivial⟩ (by decide +kernel)
theorem p60911300176799 : Nat.Prime 60911300176799 := luc 60911300176799 7 [2, 19, 79, 337, 3823, 15749] ⟨p2, p19, p79, p337, p3823, p15749, trivial⟩ (by decide +kernel)
theorem p68405199247573 : Nat.Prime 68405199247573 := luc 68405199247573 2 [2, 2, 3, 11, 14813, 34984217] ⟨p2, p2, p3, p11, p14813, p34984217, trivial⟩ (by decide +kernel)
theorem p76515529068529 : Nat.Prime 76515529068529 := luc 76515529068529 7 [2, 2, 2, 2, 3, 11, 11, 11, 101, 11857931] ⟨p2, p2, p2, p2, p3, p11, p11, p11, p101, p11857931, trivial⟩ (by decide +kernel)
theorem p78383981139119 : Nat.Prime 78383981139119 := luc 78383981139119 13 [2, 57973, 676038683] ⟨p2, p57973, p676038683, trivial⟩ (by decide +kernel)
theorem p86843658631001 : Nat.Prime 86843658631001 := luc 86843658631001 3 [2, 2, 2, 5, 5, 5, 191, 454678841] ⟨p2, p2, p2, p5, p5, p5, p191, p454678841, trivial⟩ (by decide +kernel)
theorem p102566769776903 : Nat.Prime 102566769776903 := luc 102566769776903 5 [2, 1171, 67631, 647551] ⟨p2, p1171, p67631, p647551, trivial⟩ (by decide +kernel)
theorem p117482027515219 : Nat.Prime 117482027515219 := luc 117482027515219 2 [2, 3, 3, 107, 457, 7757, 17207] ⟨p2, p3, p3, p107, p457, p7757, p17207, trivial⟩ (by decide +kernel)
theorem p133254094507217 : Nat.Prime 133254094507217 := luc 133254094507217 3 [2, 2, 2, 2, 71, 36887, 3180013] ⟨p2, p2, p2, p2, p71, p36887, p3180013, trivial⟩ (by decide +kernel)
theorem p204260836370509 : Nat.Prime 204260836370509 := luc 204260836370509 2 [2, 2, 3, 3, 5673912121403] ⟨p2, p2, p3, p3, p5673912121403, trivial⟩ (by decide +kernel)
theorem p255056706797699 : Nat.Prime 255056706797699 := luc 255056706797699 2 [2, 13, 397, 6131, 4030339] ⟨p2, p13, p397, p6131, p4030339, trivial⟩ (by decide +kernel)
theorem p275782918535027 : Nat.Prime 275782918535027 := luc 275782918535027 2 [2, 7, 47, 719, 582924863] ⟨p2, p7, p47, p719, p582924863, trivial⟩ (by decide +kernel)
theorem p292185929359067 : Nat.Prime 292185929359067 := luc 292185929359067 2 [2, 233, 307, 3571, 571933] ⟨p2, p233, p307, p3571, p571933, trivial⟩ (by decide +kernel)
theorem p425346824576783 : Nat.Prime 425346824576783 := luc 425346824576783 5 [2, 29, 337, 21761323267] ⟨p2, p29, p337, p21761323267, trivial⟩ (by decide +kernel)
theorem p586493355778199 : Nat.Prime 586493355778199 := luc 586493355778199 7 [2, 11, 47, 67, 8465795141] ⟨p2, p11, p47, p67, p8465795141, trivial⟩ (by decide +kernel)
theorem p622823046172097 : Nat.Prime 622823046172097 := luc 622823046172097 3 [2, 2, 2, 2, 2, 2, 7, 11, 467, 8467, 31963] ⟨p2, p2, p2, p2, p2, p2, p7, p11, p467, p8467, p31963, trivial⟩ (by decide +kernel)
theorem p723964781428813 : Nat.Prime 723964781428813 := luc 723964781428813 5 [2, 2, 3, 3, 7, 11, 261170556071] ⟨p2, p2, p3, p3, p7, p11, p261170556071, trivial⟩ (by decide +kernel)
theorem p738714649654411 : Nat.Prime 738714649654411 := luc 738714649654411 29 [2, 3, 5, 11, 11, 13, 1123, 13939493] ⟨p2, p3, p5, p11, p11, p13, p1123, p13939493, trivial⟩ (by decide +kernel)
theorem p841670819753809 : Nat.Prime 841670819753809 := luc 841670819753809 7 [2, 2, 2, 2, 3, 11, 11, 11, 11, 101, 11857931] ⟨p2, p2, p2, p2, p3, p11, p11, p11, p11, p101, p11857931, trivial⟩ (by decide +kernel)
theorem p970841128991441 : Nat.Prime 970841128991441 := luc 970841128991441 3 [2, 2, 2, 2, 5, 7, 1733644873199] ⟨p2, p2, p2, p2, p5, p7, p1733644873199, trivial⟩ (by decide +kernel)
theorem p995003023220663 : Nat.Prime 995003023220663 := luc 995003023220663 5 [2, 23, 179, 167341, 722123] ⟨p2, p23, p179, p167341, p722123, trivial⟩ (by decide +kernel)
theorem p995351036713763 : Nat.Prime 995351036713763 := luc 995351036713763 2 [2, 157427, 3161309803] ⟨p2, p157427, p3161309803, trivial⟩ (by decide +kernel)
theorem p1125433286038231 : Nat.Prime 1125433286038231 := luc 1125433286038231 7 [2, 3, 5, 13, 128747, 22413931] ⟨p2, p3, p5, p13, p128747, p22413931, trivial⟩ (by decide +kernel)
theorem p1437591359421859 : Nat.Prime 1437591359421859 := luc 1437591359421859 2 [2, 3, 41, 101, 57860072423] ⟨p2, p3, p41, p101, p57860072423, trivial⟩ (by decide +kernel)
theorem p1540551132853247 : Nat.Prime 1540551132853247 := luc 1540551132853247 5 [2, 2609, 2801, 105404447] ⟨p2, p2609, p2801, p105404447, trivial⟩ (by decide +kernel)
theorem p1639894488468937 : Nat.Prime 1639894488468937 := luc 1639894488468937 17 [2, 2, 2, 3, 7, 9761276717077] ⟨p2, p2, p2, p3, p7, p9761276717077, trivial⟩ (by decide +kernel)
theorem p1949158940165713 : Nat.Prime 1949158940165713 := luc 1949158940165713 7 [2, 2, 2, 2, 3, 3, 11, 1230529633943] ⟨p2, p2, p2, p2, p3, p3, p11, p1230529633943, trivial⟩ (by decide +kernel)
theorem p2174093288550203 : Nat.Prime 2174093288550203 := luc 2174093288550203 2 [2, 29, 149, 1907, 11257, 11719] ⟨p2, p29, p149, p1907, p11257, p11719, trivial⟩ (by decide +kernel)
theorem p2398608119012297 : Nat.Prime 2398608119012297 := luc 2398608119012297 3 [2, 2, 2, 67, 4475015147411] ⟨p2, p2, p2, p67, p4475015147411, trivial⟩ (by decide +kernel)
theorem p2473533079727621 : Nat.Prime 2473533079727621 := luc 2473533079727621 3 [2, 2, 5, 47, 2631418169923] ⟨p2, p2, p5, p47, p2631418169923, trivial⟩ (by decide +kernel)
theorem p3322798439677667 : Nat.Prime 3322798439677667 := luc 3322798439677667 2 [2, 47, 420041, 84155879] ⟨p2, p47, p420041, p84155879, trivial⟩ (by decide +kernel)
theorem p3561725111042809 : Nat.Prime 3561725111042809 := luc 3561725111042809 19 [2, 2, 2, 3, 3, 49468404320039] ⟨p2, p2, p2, p3, p3, p49468404320039, trivial⟩ (by decide +kernel)
theorem p3584500414223023 : Nat.Prime 3584500414223023 := luc 3584500414223023 3 [2, 3, 3, 7, 157, 181200101821] ⟨p2, p3, p3, p7, p157, p181200101821, trivial⟩ (by decide +kernel)
theorem p3621465734970989 : Nat.Prime 3621465734970989 := luc 3621465734970989 2 [2, 2, 17, 41, 353, 17489, 210403] ⟨p2, p2, p17, p41, p353, p17489, p210403, trivial⟩ (by decide +kernel)
theorem p3872107499616539 : Nat.Prime 3872107499616539 := luc 3872107499616539 2 [2, 7, 13, 191, 111389088649] ⟨p2, p7, p13, p191, p111389088649, trivial⟩ (by decide +kernel)
theorem p3980606352909397 : Nat.Prime 3980606352909397 := luc 3980606352909397 2 [2, 2, 3, 7, 100493, 471556933] ⟨p2, p2, p3, p7, p100493, p471556933, trivial⟩ (by decide +kernel)
theorem p4351646885967263 : Nat.Prime 4351646885967263 := luc 4351646885967263 5 [2, 7, 149, 2086120271317] ⟨p2, p7, p149, p2086120271317, trivial⟩ (by decide +kernel)
theorem p4728774817830821 : Nat.Prime 4728774817830821 := luc 4728774817830821 2 [2, 2, 5, 34631, 6827372611] ⟨p2, p2, p5, p34631, p6827372611, trivial⟩ (by decide +kernel)
theorem p4805923655981419 : Nat.Prime 4805923655981419 := luc 4805923655981419 2 [2, 3, 514561, 1556642023] ⟨p2, p3, p514561, p1556642023, trivial⟩ (by decide +kernel)
theorem p7399817007085781 : Nat.Prime 7399817007085781 := luc 7399817007085781 2 [2, 2, 5, 967, 382617218567] ⟨p2, p2, p5, p967, p382617218567, trivial⟩ (by decide +kernel)
theorem p7571015151138601 : Nat.Prime 7571015151138601 := luc 7571015151138601 13 [2, 2, 2, 3, 5, 5, 7, 16823, 107152271] ⟨p2, p2, p2, p3, p5, p5, p7, p16823, p107152271, trivial⟩ (by decide +kernel)
theorem p7840559689599971 : Nat.Prime 7840559689599971 := luc 7840559689599971 2 [2, 5, 137, 5723036269781] ⟨p2, p5, p137, p5723036269781, trivial⟩ (by decide +kernel)
theorem p8637269701612361 : Nat.Prime 8637269701612361 := luc 8637269701612361 3 [2, 2, 2, 5, 307, 703360724887] ⟨p2, p2, p2, p5, p307, p703360724887, trivial⟩ (by decide +kernel)
theorem p9258379017291889 : Nat.Prime 9258379017291889 := luc 9258379017291889 17 [2, 2, 2, 2, 3, 11, 11, 11, 11, 11, 101, 11857931] ⟨p2, p2, p2, p2, p3, p11, p11, p11, p11, p11, p101, p11857931, trivial⟩ (by decide +kernel)
theorem p9457549635661643 : Nat.Prime 9457549635661643 := luc 9457549635661643 2 [2, 4728774817830821] ⟨p2, p4728774817830821, trivial⟩ (by decide +kernel)
theorem p9689035603140409 : Nat.Prime 9689035603140409 := luc 9689035603140409 11 [2, 2, 2, 3, 431, 936681709507] ⟨p2, p2, p2, p3, p431, p936681709507, trivial⟩ (by decide +kernel)
theorem p14664211017020891 : Nat.Prime 14664211017020891 := luc 14664211017020891 6 [2, 5, 13, 31, 1609, 2261505307] ⟨p2, p5, p13, p31, p1609, p2261505307, trivial⟩ (by decide +kernel)
theorem p15416499792843577 : Nat.Prime 15416499792843577 := luc 15416499792843577 5 [2, 2, 2, 3, 3, 7, 15881, 1926093649] ⟨p2, p2, p2, p3, p3, p7, p15881, p1926093649, trivial⟩ (by decide +kernel)
theorem p20093142228254611 : Nat.Prime 20093142228254611 := luc 20093142228254611 10 [2, 3, 5, 29, 43, 67, 8016510163] ⟨p2, p3, p5, p29, p43, p67, p8016510163, trivial⟩ (by decide +kernel)
theorem p20257799148688159 : Nat.Prime 20257799148688159 := luc 20257799148688159 6 [2, 3, 3, 1125433286038231] ⟨p2, p3, p3, p1125433286038231, trivial⟩ (by decide +kernel)
theorem p22629889942712827 : Nat.Prime 22629889942712827 := luc 22629889942712827 2 [2, 3, 219143, 17210900297] ⟨p2, p3, p219143, p17210900297, trivial⟩ (by decide +kernel)
theorem p36511639254655561 : Nat.Prime 36511639254655561 := luc 36511639254655561 7 [2, 2, 2, 3, 3, 5, 19, 5337958955359] ⟨p2, p2, p2, p3, p3, p5, p19, p5337958955359, trivial⟩ (by decide +kernel)
theorem p37119598651334819 : Nat.Prime 37119598651334819 := luc 37119598651334819 2 [2, 379, 369263, 132616717] ⟨p2, p379, p369263, p132616717, trivial⟩ (by decide +kernel)
theorem p39568499468940973 : Nat.Prime 39568499468940973 := luc 39568499468940973 2 [2, 2, 3, 47, 2297, 30542844559] ⟨p2, p2, p3, p47, p2297, p30542844559, trivial⟩ (by decide +kernel)
theorem p52078127355551651 : Nat.Prime 52078127355551651 := luc 52078127355551651 2 [2, 5, 5, 37, 28150339111109] ⟨p2, p5, p5, p37, p28150339111109, trivial⟩ (by decide +kernel)
theorem p57721110410351111 : Nat.Prime 57721110410351111 := luc 57721110410351111 22 [2, 5, 47, 33739, 3640027067] ⟨p2, p5, p47, p33739, p3640027067, trivial⟩ (by decide +kernel)
theorem p64334515521814147 : Nat.Prime 64334515521814147 := luc 64334515521814147 3 [2, 3, 3, 7, 7, 107, 85837, 7941767] ⟨p2, p3, p3, p7, p7, p107, p85837, p7941767, trivial⟩ (by decide +kernel)
theorem p73341362332929143 : Nat.Prime 73341362332929143 := luc 73341362332929143 5 [2, 83, 1619, 15299, 17837377] ⟨p2, p83, p1619, p15299, p17837377, trivial⟩ (by decide +kernel)
theorem p76189352740797427 : Nat.Prime 76189352740797427 := luc 76189352740797427 3 [2, 3, 13, 13, 672787, 111680857] ⟨p2, p3, p13, p13, p672787, p111680857, trivial⟩ (by decide +kernel)
theorem p101842168949117209 : Nat.Prime 101842168949117209 := luc 101842168949117209 22 [2, 2, 2, 3, 3, 1626379, 869707841] ⟨p2, p2, p2, p3, p3, p1626379, p869707841, trivial⟩ (by decide +kernel)
theorem p119442124405651561 : Nat.Prime 119442124405651561 := luc 119442124405651561 7 [2, 2, 2, 3, 5, 995351036713763] ⟨p2, p2, p2, p3, p5, p995351036713763, trivial⟩ (by decide +kernel)
theorem p135463076934233093 : Nat.Prime 135463076934233093 := luc 135463076934233093 2 [2, 2, 11, 367, 8388845487629] ⟨p2, p2, p11, p367, p8388845487629, trivial⟩ (by decide +kernel)
theorem p156313156052385071 : Nat.Prime 156313156052385071 := luc 156313156052385071 11 [2, 5, 47, 107, 3108235355983] ⟨p2, p5, p47, p107, p3108235355983, trivial⟩ (by decide +kernel)
theorem p188068576946844959 : Nat.Prime 188068576946844959 := luc 188068576946844959 7 [2, 7, 13, 1187, 870550825087] ⟨p2, p7, p13, p1187, p870550825087, trivial⟩ (by decide +kernel)
theorem p203035271352285947 : Nat.Prime 203035271352285947 := luc 203035271352285947 2 [2, 7, 71, 204260836370509] ⟨p2, p7, p71, p204260836370509, trivial⟩ (by decide +kernel)
theorem p250333057186145083 : Nat.Prime 250333057186145083 := luc 250333057186145083 2 [2, 3, 3, 3, 3, 1767973, 874032457] ⟨p2, p3, p3, p3, p3, p1767973, p874032457, trivial⟩ (by decide +kernel)
theorem p254872857004571779 : Nat.Prime 254872857004571779 := luc 254872857004571779 2 [2, 3, 7, 7, 19, 19, 2837, 846466391] ⟨p2, p3, p7, p7, p19, p19, p2837, p846466391, trivial⟩ (by decide +kernel)
theorem p296635607473282739 : Nat.Prime 296635607473282739 := luc 296635607473282739 2 [2, 2731, 2072549, 26203951] ⟨p2, p2731, p2072549, p26203951, trivial⟩ (by decide +kernel)
theorem p324389778286244533 : Nat.Prime 324389778286244533 := luc 324389778286244533 2 [2, 2, 3, 37, 53, 401, 643, 53462957] ⟨p2, p2, p3, p37, p53, p401, p643, p53462957, trivial⟩ (by decide +kernel)
theorem p368112327136539049 : Nat.Prime 368112327136539049 := luc 368112327136539049 17 [2, 2, 2, 3, 3, 7, 23, 241, 131766480509] ⟨p2, p2, p2, p3, p3, p7, p23, p241, p131766480509, trivial⟩ (by decide +kernel)
theorem p376137153893689919 : Nat.Prime 376137153893689919 := luc 376137153893689919 11 [2, 188068576946844959] ⟨p2, p188068576946844959, trivial⟩ (by decide +kernel)
theorem p410048245174977007 : Nat.Prime 410048245174977007 := luc 410048245174977007 3 [2, 3, 13, 42787, 122865094171] ⟨p2, p3, p13, p42787, p122865094171, trivial⟩ (by decide +kernel)
theorem p461397481836993563 : Nat.Prime 461397481836993563 := luc 461397481836993563 2 [2, 7, 6131, 5375462891593] ⟨p2, p7, p6131, p5375462891593, trivial⟩ (by decide +kernel)
theorem p505937669536202513 : Nat.Prime 505937669536202513 := luc 505937669536202513 3 [2, 2, 2, 2, 7, 67, 433, 155709924541] ⟨p2, p2, p2, p2, p7, p67, p433, p155709924541, trivial⟩ (by decide +kernel)
theorem p533158058892798029 : Nat.Prime 533158058892798029 := luc 533158058892798029 2 [2, 2, 17, 7840559689599971] ⟨p2, p2, p17, p7840559689599971, trivial⟩ (by decide +kernel)
theorem p647690318144147867 : Nat.Prime 647690318144147867 := luc 647690318144147867 2 [2, 7, 7, 37, 1562707, 114304163] ⟨p2, p7, p7, p37, p1562707, p114304163, trivial⟩ (by decide +kernel)
theorem p692492403129037487 : Nat.Prime 692492403129037487 := luc 692492403129037487 5 [2, 17, 383, 547, 769, 126422291] ⟨p2, p17, p383, p547, p769, p126422291, trivial⟩ (by decide +kernel)
theorem p895878533675007073 : Nat.Prime 895878533675007073 := luc 895878533675007073 5 [2, 2, 2, 2, 2, 3, 3, 17, 17, 47, 229753, 996781] ⟨p2, p2, p2, p2, p2, p3, p3, p17, p17, p47, p229753, p996781, trivial⟩ (by decide +kernel)
theorem p896439258509256179 : Nat.Prime 896439258509256179 := luc 896439258509256179 2 [2, 103, 4351646885967263] ⟨p2, p103, p4351646885967263, trivial⟩ (by decide +kernel)
theorem p1120263858440288929 : Nat.Prime 1120263858440288929 := luc 1120263858440288929 7 [2, 2, 2, 2, 2, 3, 3, 337, 1148507, 10049959] ⟨p2, p2, p2, p2, p2, p3, p3, p337, p1148507, p10049959, trivial⟩ (by decide +kernel)
theorem p1388536218100195237 : Nat.Prime 1388536218100195237 := luc 1388536218100195237 5 [2, 2, 3, 3, 3, 53, 53, 61, 239, 11933, 26309] ⟨p2, p2, p3, p3, p3, p53, p53, p61, p239, p11933, p26309, trivial⟩ (by decide +kernel)
theorem p1525431467355825433 : Nat.Prime 1525431467355825433 := luc 1525431467355825433 5 [2, 2, 2, 3, 13, 13, 13, 182549, 158479081] ⟨p2, p2, p2, p3, p13, p13, p13, p182549, p158479081, trivial⟩ (by decide +kernel)
theorem p1792878517018512359 : Nat.Prime 1792878517018512359 := luc 1792878517018512359 7 [2, 896439258509256179] ⟨p2, p896439258509256179, trivial⟩ (by decide +kernel)
theorem p2308869622555045817 : Nat.Prime 2308869622555045817 := luc 2308869622555045817 3 [2, 2, 2, 7, 21319, 1933946934119] ⟨p2, p2, p2, p7, p21319, p1933946934119, trivial⟩ (by decide +kernel)
theorem p3561435111708883223 : Nat.Prime 3561435111708883223 := luc 3561435111708883223 5 [2, 11, 29, 31, 37, 4866771312527] ⟨p2, p11, p29, p31, p37, p4866771312527, trivial⟩ (by decide +kernel)
theorem p5048575116434256101 : Nat.Prime 5048575116434256101 := luc 5048575116434256101 10 [2, 2, 5, 5, 997, 1051, 47297, 1018679] ⟨p2, p2, p5, p5, p997, p1051, p47297, p1018679, trivial⟩ (by decide +kernel)
theorem p5908334066109576727 : Nat.Prime 5908334066109576727 := luc 5908334066109576727 3 [2, 3, 23, 73, 586493355778199] ⟨p2, p3, p23, p73, p586493355778199, trivial⟩ (by decide +kernel)
theorem p6560771922799632113 : Nat.Prime 6560771922799632113 := luc 6560771922799632113 3 [2, 2, 2, 2, 410048245174977007] ⟨p2, p2, p2, p2, p410048245174977007, trivial⟩ (by decide +kernel)
theorem p9068528446784520661 : Nat.Prime 9068528446784520661 := luc 9068528446784520661 2 [2, 2, 3, 3, 5, 47, 1474141, 727155731] ⟨p2, p2, p3, p3, p5, p47, p1474141, p727155731, trivial⟩ (by decide +kernel)
theorem p12184165575468836419 : Nat.Prime 12184165575468836419 := luc 12184165575468836419 3 [2, 3, 7, 86263, 3362961876683] ⟨p2, p3, p7, p86263, p3362961876683, trivial⟩ (by decide +kernel)
theorem p12322902442843176229 : Nat.Prime 12322902442843176229 := luc 12322902442843176229 2 [2, 2, 3, 3, 11, 397, 78383981139119] ⟨p2, p2, p3, p3, p11, p397, p78383981139119, trivial⟩ (by decide +kernel)
theorem p15254314673558254331 : Nat.Prime 15254314673558254331 := luc 15254314673558254331 2 [2, 5, 1525431467355825433] ⟨p2, p5, p1525431467355825433, trivial⟩ (by decide +kernel)
theorem p21718128767026672577 : Nat.Prime 21718128767026672577 := luc 21718128767026672577 3 [2, 2, 2, 2, 2, 2, 19, 173, 569711, 181212487] ⟨p2, p2, p2, p2, p2, p2, p19, p173, p569711, p181212487, trivial⟩ (by decide +kernel)
theorem p23654706212833165843 : Nat.Prime 23654706212833165843 := luc 23654706212833165843 2 [2, 3, 167, 15173, 1555888171777] ⟨p2, p3, p167, p15173, p1555888171777, trivial⟩ (by decide +kernel)
theorem p30469665737677649429 : Nat.Prime 30469665737677649429 := luc 30469665737677649429 2 [2, 2, 11, 692492403129037487] ⟨p2, p2, p11, p692492403129037487, trivial⟩ (by decide +kernel)
theorem p42841109356867005109 : Nat.Prime 42841109356867005109 := luc 42841109356867005109 2 [2, 2, 3, 43, 53, 23857, 25471, 2577943] ⟨p2, p2, p3, p43, p53, p23857, p25471, p2577943, trivial⟩ (by decide +kernel)
theorem p58440701590581647941 : Nat.Prime 58440701590581647941 := luc 58440701590581647941 2 [2, 2, 3, 5, 19, 97, 467, 1131675607079] ⟨p2, p2, p3, p5, p19, p97, p467, p1131675607079, trivial⟩ (by decide +kernel)
theorem p66014320921248022937 : Nat.Prime 66014320921248022937 := luc 66014320921248022937 3 [2, 2, 2, 31, 353, 13570223, 55568003] ⟨p2, p2, p2, p31, p353, p13570223, p55568003, trivial⟩ (by decide +kernel)
theorem p72656310681991866623 : Nat.Prime 72656310681991866623 := luc 72656310681991866623 10 [2, 13, 29, 29, 3322798439677667] ⟨p2, p13, p29, p29, p3322798439677667, trivial⟩ (by decide +kernel)
theorem p81669337491470122279 : Nat.Prime 81669337491470122279 := luc 81669337491470122279 3 [2, 3, 3, 41, 52674887, 2100869413] ⟨p2, p3, p3, p41, p52674887, p2100869413, trivial⟩ (by decide +kernel)
theorem p91969972909904215667 : Nat.Prime 91969972909904215667 := luc 91969972909904215667 2 [2, 883, 52078127355551651] ⟨p2, p883, p52078127355551651, trivial⟩ (by decide +kernel)
theorem p96815439918999667387 : Nat.Prime 96815439918999667387 := luc 96815439918999667387 2 [2, 3, 3, 3, 1792878517018512359] ⟨p2, p3, p3, p3, p1792878517018512359, trivial⟩ (by decide +kernel)
theorem p135551926871245562989 : Nat.Prime 135551926871245562989 := luc 135551926871245562989 10 [2, 2, 3, 8203109, 1377038133461] ⟨p2, p2, p3, p8203109, p1377038133461, trivial⟩ (by decide +kernel)
theorem p137811497507351242541 : Nat.Prime 137811497507351242541 := luc 137811497507351242541 2 [2, 2, 5, 7, 277, 5419, 17987, 36458581] ⟨p2, p2, p5, p7, p277, p5419, p17987, p36458581, trivial⟩ (by decide +kernel)
theorem p141928237276998995059 : Nat.Prime 141928237276998995059 := luc 141928237276998995059 17 [2, 3, 23654706212833165843] ⟨p2, p3, p23654706212833165843, trivial⟩ (by decide +kernel)
theorem p142219260691586136659 : Nat.Prime 142219260691586136659 := luc 142219260691586136659 2 [2, 3539, 20093142228254611] ⟨p2, p3539, p20093142228254611, trivial⟩ (by decide +kernel)
theorem p194208411911332435181 : Nat.Prime 194208411911332435181 := luc 194208411911332435181 3 [2, 2, 5, 17, 269, 69911, 30373254253] ⟨p2, p2, p5, p17, p269, p69911, p30373254253, trivial⟩ (by decide +kernel)
theorem p242641173047129954711 : Nat.Prime 242641173047129954711 := luc 242641173047129954711 17 [2, 5, 331, 60901, 990313, 1215457] ⟨p2, p5, p331, p60901, p990313, p1215457, trivial⟩ (by decide +kernel)
theorem p260446063361542244843 : Nat.Prime 260446063361542244843 := luc 260446063361542244843 2 [2, 439, 296635607473282739] ⟨p2, p439, p296635607473282739, trivial⟩ (by decide +kernel)
theorem p661359607832591478479 : Nat.Prime 661359607832591478479 := luc 661359607832591478479 7 [2, 19, 10613, 1639894488468937] ⟨p2, p19, p10613, p1639894488468937, trivial⟩ (by decide +kernel)
theorem p745907829533753094031 : Nat.Prime 745907829533753094031 := luc 745907829533753094031 6 [2, 3, 5, 9235531, 2692167274171] ⟨p2, p3, p5, p9235531, p2692167274171, trivial⟩ (by decide +kernel)
theorem p1061697769274428918837 : Nat.Prime 1061697769274428918837 := luc 1061697769274428918837 2 [2, 2, 3, 1499, 13691, 4311047971367] ⟨p2, p2, p3, p1499, p13691, p4311047971367, trivial⟩ (by decide +kernel)
theorem p1426130337502299602027 : Nat.Prime 1426130337502299602027 := luc 1426130337502299602027 2 [2, 7, 17, 71, 173, 277, 1761156867397] ⟨p2, p7, p17, p71, p173, p277, p1761156867397, trivial⟩ (by decide +kernel)
theorem p1491071195583701093269 : Nat.Prime 1491071195583701093269 := luc 1491071195583701093269 2 [2, 2, 3, 3, 3, 31, 191, 467, 4993012846853] ⟨p2, p2, p3, p3, p3, p31, p191, p467, p4993012846853, trivial⟩ (by decide +kernel)
theorem p2207887781533463114017 : Nat.Prime 2207887781533463114017 := luc 2207887781533463114017 5 [2, 2, 2, 2, 2, 3, 78713, 292185929359067] ⟨p2, p2, p2, p2, p2, p3, p78713, p292185929359067, trivial⟩ (by decide +kernel)
theorem p5352248904026212390627 : Nat.Prime 5352248904026212390627 := luc 5352248904026212390627 2 [2, 3, 3, 79, 233, 523, 2824651, 10934887] ⟨p2, p3, p3, p79, p233, p523, p2824651, p10934887, trivial⟩ (by decide +kernel)
theorem p7134672349548796791833 : Nat.Prime 7134672349548796791833 := luc 7134672349548796791833 3 [2, 2, 2, 6733, 32267903, 4104919921] ⟨p2, p2, p2, p6733, p32267903, p4104919921, trivial⟩ (by decide +kernel)
theorem p13227192156651829569581 : Nat.Prime 13227192156651829569581 := luc 13227192156651829569581 2 [2, 2, 5, 661359607832591478479] ⟨p2, p2, p5, p661359607832591478479, trivial⟩ (by decide +kernel)
theorem p16240153148218155043183 : Nat.Prime 16240153148218155043183 := luc 16240153148218155043183 3 [2, 3, 1931, 6618047, 211800386921] ⟨p2, p3, p1931, p6618047, p211800386921, trivial⟩ (by decide +kernel)
theorem p16401783151420712025949 : Nat.Prime 16401783151420712025949 := luc 16401783151420712025949 2 [2, 2, 3, 3, 3, 11, 31, 191, 467, 4993012846853] ⟨p2, p2, p3, p3, p3, p11, p31, p191, p467, p4993012846853, trivial⟩ (by decide +kernel)
theorem p25540519430023366950553 : Nat.Prime 25540519430023366950553 := luc 25540519430023366950553 5 [2, 2, 2, 3, 7, 7, 21718128767026672577] ⟨p2, p2, p2, p3, p7, p7, p21718128767026672577, trivial⟩ (by decide +kernel)
theorem p26690529035184295018211 : Nat.Prime 26690529035184295018211 := luc 26690529035184295018211 2 [2, 5, 11, 242641173047129954711] ⟨p2, p5, p11, p242641173047129954711, trivial⟩ (by decide +kernel)
theorem p32485510520932907925181 : Nat.Prime 32485510520932907925181 := luc 32485510520932907925181 11 [2, 2, 3, 3, 5, 127, 367, 3872107499616539] ⟨p2, p2, p3, p3, p5, p127, p367, p3872107499616539, trivial⟩ (by decide +kernel)
theorem p32540953301612214723569 : Nat.Prime 32540953301612214723569 := luc 32540953301612214723569 3 [2, 2, 2, 2, 19, 73, 3557, 1145299, 359940803] ⟨p2, p2, p2, p2, p19, p73, p3557, p1145299, p359940803, trivial⟩ (by decide +kernel)
theorem p34676047697229713618009 : Nat.Prime 34676047697229713618009 := luc 34676047697229713618009 3 [2, 2, 2, 11, 199, 1523, 1619, 803058329407] ⟨p2, p2, p2, p11, p199, p1523, p1619, p803058329407, trivial⟩ (by decide +kernel)
theorem p88920788508890282280601 : Nat.Prime 88920788508890282280601 := luc 88920788508890282280601 7 [2, 2, 2, 3, 3, 5, 5, 11, 283, 560029, 28336170871] ⟨p2, p2, p2, p3, p3, p5, p5, p11, p283, p560029, p28336170871, trivial⟩ (by decide +kernel)
theorem p94240349551927332719177 : Nat.Prime 94240349551927332719177 := luc 94240349551927332719177 3 [2, 2, 2, 83, 141928237276998995059] ⟨p2, p2, p2, p83, p141928237276998995059, trivial⟩ (by decide +kernel)
theorem p101186394118807773044501 : Nat.Prime 101186394118807773044501 := luc 101186394118807773044501 12 [2, 2, 5, 5, 5, 7, 11, 37, 167, 425346824576783] ⟨p2, p2, p5, p5, p5, p7, p11, p37, p167, p425346824576783, trivial⟩ (by decide +kernel)
theorem p180419614665627832248469 : Nat.Prime 180419614665627832248469 := luc 180419614665627832248469 2 [2, 2, 3, 11, 13, 1573480933, 66819770981] ⟨p2, p2, p3, p11, p13, p1573480933, p66819770981, trivial⟩ (by decide +kernel)
theorem p252733212176567467823131 : Nat.Prime 252733212176567467823131 := luc 252733212176567467823131 14 [2, 3, 5, 19, 47, 96895681, 97361035487] ⟨p2, p3, p5, p19, p47, p96895681, p97361035487, trivial⟩ (by decide +kernel)
theorem p780459227249571650653591 : Nat.Prime 780459227249571650653591 := luc 780459227249571650653591 3 [2, 3, 5, 5153, 5048575116434256101] ⟨p2, p3, p5, p5153, p5048575116434256101, trivial⟩ (by decide +kernel)
theorem p973463237435956040473439 : Nat.Prime 973463237435956040473439 := luc 973463237435956040473439 11 [2, 17, 14689039, 1949158940165713] ⟨p2, p17, p14689039, p1949158940165713, trivial⟩ (by decide +kernel)
theorem p1169291026671707163109177 : Nat.Prime 1169291026671707163109177 := luc 1169291026671707163109177 10 [2, 2, 2, 3, 3, 16240153148218155043183] ⟨p2, p2, p2, p3, p3, p16240153148218155043183, trivial⟩ (by decide +kernel)
theorem p1674228852546196053109913 : Nat.Prime 1674228852546196053109913 := luc 1674228852546196053109913 5 [2, 2, 2, 7, 13, 929749, 2473533079727621] ⟨p2, p2, p2, p7, p13, p929749, p2473533079727621, trivial⟩ (by decide +kernel)
theorem p1984615761321906154733149 : Nat.Prime 1984615761321906154733149 := luc 1984615761321906154733149 7 [2, 2, 3, 11, 11, 13, 1573480933, 66819770981] ⟨p2, p2, p3, p11, p11, p13, p1573480933, p66819770981, trivial⟩ (by decide +kernel)
theorem p6994440400306546145318803 : Nat.Prime 6994440400306546145318803 := luc 6994440400306546145318803 2 [2, 3, 13, 131, 1171, 550903, 1061096893553] ⟨p2, p3, p13, p131, p1171, p550903, p1061096893553, trivial⟩ (by decide +kernel)
theorem p10617920726213454298853609 : Nat.Prime 10617920726213454298853609 := luc 10617920726213454298853609 3 [2, 2, 2, 37, 73, 137087, 3584500414223023] ⟨p2, p2, p2, p37, p73, p137087, p3584500414223023, trivial⟩ (by decide +kernel)
theorem p13341332682707544616549181 : Nat.Prime 13341332682707544616549181 := luc 13341332682707544616549181 2 [2, 2, 5, 6449, 10937, 9457549635661643] ⟨p2, p2, p5, p6449, p10937, p9457549635661643, trivial⟩ (by decide +kernel)
theorem p13751424212736854684683693 : Nat.Prime 13751424212736854684683693 := luc 13751424212736854684683693 5 [2, 2, 3, 3, 3, 7, 433, 8741, 4805923655981419] ⟨p2, p2, p3, p3, p3, p7, p433, p8741, p4805923655981419, trivial⟩ (by decide +kernel)
theorem p21830773374540967702064629 : Nat.Prime 21830773374540967702064629 := luc 21830773374540967702064629 6 [2, 2, 3, 11, 11, 11, 13, 1573480933, 66819770981] ⟨p2, p2, p3, p11, p11, p11, p13, p1573480933, p66819770981, trivial⟩ (by decide +kernel)
theorem p29840011461336041830359899 : Nat.Prime 29840011461336041830359899 := luc 29840011461336041830359899 2 [2, 13, 43, 26690529035184295018211] ⟨p2, p13, p43, p26690529035184295018211, trivial⟩ (by decide +kernel)
theorem p31844384734247500945714507 : Nat.Prime 31844384734247500945714507 := luc 31844384734247500945714507 2 [2, 3, 3, 7, 252733212176567467823131] ⟨p2, p3, p3, p7, p252733212176567467823131, trivial⟩ (by decide +kernel)
theorem p114145955909398857766889317 : Nat.Prime 114145955909398857766889317 := luc 114145955909398857766889317 2 [2, 2, 3, 23, 3001, 137811497507351242541] ⟨p2, p2, p3, p23, p3001, p137811497507351242541, trivial⟩ (by decide +kernel)
theorem p116866633931305137691464017 : Nat.Prime 116866633931305137691464017 := luc 116866633931305137691464017 3 [2, 2, 2, 2, 7, 13, 53, 167, 9068528446784520661] ⟨p2, p2, p2, p2, p7, p13, p53, p167, p9068528446784520661, trivial⟩ (by decide +kernel)
theorem p155107943406055569716247337 : Nat.Prime 155107943406055569716247337 := luc 155107943406055569716247337 5 [2, 2, 2, 3, 571, 96341911, 117482027515219] ⟨p2, p2, p2, p3, p571, p96341911, p117482027515219, trivial⟩ (by decide +kernel)
theorem p240138507119950644722709589 : Nat.Prime 240138507119950644722709589 := luc 240138507119950644722709589 2 [2, 2, 3, 3, 3, 11, 29, 3260518439, 2137768666471] ⟨p2, p2, p3, p3, p3, p11, p29, p3260518439, p2137768666471, trivial⟩ (by decide +kernel)
theorem p1148898033257458171690948601 : Nat.Prime 1148898033257458171690948601 := luc 1148898033257458171690948601 3 [2, 2, 2, 5, 5, 199, 1703627, 1745599, 9706874509] ⟨p2, p2, p2, p5, p5, p199, p1703627, p1745599, p9706874509, trivial⟩ (by decide +kernel)
theorem p1916476669683993643817352023 : Nat.Prime 1916476669683993643817352023 := luc 1916476669683993643817352023 5 [2, 137, 6994440400306546145318803] ⟨p2, p137, p6994440400306546145318803, trivial⟩ (by decide +kernel)
theorem p2641523578319361268075016449 : Nat.Prime 2641523578319361268075016449 := luc 2641523578319361268075016449 14 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 13, 38197, 2308869622555045817] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p3, p3, p13, p38197, p2308869622555045817, trivial⟩ (by decide +kernel)
theorem p22740891805592160669381497617 : Nat.Prime 22740891805592160669381497617 := luc 22740891805592160669381497617 5 [2, 2, 2, 2, 3, 3, 3, 70573, 745907829533753094031] ⟨p2, p2, p2, p2, p3, p3, p3, p70573, p745907829533753094031, trivial⟩ (by decide +kernel)
theorem p22937295237445266094845589153 : Nat.Prime 22937295237445266094845589153 := luc 22937295237445266094845589153 10 [2, 2, 2, 2, 2, 3, 2687, 88920788508890282280601] ⟨p2, p2, p2, p2, p2, p3, p2687, p88920788508890282280601, trivial⟩ (by decide +kernel)
theorem p29056759361512973948725106389 : Nat.Prime 29056759361512973948725106389 := luc 29056759361512973948725106389 2 [2, 2, 3, 17, 23, 14503, 18869, 22629889942712827] ⟨p2, p2, p3, p17, p23, p14503, p18869, p22629889942712827, trivial⟩ (by decide +kernel)
theorem p319624352976641293354033168009 : Nat.Prime 319624352976641293354033168009 := luc 319624352976641293354033168009 7 [2, 2, 2, 3, 19, 29, 1721, 92363, 266693311, 570145889] ⟨p2, p2, p2, p3, p19, p29, p1721, p92363, p266693311, p570145889, trivial⟩ (by decide +kernel)
theorem p985075212953864851267285649413 : Nat.Prime 985075212953864851267285649413 := luc 985075212953864851267285649413 2 [2, 2, 3, 3, 157, 251, 59581, 11706473, 995542169387] ⟨p2, p2, p3, p3, p157, p251, p59581, p11706473, p995542169387, trivial⟩ (by decide +kernel)
theorem p3166520550856731763634342779711 : Nat.Prime 3166520550856731763634342779711 := luc 3166520550856731763634342779711 3 [2, 3, 5, 2027, 12889, 102103, 39568499468940973] ⟨p2, p3, p5, p2027, p12889, p102103, p39568499468940973, trivial⟩ (by decide +kernel)
theorem p3515867882743043909369667840289 : Nat.Prime 3515867882743043909369667840289 := luc 3515867882743043909369667840289 7 [2, 2, 2, 2, 2, 3, 809, 318313, 142219260691586136659] ⟨p2, p2, p2, p2, p2, p3, p809, p318313, p142219260691586136659, trivial⟩ (by decide +kernel)
theorem p38674546710173483003066346243169 : Nat.Prime 38674546710173483003066346243169 := luc 38674546710173483003066346243169 29 [2, 2, 2, 2, 2, 3, 11, 809, 318313, 142219260691586136659] ⟨p2, p2, p2, p2, p2, p3, p11, p809, p318313, p142219260691586136659, trivial⟩ (by decide +kernel)
theorem p63472036585993713399992481065359 : Nat.Prime 63472036585993713399992481065359 := luc 63472036585993713399992481065359 13 [2, 3, 3, 3, 7, 5273, 31844384734247500945714507] ⟨p2, p3, p3, p3, p7, p5273, p31844384734247500945714507, trivial⟩ (by decide +kernel)
theorem p81936402708504464803836159632261 : Nat.Prime 81936402708504464803836159632261 := luc 81936402708504464803836159632261 3 [2, 2, 5, 17, 71, 4349, 780459227249571650653591] ⟨p2, p2, p5, p17, p71, p4349, p780459227249571650653591, trivial⟩ (by decide +kernel)
theorem p195793235955618920038555417011529 : Nat.Prime 195793235955618920038555417011529 := luc 195793235955618920038555417011529 13 [2, 2, 2, 3, 3, 3, 67943, 13341332682707544616549181] ⟨p2, p2, p2, p3, p3, p3, p67943, p13341332682707544616549181, trivial⟩ (by decide +kernel)
theorem p425420013811908277416478698175549 : Nat.Prime 425420013811908277416478698175549 := luc 425420013811908277416478698175549 10 [2, 2, 3, 7, 11, 1039, 9466829, 152232793, 307480551019] ⟨p2, p2, p3, p7, p11, p1039, p9466829, p152232793, p307480551019, trivial⟩ (by decide +kernel)
theorem p1147201557932817171271619886588623 : Nat.Prime 1147201557932817171271619886588623 := luc 1147201557932817171271619886588623 5 [2, 17, 1109, 1433, 2957, 5171, 1388536218100195237] ⟨p2, p17, p1109, p1433, p2957, p5171, p1388536218100195237, trivial⟩ (by decide +kernel)
theorem p2104959250496839839585102684453101 : Nat.Prime 2104959250496839839585102684453101 := luc 2104959250496839839585102684453101 2 [2, 2, 5, 5, 59, 33601, 10617920726213454298853609] ⟨p2, p2, p5, p5, p59, p33601, p10617920726213454298853609, trivial⟩ (by decide +kernel)
theorem p2349518831467427040462665004138349 : Nat.Prime 2349518831467427040462665004138349 := luc 2349518831467427040462665004138349 2 [2, 2, 3, 195793235955618920038555417011529] ⟨p2, p2, p3, p195793235955618920038555417011529, trivial⟩ (by decide +kernel)
theorem p4679620151930991051581265274766749 : Nat.Prime 4679620151930991051581265274766749 := luc 4679620151930991051581265274766749 2 [2, 2, 3, 109, 1087, 1301, 2137, 3943, 7159, 41938448151227] ⟨p2, p2, p3, p109, p1087, p1301, p2137, p3943, p7159, p41938448151227, trivial⟩ (by decide +kernel)
theorem p25310054911127314340544866821843507 : Nat.Prime 25310054911127314340544866821843507 := luc 25310054911127314340544866821843507 2 [2, 3, 3, 37, 509, 1386773, 34947779, 1540551132853247] ⟨p2, p3, p3, p37, p509, p1386773, p34947779, p1540551132853247, trivial⟩ (by decide +kernel)
theorem p29647043982873924673238837943202399 : Nat.Prime 29647043982873924673238837943202399 := luc 29647043982873924673238837943202399 3 [2, 3, 53, 227, 233, 823, 175783, 12184165575468836419] ⟨p2, p3, p53, p227, p233, p823, p175783, p12184165575468836419, trivial⟩ (by decide +kernel)
theorem p51475821671240901567393594684103789 : Nat.Prime 51475821671240901567393594684103789 := luc 51475821671240901567393594684103789 2 [2, 2, 3, 439, 5653, 23790589, 72656310681991866623] ⟨p2, p2, p3, p439, p5653, p23790589, p72656310681991866623, trivial⟩ (by decide +kernel)
theorem p52581979005695809608484232146377823 : Nat.Prime 52581979005695809608484232146377823 := luc 52581979005695809608484232146377823 3 [2, 3, 163, 45980687, 1169291026671707163109177] ⟨p2, p3, p163, p45980687, p1169291026671707163109177, trivial⟩ (by decide +kernel)
theorem p566234038383649916751502265741290249 : Nat.Prime 566234038383649916751502265741290249 := luc 566234038383649916751502265741290249 13 [2, 2, 2, 3, 18441167, 87244413791, 14664211017020891] ⟨p2, p2, p2, p3, p18441167, p87244413791, p14664211017020891, trivial⟩ (by decide +kernel)
theorem p6228574422220149083623177680612823969 : Nat.Prime 6228574422220149083623177680612823969 := luc 6228574422220149083623177680612823969 7 [2, 2, 2, 2, 2, 3, 59, 9633961, 114145955909398857766889317] ⟨p2, p2, p2, p2, p2, p3, p59, p9633961, p114145955909398857766889317, trivial⟩ (by decide +kernel)
theorem p68514318644421639919854954486730290349 : Nat.Prime 68514318644421639919854954486730290349 := luc 68514318644421639919854954486730290349 2 [2, 2, 3, 293, 367, 723964781428813, 73341362332929143] ⟨p2, p2, p3, p293, p367, p723964781428813, p73341362332929143, trivial⟩ (by decide +kernel)
theorem s1 : Prefix 5 21 := jump first (direct 3 29 1 (by decide +kernel)) (by decide)
theorem s2 : Prefix 27 269 := restart s1 p269
theorem s3 : Prefix 297 2969 := restart s2 p2969
theorem s4 : Prefix 299 2961 := jump s3 (direct 297 2969 1 (by decide +kernel)) (by decide)
theorem s5 : Prefix 3261 32609 := restart s4 p32609
theorem s6 : Prefix 3267 32591 := jump s5 (direct 3261 32609 5 (by decide +kernel)) (by decide)
theorem s7 : Prefix 3274 32578 := jump s6 (direct 3267 32591 6 (by decide +kernel)) (by decide)
theorem s8 : Prefix 3384 32332 := jump s7 (direct 3274 32578 109 (by decide +kernel)) (by decide)
theorem s9 : Prefix 35717 357169 := restart s8 p357169
theorem s10 : Prefix 35719 357147 := jump s9 (direct 35717 357169 1 (by decide +kernel)) (by decide)
theorem s11 : Prefix 392867 3928669 := restart s10 p3928669
theorem s12 : Prefix 392869 3928665 := jump s11 (direct 392867 3928669 1 (by decide +kernel)) (by decide)
theorem s13 : Prefix 392924 3928454 := jump s12 (direct 392869 3928665 54 (by decide +kernel)) (by decide)
theorem s14 : Prefix 4321379 43213789 := restart s13 p43213789
theorem s15 : Prefix 4321381 43213785 := jump s14 (direct 4321379 43213789 1 (by decide +kernel)) (by decide)
theorem s16 : Prefix 4321386 43213768 := jump s15 (direct 4321381 43213785 4 (by decide +kernel)) (by decide)
theorem s17 : Prefix 4326920 43192994 := jump s16 (factored 4321386 43213768 5533 [15241, 31189] ⟨p15241, p31189, trivial⟩ (by decide +kernel)) (by decide)
theorem s18 : Prefix 4326931 43192941 := jump s17 (direct 4326920 43192994 10 (by decide +kernel)) (by decide)
theorem s19 : Prefix 4327888 43190096 := jump s18 (factored 4326931 43192941 956 [1889, 251561] ⟨p1889, p251561, trivial⟩ (by decide +kernel)) (by decide)
theorem s20 : Prefix 4327891 43190091 := jump s19 (direct 4327888 43190096 2 (by decide +kernel)) (by decide)
theorem s21 : Prefix 4327965 43189585 := jump s20 (direct 4327891 43190091 73 (by decide +kernel)) (by decide)
theorem s22 : Prefix 4328047 43189391 := jump s21 (direct 4327965 43189585 81 (by decide +kernel)) (by decide)
theorem s23 : Prefix 4328050 43189386 := jump s22 (direct 4328047 43189391 2 (by decide +kernel)) (by decide)
theorem s24 : Prefix 4333540 43178070 := jump s23 (factored 4328050 43189386 5489 [5827, 81547] ⟨p5827, p81547, trivial⟩ (by decide +kernel)) (by decide)
theorem s25 : Prefix 4333541 43177823 := jump s24 (direct 4333540 43178070 0 (by decide +kernel)) (by decide)
theorem s26 : Prefix 47511365 475113649 := restart s25 p475113649
theorem s27 : Prefix 47511367 475113645 := jump s26 (direct 47511365 475113649 1 (by decide +kernel)) (by decide)
theorem s28 : Prefix 47511389 475113571 := jump s27 (direct 47511367 475113645 21 (by decide +kernel)) (by decide)
theorem s29 : Prefix 47511391 475113567 := jump s28 (direct 47511389 475113571 1 (by decide +kernel)) (by decide)
theorem s30 : Prefix 47511397 475113551 := jump s29 (direct 47511391 475113567 5 (by decide +kernel)) (by decide)
theorem s31 : Prefix 47511400 475113546 := jump s30 (direct 47511397 475113551 2 (by decide +kernel)) (by decide)
theorem s32 : Prefix 47511406 475113534 := jump s31 (direct 47511400 475113546 5 (by decide +kernel)) (by decide)
theorem s33 : Prefix 47514195 475107279 := jump s32 (factored 47511406 475113534 2788 [3467, 1507427] ⟨p3467, p1507427, trivial⟩ (by decide +kernel)) (by decide)
theorem s34 : Prefix 47514196 475107228 := jump s33 (direct 47514195 475107279 0 (by decide +kernel)) (by decide)
theorem s35 : Prefix 47514472 475106132 := jump s34 (factored 47514196 475107228 275 [821, 6365669] ⟨p821, p6365669, trivial⟩ (by decide +kernel)) (by decide)
theorem s36 : Prefix 47514475 475106121 := jump s35 (direct 47514472 475106132 2 (by decide +kernel)) (by decide)
theorem s37 : Prefix 522620597 5226205969 := restart s36 p5226205969
theorem s38 : Prefix 522620599 5226205965 := jump s37 (direct 522620597 5226205969 1 (by decide +kernel)) (by decide)
theorem s39 : Prefix 522620652 5226205812 := jump s38 (direct 522620599 5226205965 52 (by decide +kernel)) (by decide)
theorem s40 : Prefix 522620653 5226205809 := jump s39 (direct 522620652 5226205812 0 (by decide +kernel)) (by decide)
theorem s41 : Prefix 522624260 5226192104 := jump s40 (factored 522620653 5226205809 3606 [10099, 5692471] ⟨p10099, p5692471, trivial⟩ (by decide +kernel)) (by decide)
theorem s42 : Prefix 522624261 5226192097 := jump s41 (direct 522624260 5226192104 0 (by decide +kernel)) (by decide)
theorem s43 : Prefix 522624836 5226190430 := jump s42 (factored 522624261 5226192097 574 [1093, 52596673] ⟨p1093, p52596673, trivial⟩ (by decide +kernel)) (by decide)
theorem s44 : Prefix 522624851 5226190373 := jump s43 (direct 522624836 5226190430 14 (by decide +kernel)) (by decide)
theorem s45 : Prefix 522624860 5226190354 := jump s44 (direct 522624851 5226190373 8 (by decide +kernel)) (by decide)
theorem s46 : Prefix 522624862 5226190344 := jump s45 (direct 522624860 5226190354 1 (by decide +kernel)) (by decide)
theorem s47 : Prefix 5748815207 57488152069 := restart s46 p57488152069
theorem s48 : Prefix 5748815209 57488152065 := jump s47 (direct 5748815207 57488152069 1 (by decide +kernel)) (by decide)
theorem s49 : Prefix 5748815298 57488151810 := jump s48 (direct 5748815209 57488152065 88 (by decide +kernel)) (by decide)
theorem s50 : Prefix 5748815299 57488151807 := jump s49 (direct 5748815298 57488151810 0 (by decide +kernel)) (by decide)
theorem s51 : Prefix 5748816596 57488148580 := jump s50 (factored 5748815299 57488151807 1296 [1931, 4219, 77621] ⟨p1931, p4219, p77621, trivial⟩ (by decide +kernel)) (by decide)
theorem s52 : Prefix 5748816598 57488148492 := jump s51 (direct 5748816596 57488148580 1 (by decide +kernel)) (by decide)
theorem s53 : Prefix 5749013728 57487404884 := jump s52 (factored 5748816598 57488148492 197129 [546479, 1157171] ⟨p546479, p1157171, trivial⟩ (by decide +kernel)) (by decide)
theorem s54 : Prefix 5749013729 57487404871 := jump s53 (direct 5749013728 57487404884 0 (by decide +kernel)) (by decide)
theorem s55 : Prefix 5749013731 57487404867 := jump s54 (direct 5749013729 57487404871 1 (by decide +kernel)) (by decide)
theorem s56 : Prefix 5749013744 57487404832 := jump s55 (direct 5749013731 57487404867 12 (by decide +kernel)) (by decide)
theorem s57 : Prefix 5749013746 57487404828 := jump s56 (direct 5749013744 57487404832 1 (by decide +kernel)) (by decide)
theorem s58 : Prefix 5749299051 57486728125 := jump s57 (factored 5749013746 57487404828 285304 [391399, 1615651] ⟨p391399, p1615651, trivial⟩ (by decide +kernel)) (by decide)
theorem s59 : Prefix 63236027177 632360271769 := restart s58 p632360271769
theorem s60 : Prefix 63236027179 632360271765 := jump s59 (direct 63236027177 632360271769 1 (by decide +kernel)) (by decide)
theorem s61 : Prefix 63236027180 632360271748 := jump s60 (direct 63236027179 632360271765 0 (by decide +kernel)) (by decide)
theorem s62 : Prefix 63236027182 632360271744 := jump s61 (direct 63236027180 632360271748 1 (by decide +kernel)) (by decide)
theorem s63 : Prefix 63236027188 632360271732 := jump s62 (direct 63236027182 632360271744 5 (by decide +kernel)) (by decide)
theorem s64 : Prefix 63236027196 632360271712 := jump s63 (direct 63236027188 632360271732 7 (by decide +kernel)) (by decide)
theorem s65 : Prefix 63236027218 632360271630 := jump s64 (direct 63236027196 632360271712 21 (by decide +kernel)) (by decide)
theorem s66 : Prefix 63236027254 632360271536 := jump s65 (direct 63236027218 632360271630 35 (by decide +kernel)) (by decide)
theorem s67 : Prefix 63236027257 632360271531 := jump s66 (direct 63236027254 632360271536 2 (by decide +kernel)) (by decide)
theorem s68 : Prefix 63236074720 632360171756 := jump s67 (factored 63236027257 632360271531 47462 [52313, 132968153] ⟨p52313, p132968153, trivial⟩ (by decide +kernel)) (by decide)
theorem s69 : Prefix 63236074723 632360171751 := jump s68 (direct 63236074720 632360171756 2 (by decide +kernel)) (by decide)
theorem s70 : Prefix 63236076876 632360164606 := jump s69 (factored 63236074723 632360171751 2152 [4993, 1393142893] ⟨p4993, p1393142893, trivial⟩ (by decide +kernel)) (by decide)
theorem s71 : Prefix 63236076889 632360164575 := jump s70 (direct 63236076876 632360164606 12 (by decide +kernel)) (by decide)
theorem s72 : Prefix 63236076911 632360164531 := jump s71 (direct 63236076889 632360164575 21 (by decide +kernel)) (by decide)
theorem s73 : Prefix 63236076913 632360164527 := jump s72 (direct 63236076911 632360164531 1 (by decide +kernel)) (by decide)
theorem s74 : Prefix 63236307024 632359411780 := jump s73 (factored 63236076913 632360164527 230110 [522637, 13309357] ⟨p522637, p13309357, trivial⟩ (by decide +kernel)) (by decide)
theorem s75 : Prefix 695595718805 6955957188049 := restart s74 p6955957188049
theorem s76 : Prefix 695595718807 6955957188045 := jump s75 (direct 695595718805 6955957188049 1 (by decide +kernel)) (by decide)
theorem s77 : Prefix 7651552906853 76515529068529 := restart s76 p76515529068529
theorem s78 : Prefix 7651552906855 76515529068525 := jump s77 (direct 7651552906853 76515529068529 1 (by decide +kernel)) (by decide)
theorem s79 : Prefix 84167081975381 841670819753809 := restart s78 p841670819753809
theorem s80 : Prefix 84167081975383 841670819753805 := jump s79 (direct 84167081975381 841670819753809 1 (by decide +kernel)) (by decide)
theorem s81 : Prefix 925837901729189 9258379017291889 := restart s80 p9258379017291889
theorem s82 : Prefix 925837901729191 9258379017291885 := jump s81 (direct 925837901729189 9258379017291889 1 (by decide +kernel)) (by decide)
theorem s83 : Prefix 925837910672385 9258378997418119 := jump s82 (factored 925837901729191 9258379017291885 8943193 [10930573, 9317184853] ⟨p10930573, p9317184853, trivial⟩ (by decide +kernel)) (by decide)
theorem s84 : Prefix 925837910672419 9258378997418049 := jump s83 (direct 925837910672385 9258378997418119 33 (by decide +kernel)) (by decide)
theorem s85 : Prefix 925837910672434 9258378997418012 := jump s84 (direct 925837910672419 9258378997418049 14 (by decide +kernel)) (by decide)
theorem s86 : Prefix 925837910672435 9258378997418005 := jump s85 (direct 925837910672434 9258378997418012 0 (by decide +kernel)) (by decide)
theorem s87 : Prefix 925837910672437 9258378997418001 := jump s86 (direct 925837910672435 9258378997418005 1 (by decide +kernel)) (by decide)
theorem s88 : Prefix 925837910677491 9258378997387149 := jump s87 (factored 925837910672437 9258378997418001 5053 [25799, 3947523899411] ⟨p25799, p3947523899411, trivial⟩ (by decide +kernel)) (by decide)
theorem s89 : Prefix 925837910677492 9258378997387146 := jump s88 (direct 925837910677491 9258378997387149 0 (by decide +kernel)) (by decide)
theorem s90 : Prefix 925837910677500 9258378997387122 := jump s89 (direct 925837910677492 9258378997387146 7 (by decide +kernel)) (by decide)
theorem s91 : Prefix 925837910677501 9258378997387119 := jump s90 (direct 925837910677500 9258378997387122 0 (by decide +kernel)) (by decide)
theorem s92 : Prefix 925837910677943 9258378997386107 := jump s91 (factored 925837910677501 9258378997387119 441 [571, 54413, 3277848383] ⟨p571, p54413, p3277848383, trivial⟩ (by decide +kernel)) (by decide)
theorem s93 : Prefix 925837910678159 9258378997385513 := jump s92 (factored 925837910677943 9258378997386107 215 [379, 5741, 46805930531] ⟨p379, p5741, p46805930531, trivial⟩ (by decide +kernel)) (by decide)
theorem s94 : Prefix 925837910678181 9258378997384461 := jump s93 (direct 925837910678159 9258378997385513 21 (by decide +kernel)) (by decide)
theorem s95 : Prefix 925837910678182 9258378997384440 := jump s94 (direct 925837910678181 9258378997384461 0 (by decide +kernel)) (by decide)
theorem s96 : Prefix 925837910678252 9258378997384040 := jump s95 (direct 925837910678182 9258378997384440 69 (by decide +kernel)) (by decide)
theorem s97 : Prefix 925837910678259 9258378997384027 := jump s96 (direct 925837910678252 9258378997384040 6 (by decide +kernel)) (by decide)
theorem s98 : Prefix 925837910679976 9258378997365020 := jump s97 (factored 925837910678259 9258378997384027 1716 [17291, 5889894689759] ⟨p17291, p5889894689759, trivial⟩ (by decide +kernel)) (by decide)
theorem s99 : Prefix 925837910679979 9258378997365009 := jump s98 (direct 925837910679976 9258378997365020 2 (by decide +kernel)) (by decide)
theorem s100 : Prefix 925837910679981 9258378997365001 := jump s99 (direct 925837910679979 9258378997365009 1 (by decide +kernel)) (by decide)
theorem s101 : Prefix 925837912620734 9258378982345940 := jump s100 (factored 925837910679981 9258378997365001 1940752 [13078309, 7787105281] ⟨p13078309, p7787105281, trivial⟩ (by decide +kernel)) (by decide)
theorem s102 : Prefix 925837912622656 9258378982289102 := jump s101 (factored 925837912620734 9258378982345940 1921 [54917, 1854474369497] ⟨p54917, p1854474369497, trivial⟩ (by decide +kernel)) (by decide)
theorem s103 : Prefix 925837912622659 9258378982289097 := jump s102 (direct 925837912622656 9258378982289102 2 (by decide +kernel)) (by decide)
theorem s104 : Prefix 925837912622663 9258378982289087 := jump s103 (direct 925837912622659 9258378982289097 3 (by decide +kernel)) (by decide)
theorem s105 : Prefix 925837912622666 9258378982289074 := jump s104 (direct 925837912622663 9258378982289087 2 (by decide +kernel)) (by decide)
theorem s106 : Prefix 925837912622668 9258378982289070 := jump s105 (direct 925837912622666 9258378982289074 1 (by decide +kernel)) (by decide)
theorem s107 : Prefix 925837912622674 9258378982289048 := jump s106 (direct 925837912622668 9258378982289070 5 (by decide +kernel)) (by decide)
theorem s108 : Prefix 925837912622677 9258378982289043 := jump s107 (direct 925837912622674 9258378982289048 2 (by decide +kernel)) (by decide)
theorem s109 : Prefix 10184216894911721 101842168949117209 := restart s108 p101842168949117209
theorem s110 : Prefix 10184216894911723 101842168949117205 := jump s109 (direct 10184216894911721 101842168949117209 1 (by decide +kernel)) (by decide)
theorem s111 : Prefix 10184216894911742 101842168949117158 := jump s110 (direct 10184216894911723 101842168949117205 18 (by decide +kernel)) (by decide)
theorem s112 : Prefix 10184216894911744 101842168949117154 := jump s111 (direct 10184216894911742 101842168949117158 1 (by decide +kernel)) (by decide)
theorem s113 : Prefix 10184216894911750 101842168949117142 := jump s112 (direct 10184216894911744 101842168949117154 5 (by decide +kernel)) (by decide)
theorem s114 : Prefix 112026385844028893 1120263858440288929 := restart s113 p1120263858440288929
theorem s115 : Prefix 112026385844028895 1120263858440288925 := jump s114 (direct 112026385844028893 1120263858440288929 1 (by decide +kernel)) (by decide)
theorem s116 : Prefix 112026385844028918 1120263858440288880 := jump s115 (direct 112026385844028895 1120263858440288925 22 (by decide +kernel)) (by decide)
theorem s117 : Prefix 112026385844028919 1120263858440288877 := jump s116 (direct 112026385844028918 1120263858440288880 0 (by decide +kernel)) (by decide)
theorem s118 : Prefix 112026385844028920 1120263858440288870 := jump s117 (direct 112026385844028919 1120263858440288877 0 (by decide +kernel)) (by decide)
theorem s119 : Prefix 112026385844028985 1120263858440288657 := jump s118 (direct 112026385844028920 1120263858440288870 64 (by decide +kernel)) (by decide)
theorem s120 : Prefix 112026385844028988 1120263858440288652 := jump s119 (direct 112026385844028985 1120263858440288657 2 (by decide +kernel)) (by decide)
theorem s121 : Prefix 112026385844028994 1120263858440288628 := jump s120 (direct 112026385844028988 1120263858440288652 5 (by decide +kernel)) (by decide)
theorem s122 : Prefix 1232290244284317623 12322902442843176229 := restart s121 p12322902442843176229
theorem s123 : Prefix 1232290244284317625 12322902442843176225 := jump s122 (direct 1232290244284317623 12322902442843176229 1 (by decide +kernel)) (by decide)
theorem s124 : Prefix 1232290244286643839 12322902442838006859 := jump s123 (factored 1232290244284317625 12322902442843176225 2326213 [2843153, 47676620593853] ⟨p2843153, p47676620593853, trivial⟩ (by decide +kernel)) (by decide)
theorem s125 : Prefix 1232290244286643840 12322902442838006856 := jump s124 (direct 1232290244286643839 12322902442838006859 0 (by decide +kernel)) (by decide)
theorem s126 : Prefix 1232290244286733590 12322902442837822816 := jump s125 (factored 1232290244286643840 12322902442838006856 89749 [94291, 1437591359421859] ⟨p94291, p1437591359421859, trivial⟩ (by decide +kernel)) (by decide)
theorem s127 : Prefix 1232290244286733597 12322902442837822797 := jump s126 (direct 1232290244286733590 12322902442837822816 6 (by decide +kernel)) (by decide)
theorem s128 : Prefix 1232290244286733608 12322902442837822770 := jump s127 (direct 1232290244286733597 12322902442837822797 10 (by decide +kernel)) (by decide)
theorem s129 : Prefix 1232290244286733609 12322902442837822737 := jump s128 (direct 1232290244286733608 12322902442837822770 0 (by decide +kernel)) (by decide)
theorem s130 : Prefix 1232290244286733616 12322902442837822724 := jump s129 (direct 1232290244286733609 12322902442837822737 6 (by decide +kernel)) (by decide)
theorem s131 : Prefix 1232290244286733645 12322902442837822659 := jump s130 (direct 1232290244286733616 12322902442837822724 28 (by decide +kernel)) (by decide)
theorem s132 : Prefix 1232290244286733651 12322902442837822647 := jump s131 (direct 1232290244286733645 12322902442837822659 5 (by decide +kernel)) (by decide)
theorem s133 : Prefix 13555192687124556299 135551926871245562989 := restart s132 p135551926871245562989
theorem s134 : Prefix 13555192687124556301 135551926871245562985 := jump s133 (direct 13555192687124556299 135551926871245562989 1 (by decide +kernel)) (by decide)
theorem s135 : Prefix 13555192687124556310 135551926871245562916 := jump s134 (direct 13555192687124556301 135551926871245562985 8 (by decide +kernel)) (by decide)
theorem s136 : Prefix 13555192687124558895 135551926871245550793 := jump s135 (factored 13555192687124556310 135551926871245562916 2584 [9539, 156313156052385071] ⟨p9539, p156313156052385071, trivial⟩ (by decide +kernel)) (by decide)
theorem s137 : Prefix 13555192687124558896 135551926871245550790 := jump s136 (direct 13555192687124558895 135551926871245550793 0 (by decide +kernel)) (by decide)
theorem s138 : Prefix 13555192687124558902 135551926871245550778 := jump s137 (direct 13555192687124558896 135551926871245550790 5 (by decide +kernel)) (by decide)
theorem s139 : Prefix 13555192687124558907 135551926871245550751 := jump s138 (direct 13555192687124558902 135551926871245550778 4 (by decide +kernel)) (by decide)
theorem s140 : Prefix 13555192687124558908 135551926871245550748 := jump s139 (direct 13555192687124558907 135551926871245550751 0 (by decide +kernel)) (by decide)
theorem s141 : Prefix 13555192687124559212 135551926871245550134 := jump s140 (factored 13555192687124558908 135551926871245550748 303 [311, 214445669, 22357369891] ⟨p311, p214445669, p22357369891, trivial⟩ (by decide +kernel)) (by decide)
theorem s142 : Prefix 13555192687124559214 135551926871245550130 := jump s141 (direct 13555192687124559212 135551926871245550134 1 (by decide +kernel)) (by decide)
theorem s143 : Prefix 13555192687124559217 135551926871245550111 := jump s142 (direct 13555192687124559214 135551926871245550130 2 (by decide +kernel)) (by decide)
theorem s144 : Prefix 13555192687124559220 135551926871245550106 := jump s143 (direct 13555192687124559217 135551926871245550111 2 (by decide +kernel)) (by decide)
theorem s145 : Prefix 149107119558370109327 1491071195583701093269 := restart s144 p1491071195583701093269
theorem s146 : Prefix 149107119558370109329 1491071195583701093265 := jump s145 (direct 149107119558370109327 1491071195583701093269 1 (by decide +kernel)) (by decide)
theorem s147 : Prefix 1640178315142071202595 16401783151420712025949 := restart s146 p16401783151420712025949
theorem s148 : Prefix 1640178315142071202597 16401783151420712025945 := jump s147 (direct 1640178315142071202595 16401783151420712025949 1 (by decide +kernel)) (by decide)
theorem s149 : Prefix 1640178315142071202710 16401783151420712025622 := jump s148 (direct 1640178315142071202597 16401783151420712025945 112 (by decide +kernel)) (by decide)
theorem s150 : Prefix 1640178315142071202714 16401783151420712025600 := jump s149 (direct 1640178315142071202710 16401783151420712025622 3 (by decide +kernel)) (by decide)
theorem s151 : Prefix 1640178315142071202912 16401783151420712024474 := jump s150 (factored 1640178315142071202714 16401783151420712025600 197 [929, 194208411911332435181] ⟨p929, p194208411911332435181, trivial⟩ (by decide +kernel)) (by decide)
theorem s152 : Prefix 1640178315142071202915 16401783151420712024469 := jump s151 (direct 1640178315142071202912 16401783151420712024474 2 (by decide +kernel)) (by decide)
theorem s153 : Prefix 1640178315142071202916 16401783151420712024462 := jump s152 (direct 1640178315142071202915 16401783151420712024469 0 (by decide +kernel)) (by decide)
theorem s154 : Prefix 1640178315142071202966 16401783151420712024352 := jump s153 (direct 1640178315142071202916 16401783151420712024462 49 (by decide +kernel)) (by decide)
theorem s155 : Prefix 1640178315142071203106 16401783151420712024050 := jump s154 (factored 1640178315142071202966 16401783151420712024352 139 [163, 8171, 135463076934233093] ⟨p163, p8171, p135463076934233093, trivial⟩ (by decide +kernel)) (by decide)
theorem s156 : Prefix 1640178315142071203110 16401783151420712024004 := jump s155 (direct 1640178315142071203106 16401783151420712024050 3 (by decide +kernel)) (by decide)
theorem s157 : Prefix 1640178315142071203124 16401783151420712023840 := jump s156 (direct 1640178315142071203110 16401783151420712024004 13 (by decide +kernel)) (by decide)
theorem s158 : Prefix 1640178315142071203125 16401783151420712023809 := jump s157 (direct 1640178315142071203124 16401783151420712023840 0 (by decide +kernel)) (by decide)
theorem s159 : Prefix 1640178315142071203221 16401783151420712022015 := jump s158 (direct 1640178315142071203125 16401783151420712023809 95 (by decide +kernel)) (by decide)
theorem s160 : Prefix 1640178315142071203225 16401783151420712021659 := jump s159 (direct 1640178315142071203221 16401783151420712022015 3 (by decide +kernel)) (by decide)
theorem s161 : Prefix 1640178315142071203227 16401783151420712021655 := jump s160 (direct 1640178315142071203225 16401783151420712021659 1 (by decide +kernel)) (by decide)
theorem s162 : Prefix 1640178315142071203247 16401783151420712021613 := jump s161 (direct 1640178315142071203227 16401783151420712021655 19 (by decide +kernel)) (by decide)
theorem s163 : Prefix 1640178315142071203248 16401783151420712021610 := jump s162 (direct 1640178315142071203247 16401783151420712021613 0 (by decide +kernel)) (by decide)
theorem s164 : Prefix 1640178315142071203256 16401783151420712021592 := jump s163 (direct 1640178315142071203248 16401783151420712021610 7 (by decide +kernel)) (by decide)
theorem s165 : Prefix 1640178315142071203257 16401783151420712021589 := jump s164 (direct 1640178315142071203256 16401783151420712021592 0 (by decide +kernel)) (by decide)
theorem s166 : Prefix 18041961466562783224847 180419614665627832248469 := restart s165 p180419614665627832248469
theorem s167 : Prefix 18041961466562783224849 180419614665627832248465 := jump s166 (direct 18041961466562783224847 180419614665627832248469 1 (by decide +kernel)) (by decide)
theorem s168 : Prefix 198461576132190615473315 1984615761321906154733149 := restart s167 p1984615761321906154733149
theorem s169 : Prefix 198461576132190615473317 1984615761321906154733145 := jump s168 (direct 198461576132190615473315 1984615761321906154733149 1 (by decide +kernel)) (by decide)
theorem s170 : Prefix 2183077337454096770206463 21830773374540967702064629 := restart s169 p21830773374540967702064629
theorem s171 : Prefix 2183077337454096770206465 21830773374540967702064625 := jump s170 (direct 2183077337454096770206463 21830773374540967702064629 1 (by decide +kernel)) (by decide)
theorem s172 : Prefix 2183077337454096770206466 21830773374540967702064608 := jump s171 (direct 2183077337454096770206465 21830773374540967702064625 0 (by decide +kernel)) (by decide)
theorem s173 : Prefix 2183077337454096770206468 21830773374540967702064598 := jump s172 (direct 2183077337454096770206466 21830773374540967702064608 1 (by decide +kernel)) (by decide)
theorem s174 : Prefix 2183077337454096770206469 21830773374540967702064591 := jump s173 (direct 2183077337454096770206468 21830773374540967702064598 0 (by decide +kernel)) (by decide)
theorem s175 : Prefix 2183077337454096770206472 21830773374540967702064576 := jump s174 (direct 2183077337454096770206469 21830773374540967702064591 2 (by decide +kernel)) (by decide)
theorem s176 : Prefix 2183077337454096770206476 21830773374540967702064542 := jump s175 (direct 2183077337454096770206472 21830773374540967702064576 3 (by decide +kernel)) (by decide)
theorem s177 : Prefix 2183077337454096770206482 21830773374540967702064490 := jump s176 (direct 2183077337454096770206476 21830773374540967702064542 5 (by decide +kernel)) (by decide)
theorem s178 : Prefix 2183077337454096770206483 21830773374540967702064487 := jump s177 (direct 2183077337454096770206482 21830773374540967702064490 0 (by decide +kernel)) (by decide)
theorem s179 : Prefix 2183077337454096770206486 21830773374540967702064474 := jump s178 (direct 2183077337454096770206483 21830773374540967702064487 2 (by decide +kernel)) (by decide)
theorem s180 : Prefix 2183077337454096770206489 21830773374540967702064469 := jump s179 (direct 2183077337454096770206486 21830773374540967702064474 2 (by decide +kernel)) (by decide)
theorem s181 : Prefix 24013850711995064472270959 240138507119950644722709589 := restart s180 p240138507119950644722709589
theorem s182 : Prefix 24013850711995064472270961 240138507119950644722709585 := jump s181 (direct 24013850711995064472270959 240138507119950644722709589 1 (by decide +kernel)) (by decide)
theorem s183 : Prefix 24013850711995064472388064 240138507119950644722270444 := jump s182 (factored 24013850711995064472270961 240138507119950644722709585 117102 [322039, 940968647, 8717076737693] ⟨p322039, p940968647, p8717076737693, trivial⟩ (by decide +kernel)) (by decide)
theorem s184 : Prefix 24013850711995064472388169 240138507119950644722269459 := jump s183 (direct 24013850711995064472388064 240138507119950644722270444 104 (by decide +kernel)) (by decide)
theorem s185 : Prefix 24013850711995064472388170 240138507119950644722269452 := jump s184 (direct 24013850711995064472388169 240138507119950644722269459 0 (by decide +kernel)) (by decide)
theorem s186 : Prefix 24013850711995064472388171 240138507119950644722269449 := jump s185 (direct 24013850711995064472388170 240138507119950644722269452 0 (by decide +kernel)) (by decide)
theorem s187 : Prefix 24013850711995064472388176 240138507119950644722269434 := jump s186 (direct 24013850711995064472388171 240138507119950644722269449 4 (by decide +kernel)) (by decide)
theorem s188 : Prefix 24013850711995064472388177 240138507119950644722269431 := jump s187 (direct 24013850711995064472388176 240138507119950644722269434 0 (by decide +kernel)) (by decide)
theorem s189 : Prefix 24013850711995064472390124 240138507119950644722260256 := jump s188 (factored 24013850711995064472388177 240138507119950644722269431 1946 [7229, 40177, 37384891, 243277891463] ⟨p7229, p40177, p37384891, p243277891463, trivial⟩ (by decide +kernel)) (by decide)
theorem s190 : Prefix 24013850711995064472390125 240138507119950644722260239 := jump s189 (direct 24013850711995064472390124 240138507119950644722260256 0 (by decide +kernel)) (by decide)
theorem s191 : Prefix 24013850711995064472390128 240138507119950644722260224 := jump s190 (direct 24013850711995064472390125 240138507119950644722260239 2 (by decide +kernel)) (by decide)
theorem s192 : Prefix 24013850711995064477463048 240138507119950644688465718 := jump s191 (factored 24013850711995064472390128 240138507119950644722260224 5072919 [28721587, 91969972909904215667] ⟨p28721587, p91969972909904215667, trivial⟩ (by decide +kernel)) (by decide)
theorem s193 : Prefix 24013850711995064477463059 240138507119950644688465697 := jump s192 (direct 24013850711995064477463048 240138507119950644688465718 10 (by decide +kernel)) (by decide)
theorem s194 : Prefix 24013850711996805973479332 240138507119939324921277478 := jump s193 (factored 24013850711995064477463059 240138507119950644688465697 1741496016272 [9578271171947, 275782918535027] ⟨p9578271171947, p275782918535027, trivial⟩ (by decide +kernel)) (by decide)
theorem s195 : Prefix 24013850711996805973479334 240138507119939324921277468 := jump s194 (direct 24013850711996805973479332 240138507119939324921277478 1 (by decide +kernel)) (by decide)
theorem s196 : Prefix 24013850711996805973479341 240138507119939324921277451 := jump s195 (direct 24013850711996805973479334 240138507119939324921277468 6 (by decide +kernel)) (by decide)
theorem s197 : Prefix 24013850711996805973479343 240138507119939324921277441 := jump s196 (direct 24013850711996805973479341 240138507119939324921277451 1 (by decide +kernel)) (by decide)
theorem s198 : Prefix 24013850711996806101855068 240138507119939320714527370 := jump s197 (factored 24013850711996805973479343 240138507119939324921277441 128375724 [4078374347, 647690318144147867] ⟨p4078374347, p647690318144147867, trivial⟩ (by decide +kernel)) (by decide)
theorem s199 : Prefix 24013850711996806101855069 240138507119939320714527363 := jump s198 (direct 24013850711996806101855068 240138507119939320714527370 0 (by decide +kernel)) (by decide)
theorem s200 : Prefix 24013850711996806101855070 240138507119939320714527360 := jump s199 (direct 24013850711996806101855069 240138507119939320714527363 0 (by decide +kernel)) (by decide)
theorem s201 : Prefix 24013850711996806101855074 240138507119939320714527338 := jump s200 (direct 24013850711996806101855070 240138507119939320714527360 3 (by decide +kernel)) (by decide)
theorem s202 : Prefix 24013850711996806103785455 240138507119939320704003075 := jump s201 (factored 24013850711996806101855074 240138507119939320714527338 1930380 [8593883, 6061032881, 50712896323] ⟨p8593883, p6061032881, p50712896323, trivial⟩ (by decide +kernel)) (by decide)
theorem s203 : Prefix 24013850711996806103785456 240138507119939320704003072 := jump s202 (direct 24013850711996806103785455 240138507119939320704003075 0 (by decide +kernel)) (by decide)
theorem s204 : Prefix 24013850711996806103942630 240138507119939320703559146 := jump s203 (factored 24013850711996806103785456 240138507119939320704003072 157173 [286753, 41729851313, 220749477401] ⟨p286753, p41729851313, p220749477401, trivial⟩ (by decide +kernel)) (by decide)
theorem s205 : Prefix 24013850711996806103942637 240138507119939320703559133 := jump s204 (direct 24013850711996806103942630 240138507119939320703559146 6 (by decide +kernel)) (by decide)
theorem s206 : Prefix 24013850711996806103942646 240138507119939320703559112 := jump s205 (direct 24013850711996806103942637 240138507119939320703559133 8 (by decide +kernel)) (by decide)
theorem s207 : Prefix 24013850711996806103942653 240138507119939320703558999 := jump s206 (direct 24013850711996806103942646 240138507119939320703559112 6 (by decide +kernel)) (by decide)
theorem s208 : Prefix 24013850711996806103942656 240138507119939320703558994 := jump s207 (direct 24013850711996806103942653 240138507119939320703558999 2 (by decide +kernel)) (by decide)
theorem s209 : Prefix 24013850711996806103942658 240138507119939320703558986 := jump s208 (direct 24013850711996806103942656 240138507119939320703558994 1 (by decide +kernel)) (by decide)
theorem s210 : Prefix 264152357831936126807501645 2641523578319361268075016449 := restart s209 p2641523578319361268075016449
theorem s211 : Prefix 264152357831936126807501647 2641523578319361268075016445 := jump s210 (direct 264152357831936126807501645 2641523578319361268075016449 1 (by decide +kernel)) (by decide)
theorem s212 : Prefix 264152357831936126807501670 2641523578319361268075016400 := jump s211 (direct 264152357831936126807501647 2641523578319361268075016445 22 (by decide +kernel)) (by decide)
theorem s213 : Prefix 264152357831936126807501671 2641523578319361268075016397 := jump s212 (direct 264152357831936126807501670 2641523578319361268075016400 0 (by decide +kernel)) (by decide)
theorem s214 : Prefix 264152357831936126807501672 2641523578319361268075016390 := jump s213 (direct 264152357831936126807501671 2641523578319361268075016397 0 (by decide +kernel)) (by decide)
theorem s215 : Prefix 264152357831936126807501680 2641523578319361268075016370 := jump s214 (direct 264152357831936126807501672 2641523578319361268075016390 7 (by decide +kernel)) (by decide)
theorem s216 : Prefix 264152357831936126807501689 2641523578319361268075016345 := jump s215 (direct 264152357831936126807501680 2641523578319361268075016370 8 (by decide +kernel)) (by decide)
theorem s217 : Prefix 264152357831936126807501692 2641523578319361268075016340 := jump s216 (direct 264152357831936126807501689 2641523578319361268075016345 2 (by decide +kernel)) (by decide)
theorem s218 : Prefix 264152357831936126810978398 2641523578319361268066759092 := jump s217 (factored 264152357831936126807501692 2641523578319361268075016340 3476705 [4780543, 9758999, 622823046172097] ⟨p4780543, p9758999, p622823046172097, trivial⟩ (by decide +kernel)) (by decide)
theorem s219 : Prefix 264152357831936126810978400 2641523578319361268066758934 := jump s218 (direct 264152357831936126810978398 2641523578319361268066759092 1 (by decide +kernel)) (by decide)
theorem s220 : Prefix 264152357831936126810978404 2641523578319361268066758924 := jump s219 (direct 264152357831936126810978400 2641523578319361268066758934 3 (by decide +kernel)) (by decide)
theorem s221 : Prefix 264152357831936126810978412 2641523578319361268066758906 := jump s220 (direct 264152357831936126810978404 2641523578319361268066758924 7 (by decide +kernel)) (by decide)
theorem s222 : Prefix 264152357831936126810978413 2641523578319361268066758903 := jump s221 (direct 264152357831936126810978412 2641523578319361268066758906 0 (by decide +kernel)) (by decide)
theorem s223 : Prefix 264152357831936126810978415 2641523578319361268066758771 := jump s222 (direct 264152357831936126810978413 2641523578319361268066758903 1 (by decide +kernel)) (by decide)
theorem s224 : Prefix 264152357831936126810978416 2641523578319361268066758768 := jump s223 (direct 264152357831936126810978415 2641523578319361268066758771 0 (by decide +kernel)) (by decide)
theorem s225 : Prefix 264152357831936126810978518 2641523578319361268066758444 := jump s224 (direct 264152357831936126810978416 2641523578319361268066758768 101 (by decide +kernel)) (by decide)
theorem s226 : Prefix 264152357831936126813361035 2641523578319361268060303315 := jump s225 (factored 264152357831936126810978518 2641523578319361268066758444 2382516 [4072613, 7134672349548796791833] ⟨p4072613, p7134672349548796791833, trivial⟩ (by decide +kernel)) (by decide)
theorem s227 : Prefix 264152357831936126813361037 2641523578319361268060303311 := jump s226 (direct 264152357831936126813361035 2641523578319361268060303315 1 (by decide +kernel)) (by decide)
theorem s228 : Prefix 264152357831936126813361045 2641523578319361268060303287 := jump s227 (direct 264152357831936126813361037 2641523578319361268060303311 7 (by decide +kernel)) (by decide)
theorem s229 : Prefix 264152357831936126813361046 2641523578319361268060303284 := jump s228 (direct 264152357831936126813361045 2641523578319361268060303287 0 (by decide +kernel)) (by decide)
theorem s230 : Prefix 264152357831936126813362312 2641523578319361268060299906 := jump s229 (factored 264152357831936126813361046 2641523578319361268060303284 1265 [2113, 13751424212736854684683693] ⟨p2113, p13751424212736854684683693, trivial⟩ (by decide +kernel)) (by decide)
theorem s231 : Prefix 264152357831936126813362323 2641523578319361268060299873 := jump s230 (direct 264152357831936126813362312 2641523578319361268060299906 10 (by decide +kernel)) (by decide)
theorem s232 : Prefix 264152357831936126813362324 2641523578319361268060299870 := jump s231 (direct 264152357831936126813362323 2641523578319361268060299873 0 (by decide +kernel)) (by decide)
theorem s233 : Prefix 264152357831936126813362795 2641523578319361268060298901 := jump s232 (factored 264152357831936126813362324 2641523578319361268060299870 470 [499, 999749, 401560087, 145045785077] ⟨p499, p999749, p401560087, p145045785077, trivial⟩ (by decide +kernel)) (by decide)
theorem s234 : Prefix 264152357831936126813362796 2641523578319361268060298884 := jump s233 (direct 264152357831936126813362795 2641523578319361268060298901 0 (by decide +kernel)) (by decide)
theorem s235 : Prefix 264152357831936126813362798 2641523578319361268060298880 := jump s234 (direct 264152357831936126813362796 2641523578319361268060298884 1 (by decide +kernel)) (by decide)
theorem s236 : Prefix 264152357831936126813364873 2641523578319361268060292887 := jump s235 (factored 264152357831936126813362798 2641523578319361268060298880 2074 [3919, 13906439, 533158058892798029] ⟨p3919, p13906439, p533158058892798029, trivial⟩ (by decide +kernel)) (by decide)
theorem s237 : Prefix 264152357831936126813364889 2641523578319361268060292853 := jump s236 (direct 264152357831936126813364873 2641523578319361268060292887 15 (by decide +kernel)) (by decide)
theorem s238 : Prefix 264152357831936126813369154 2641523578319361268060283838 := jump s237 (factored 264152357831936126813364889 2641523578319361268060292853 4264 [4751, 4751, 170029, 7571015151138601] ⟨p4751, p4751, p170029, p7571015151138601, trivial⟩ (by decide +kernel)) (by decide)
theorem s239 : Prefix 264152357831936126813369155 2641523578319361268060283835 := jump s238 (direct 264152357831936126813369154 2641523578319361268060283838 0 (by decide +kernel)) (by decide)
theorem s240 : Prefix 264152357831936126813371522 2641523578319361268060276950 := jump s239 (factored 264152357831936126813369155 2641523578319361268060283835 2366 [4519, 6462200597, 995003023220663] ⟨p4519, p6462200597, p995003023220663, trivial⟩ (by decide +kernel)) (by decide)
theorem s241 : Prefix 264152357831936126813371542 2641523578319361268060276894 := jump s240 (direct 264152357831936126813371522 2641523578319361268060276950 19 (by decide +kernel)) (by decide)
theorem s242 : Prefix 264152357831936126813371551 2641523578319361268060276869 := jump s241 (direct 264152357831936126813371542 2641523578319361268060276894 8 (by decide +kernel)) (by decide)
theorem s243 : Prefix 264152357831936126813371552 2641523578319361268060276860 := jump s242 (direct 264152357831936126813371551 2641523578319361268060276869 0 (by decide +kernel)) (by decide)
theorem s244 : Prefix 264152357831936126813371558 2641523578319361268060276836 := jump s243 (direct 264152357831936126813371552 2641523578319361268060276860 5 (by decide +kernel)) (by decide)
theorem s245 : Prefix 264152357831936126813371570 2641523578319361268060276746 := jump s244 (direct 264152357831936126813371558 2641523578319361268060276836 11 (by decide +kernel)) (by decide)
theorem s246 : Prefix 264152357831936126814452163 2641523578319361268058058481 := jump s245 (factored 264152357831936126813371570 2641523578319361268060276746 1080592 [1137673, 25540519430023366950553] ⟨p1137673, p25540519430023366950553, trivial⟩ (by decide +kernel)) (by decide)
theorem s247 : Prefix 264152357831936126814452168 2641523578319361268058058470 := jump s246 (direct 264152357831936126814452163 2641523578319361268058058481 4 (by decide +kernel)) (by decide)
theorem s248 : Prefix 2905675936151297394872510639 29056759361512973948725106389 := restart s247 p29056759361512973948725106389
theorem s249 : Prefix 2905675936151297394872510641 29056759361512973948725106385 := jump s248 (direct 2905675936151297394872510639 29056759361512973948725106389 1 (by decide +kernel)) (by decide)
theorem s250 : Prefix 2905675936151297394872510649 29056759361512973948725106341 := jump s249 (direct 2905675936151297394872510641 29056759361512973948725106385 7 (by decide +kernel)) (by decide)
theorem s251 : Prefix 2905675936151297394910512851 29056759361512973948627386373 := jump s250 (factored 2905675936151297394872510649 29056759361512973948725106341 38002201 [59717767, 5352248904026212390627] ⟨p59717767, p5352248904026212390627, trivial⟩ (by decide +kernel)) (by decide)
theorem s252 : Prefix 2905675936151297394910512860 29056759361512973948627380796 := jump s251 (direct 2905675936151297394910512851 29056759361512973948627386373 8 (by decide +kernel)) (by decide)
theorem s253 : Prefix 2905675936151297394910512877 29056759361512973948627380713 := jump s252 (direct 2905675936151297394910512860 29056759361512973948627380796 16 (by decide +kernel)) (by decide)
theorem s254 : Prefix 2905675936151297394910512882 29056759361512973948627380702 := jump s253 (direct 2905675936151297394910512877 29056759361512973948627380713 4 (by decide +kernel)) (by decide)
theorem s255 : Prefix 2905675936151302965619851659 29056759361512959623877974117 := jump s254 (factored 2905675936151297394910512882 29056759361512973948627380702 5570709338776 [8754040067809, 36511639254655561] ⟨p8754040067809, p36511639254655561, trivial⟩ (by decide +kernel)) (by decide)
theorem s256 : Prefix 2905675936151302965619851666 29056759361512959623877974098 := jump s255 (direct 2905675936151302965619851659 29056759361512959623877974117 6 (by decide +kernel)) (by decide)
theorem s257 : Prefix 2905675936151302965619851899 29056759361512959623877973507 := jump s256 (factored 2905675936151302965619851666 29056759361512959623877974098 232 [359, 563, 1667, 109831, 8637269701612361] ⟨p359, p563, p1667, p109831, p8637269701612361, trivial⟩ (by decide +kernel)) (by decide)
theorem s258 : Prefix 2905675936151302965619851901 29056759361512959623877973503 := jump s257 (direct 2905675936151302965619851899 29056759361512959623877973507 1 (by decide +kernel)) (by decide)
theorem s259 : Prefix 2905675936151302965619851902 29056759361512959623877973496 := jump s258 (direct 2905675936151302965619851901 29056759361512959623877973503 0 (by decide +kernel)) (by decide)
theorem s260 : Prefix 2905675936151302965619851962 29056759361512959623877973156 := jump s259 (direct 2905675936151302965619851902 29056759361512959623877973496 59 (by decide +kernel)) (by decide)
theorem s261 : Prefix 2905675936151302965619851964 29056759361512959623877973152 := jump s260 (direct 2905675936151302965619851962 29056759361512959623877973156 1 (by decide +kernel)) (by decide)
theorem s262 : Prefix 2905675936151302965619852126 29056759361512959623877972728 := jump s261 (factored 2905675936151302965619851964 29056759361512959623877973152 161 [263, 874651, 8594921831, 161661790723] ⟨p263, p874651, p8594921831, p161661790723, trivial⟩ (by decide +kernel)) (by decide)
theorem s263 : Prefix 2905675936151302965619852129 29056759361512959623877972723 := jump s262 (direct 2905675936151302965619852126 29056759361512959623877972728 2 (by decide +kernel)) (by decide)
theorem s264 : Prefix 2905675936151302965619852137 29056759361512959623877972609 := jump s263 (direct 2905675936151302965619852129 29056759361512959623877972723 7 (by decide +kernel)) (by decide)
theorem s265 : Prefix 2905675936151302965619852138 29056759361512959623877972606 := jump s264 (direct 2905675936151302965619852137 29056759361512959623877972609 0 (by decide +kernel)) (by decide)
theorem s266 : Prefix 2905675936151357169088214621 29056759361512772166315102907 := jump s265 (factored 2905675936151302965619852138 29056759361512959623877972606 54203468362482 [133254094507217, 2398608119012297] ⟨p133254094507217, p2398608119012297, trivial⟩ (by decide +kernel)) (by decide)
theorem s267 : Prefix 2905675936151357169088214623 29056759361512772166315102903 := jump s266 (direct 2905675936151357169088214621 29056759361512772166315102907 1 (by decide +kernel)) (by decide)
theorem s268 : Prefix 2905675936151357169088215097 29056759361512772166315101853 := jump s267 (factored 2905675936151357169088214623 29056759361512772166315102903 473 [577, 1472711963, 376137153893689919] ⟨p577, p1472711963, p376137153893689919, trivial⟩ (by decide +kernel)) (by decide)
theorem s269 : Prefix 2905675936151357169088215109 29056759361512772166315101823 := jump s268 (direct 2905675936151357169088215097 29056759361512772166315101853 11 (by decide +kernel)) (by decide)
theorem s270 : Prefix 2905675936151357169088215114 29056759361512772166315101812 := jump s269 (direct 2905675936151357169088215109 29056759361512772166315101823 4 (by decide +kernel)) (by decide)
theorem s271 : Prefix 2905675936151357169088215148 29056759361512772166315101720 := jump s270 (direct 2905675936151357169088215114 29056759361512772166315101812 33 (by decide +kernel)) (by decide)
theorem s272 : Prefix 2905675936151357169088215151 29056759361512772166315101715 := jump s271 (direct 2905675936151357169088215148 29056759361512772166315101720 2 (by decide +kernel)) (by decide)
theorem s273 : Prefix 2905675936151357169088215160 29056759361512772166315101646 := jump s272 (direct 2905675936151357169088215151 29056759361512772166315101715 8 (by decide +kernel)) (by decide)
theorem s274 : Prefix 2905675936151357169088215163 29056759361512772166315101637 := jump s273 (direct 2905675936151357169088215160 29056759361512772166315101646 2 (by decide +kernel)) (by decide)
theorem s275 : Prefix 31962435297664129335403316801 319624352976641293354033168009 := restart s274 p319624352976641293354033168009
theorem s276 : Prefix 31962435297664129335403316803 319624352976641293354033168005 := jump s275 (direct 31962435297664129335403316801 319624352976641293354033168009 1 (by decide +kernel)) (by decide)
theorem s277 : Prefix 31962435297664129335403316975 319624352976641293354033167451 := jump s276 (factored 31962435297664129335403316803 319624352976641293354033168005 171 [383, 29129, 124919, 218901409, 11524740137] ⟨p383, p29129, p124919, p218901409, p11524740137, trivial⟩ (by decide +kernel)) (by decide)
theorem s278 : Prefix 31962435297664129335403316977 319624352976641293354033167447 := jump s277 (direct 31962435297664129335403316975 319624352976641293354033167451 1 (by decide +kernel)) (by decide)
theorem s279 : Prefix 31962435297664129335403316979 319624352976641293354033167435 := jump s278 (direct 31962435297664129335403316977 319624352976641293354033167447 1 (by decide +kernel)) (by decide)
theorem s280 : Prefix 31962435297664129335403316980 319624352976641293354033167432 := jump s279 (direct 31962435297664129335403316979 319624352976641293354033167435 0 (by decide +kernel)) (by decide)
theorem s281 : Prefix 31962435297664129335404301777 319624352976641293354028570925 := jump s280 (factored 31962435297664129335403316980 319624352976641293354033167432 984796 [3611711, 973463237435956040473439] ⟨p3611711, p973463237435956040473439, trivial⟩ (by decide +kernel)) (by decide)
theorem s282 : Prefix 31962435297664129335404301778 319624352976641293354028570922 := jump s281 (direct 31962435297664129335404301777 319624352976641293354028570925 0 (by decide +kernel)) (by decide)
theorem s283 : Prefix 31962435297664129335404301784 319624352976641293354028570910 := jump s282 (direct 31962435297664129335404301778 319624352976641293354028570922 5 (by decide +kernel)) (by decide)
theorem s284 : Prefix 31962435297664129335406147195 319624352976641293353991979051 := jump s283 (factored 31962435297664129335404301784 319624352976641293354028570910 1845410 [34746449, 101186394118807773044501] ⟨p34746449, p101186394118807773044501, trivial⟩ (by decide +kernel)) (by decide)
theorem s285 : Prefix 31962435297664129335406147198 319624352976641293353991979046 := jump s284 (direct 31962435297664129335406147195 319624352976641293353991979051 2 (by decide +kernel)) (by decide)
theorem s286 : Prefix 31962435297664129335406147199 319624352976641293353991979033 := jump s285 (direct 31962435297664129335406147198 319624352976641293353991979046 0 (by decide +kernel)) (by decide)
theorem s287 : Prefix 31962435297664129335406147204 319624352976641293353991978998 := jump s286 (direct 31962435297664129335406147199 319624352976641293353991979033 4 (by decide +kernel)) (by decide)
theorem s288 : Prefix 31962435297664129335406195770 319624352976641293353991789816 := jump s287 (factored 31962435297664129335406147204 319624352976641293353991978998 48565 [140617, 77077489, 324389778286244533] ⟨p140617, p77077489, p324389778286244533, trivial⟩ (by decide +kernel)) (by decide)
theorem s289 : Prefix 31962435297664129335406582674 319624352976641293353990024694 := jump s288 (factored 31962435297664129335406195770 319624352976641293353991789816 386903 [1378219, 24871824017, 102566769776903] ⟨p1378219, p24871824017, p102566769776903, trivial⟩ (by decide +kernel)) (by decide)
theorem s290 : Prefix 31962435297664179171918018051 319624352976641182606178412519 := jump s289 (factored 31962435297664129335406582674 319624352976641293353990024694 49836511435376 [60911300176799, 57721110410351111] ⟨p60911300176799, p57721110410351111, trivial⟩ (by decide +kernel)) (by decide)
theorem s291 : Prefix 31962435297664179171918018052 319624352976641182606178412516 := jump s290 (direct 31962435297664179171918018051 319624352976641182606178412519 0 (by decide +kernel)) (by decide)
theorem s292 : Prefix 31962435297664179171918018058 319624352976641182606178412482 := jump s291 (direct 31962435297664179171918018052 319624352976641182606178412516 5 (by decide +kernel)) (by decide)
theorem s293 : Prefix 31962435297664179171918018061 319624352976641182606178412471 := jump s292 (direct 31962435297664179171918018058 319624352976641182606178412482 2 (by decide +kernel)) (by decide)
theorem s294 : Prefix 31962435297664179171918018072 319624352976641182606178412448 := jump s293 (direct 31962435297664179171918018061 319624352976641182606178412471 10 (by decide +kernel)) (by decide)
theorem s295 : Prefix 31962435297664179171918018074 319624352976641182606178412440 := jump s294 (direct 31962435297664179171918018072 319624352976641182606178412448 1 (by decide +kernel)) (by decide)
theorem s296 : Prefix 31962435297664476831146581480 319624352976639914105820857594 := jump s295 (factored 31962435297664179171918018074 319624352976641182606178412440 297659228563405 [970841128991441, 3621465734970989] ⟨p970841128991441, p3621465734970989, trivial⟩ (by decide +kernel)) (by decide)
theorem s297 : Prefix 31962435297664476831146581483 319624352976639914105820857589 := jump s296 (direct 31962435297664476831146581480 319624352976639914105820857594 2 (by decide +kernel)) (by decide)
theorem s298 : Prefix 31962435297664476831146587069 319624352976639914105820689861 := jump s297 (factored 31962435297664476831146581483 319624352976639914105820857589 5585 [162143, 29353347173, 738714649654411] ⟨p162143, p29353347173, p738714649654411, trivial⟩ (by decide +kernel)) (by decide)
theorem s299 : Prefix 31962435297664476831146587072 319624352976639914105820689856 := jump s298 (direct 31962435297664476831146587069 319624352976639914105820689861 2 (by decide +kernel)) (by decide)
theorem s300 : Prefix 31962435297664476831146589437 319624352976639914105820684631 := jump s299 (factored 31962435297664476831146587072 319624352976639914105820689856 2364 [2861, 23677, 10617423493, 4888424081309] ⟨p2861, p23677, p10617423493, p4888424081309, trivial⟩ (by decide +kernel)) (by decide)
theorem s301 : Prefix 31962435297664476831146589439 319624352976639914105820684627 := jump s300 (direct 31962435297664476831146589437 319624352976639914105820684631 1 (by decide +kernel)) (by decide)
theorem s302 : Prefix 31962435297664476831146770602 319624352976639914105820016938 := jump s301 (factored 31962435297664476831146589439 319624352976639914105820684627 181162 [486527, 8066339, 895878533675007073] ⟨p486527, p8066339, p895878533675007073, trivial⟩ (by decide +kernel)) (by decide)
theorem s303 : Prefix 31962435297664476831146770603 319624352976639914105820016935 := jump s302 (direct 31962435297664476831146770602 319624352976639914105820016938 0 (by decide +kernel)) (by decide)
theorem s304 : Prefix 31962435297664476831146770647 319624352976639914105820016825 := jump s303 (direct 31962435297664476831146770603 319624352976639914105820016935 43 (by decide +kernel)) (by decide)
theorem s305 : Prefix 31962435297664476831146770659 319624352976639914105820016801 := jump s304 (direct 31962435297664476831146770647 319624352976639914105820016825 11 (by decide +kernel)) (by decide)
theorem s306 : Prefix 31962435297664476831146770675 319624352976639914105820016673 := jump s305 (direct 31962435297664476831146770659 319624352976639914105820016801 15 (by decide +kernel)) (by decide)
theorem s307 : Prefix 31962435297664476831146770678 319624352976639914105820016668 := jump s306 (direct 31962435297664476831146770675 319624352976639914105820016673 2 (by decide +kernel)) (by decide)
theorem s308 : Prefix 31962435297664476831146771192 319624352976639914105820012836 := jump s307 (factored 31962435297664476831146770678 319624352976639914105820016668 513 [2141, 3319, 8039, 234653, 7360807, 35633219] ⟨p2141, p3319, p8039, p234653, p7360807, p35633219, trivial⟩ (by decide +kernel)) (by decide)
theorem s309 : Prefix 351586788274304390936966784029 3515867882743043909369667840289 := restart s308 p3515867882743043909369667840289
theorem s310 : Prefix 351586788274304390936966784031 3515867882743043909369667840285 := jump s309 (direct 351586788274304390936966784029 3515867882743043909369667840289 1 (by decide +kernel)) (by decide)
theorem s311 : Prefix 3867454671017348300306634624317 38674546710173483003066346243169 := restart s310 p38674546710173483003066346243169
theorem s312 : Prefix 3867454671017348300306634624319 38674546710173483003066346243165 := jump s311 (direct 3867454671017348300306634624317 38674546710173483003066346243169 1 (by decide +kernel)) (by decide)
theorem s313 : Prefix 3867454671017350890652169928178 38674546710173476850995699896498 := jump s312 (factored 3867454671017348300306634624319 38674546710173483003066346243165 2590345535303858 [3561725111042809, 119442124405651561] ⟨p3561725111042809, p119442124405651561, trivial⟩ (by decide +kernel)) (by decide)
theorem s314 : Prefix 3867454671017350890652169928699 38674546710173476850995699888869 := jump s313 (factored 3867454671017350890652169928178 38674546710173476850995699896498 520 [7109, 1838989, 32540953301612214723569] ⟨p7109, p1838989, p32540953301612214723569, trivial⟩ (by decide +kernel)) (by decide)
theorem s315 : Prefix 3867454671017350890652169928700 38674546710173476850995699888866 := jump s314 (direct 3867454671017350890652169928699 38674546710173476850995699888869 0 (by decide +kernel)) (by decide)
theorem s316 : Prefix 3867454671017350890652169928702 38674546710173476850995699888854 := jump s315 (direct 3867454671017350890652169928700 38674546710173476850995699888866 1 (by decide +kernel)) (by decide)
theorem s317 : Prefix 3867454671017350890652169928703 38674546710173476850995699888851 := jump s316 (direct 3867454671017350890652169928702 38674546710173476850995699888854 0 (by decide +kernel)) (by decide)
theorem s318 : Prefix 42542001381190827741647869817555 425420013811908277416478698175549 := restart s317 p425420013811908277416478698175549
theorem s319 : Prefix 42542001381190827741647869817557 425420013811908277416478698175527 := jump s318 (direct 42542001381190827741647869817555 425420013811908277416478698175549 1 (by decide +kernel)) (by decide)
theorem s320 : Prefix 42542001381190827741647869817577 425420013811908277416478698175479 := jump s319 (direct 42542001381190827741647869817557 425420013811908277416478698175527 19 (by decide +kernel)) (by decide)
theorem s321 : Prefix 42542001381190827741647869817578 425420013811908277416478698175476 := jump s320 (direct 42542001381190827741647869817577 425420013811908277416478698175479 0 (by decide +kernel)) (by decide)
theorem s322 : Prefix 42542001381190827741647869817666 425420013811908277416478698175262 := jump s321 (direct 42542001381190827741647869817578 425420013811908277416478698175476 87 (by decide +kernel)) (by decide)
theorem s323 : Prefix 42542001381190827741647869817672 425420013811908277416478698175240 := jump s322 (direct 42542001381190827741647869817666 425420013811908277416478698175262 5 (by decide +kernel)) (by decide)
theorem s324 : Prefix 42542001381190827741647869817674 425420013811908277416478698175236 := jump s323 (direct 42542001381190827741647869817672 425420013811908277416478698175240 1 (by decide +kernel)) (by decide)
theorem s325 : Prefix 42542001381190827741647869817693 425420013811908277416478698175189 := jump s324 (direct 42542001381190827741647869817674 425420013811908277416478698175236 18 (by decide +kernel)) (by decide)
theorem s326 : Prefix 42542001381190827741647869817695 425420013811908277416478698175185 := jump s325 (direct 42542001381190827741647869817693 425420013811908277416478698175189 1 (by decide +kernel)) (by decide)
theorem s327 : Prefix 42542001381190827741647869817697 425420013811908277416478698175177 := jump s326 (direct 42542001381190827741647869817695 425420013811908277416478698175185 1 (by decide +kernel)) (by decide)
theorem s328 : Prefix 42542001381190827741647877097970 425420013811908277416478650852508 := jump s327 (factored 42542001381190827741647869817697 425420013811908277416478698175177 7280272 [40042397, 116866633931305137691464017] ⟨p40042397, p116866633931305137691464017, trivial⟩ (by decide +kernel)) (by decide)
theorem s329 : Prefix 42542001381190827741647877097972 425420013811908277416478650852504 := jump s328 (direct 42542001381190827741647877097970 425420013811908277416478650852508 1 (by decide +kernel)) (by decide)
theorem s330 : Prefix 42542001381190827741647877097976 425420013811908277416478650852322 := jump s329 (direct 42542001381190827741647877097972 425420013811908277416478650852504 3 (by decide +kernel)) (by decide)
theorem s331 : Prefix 42542001381190827741647877097978 425420013811908277416478650852318 := jump s330 (direct 42542001381190827741647877097976 425420013811908277416478650852322 1 (by decide +kernel)) (by decide)
theorem s332 : Prefix 42542001381190827741647877098359 425420013811908277416478650840419 := jump s331 (factored 42542001381190827741647877097978 425420013811908277416478650852318 380 [11519, 2815649, 36246667, 3980606352909397] ⟨p11519, p2815649, p36246667, p3980606352909397, trivial⟩ (by decide +kernel)) (by decide)
theorem s333 : Prefix 42542001381190827741647877098362 425420013811908277416478650840414 := jump s332 (direct 42542001381190827741647877098359 425420013811908277416478650840419 2 (by decide +kernel)) (by decide)
theorem s334 : Prefix 42542001381190827741647877098456 425420013811908277416478650838940 := jump s333 (direct 42542001381190827741647877098362 425420013811908277416478650840414 93 (by decide +kernel)) (by decide)
theorem s335 : Prefix 42542001381190827741647877098460 425420013811908277416478650838930 := jump s334 (direct 42542001381190827741647877098456 425420013811908277416478650838940 3 (by decide +kernel)) (by decide)
theorem s336 : Prefix 42542001381190827741647877098469 425420013811908277416478650838899 := jump s335 (direct 42542001381190827741647877098460 425420013811908277416478650838930 8 (by decide +kernel)) (by decide)
theorem s337 : Prefix 42542001381190827741647877098470 425420013811908277416478650838896 := jump s336 (direct 42542001381190827741647877098469 425420013811908277416478650838899 0 (by decide +kernel)) (by decide)
theorem s338 : Prefix 42542001381190827741647877098883 425420013811908277416478650838065 := jump s337 (factored 42542001381190827741647877098470 425420013811908277416478650838896 412 [419, 136753215569, 81669337491470122279] ⟨p419, p136753215569, p81669337491470122279, trivial⟩ (by decide +kernel)) (by decide)
theorem s339 : Prefix 42542001381190827741647877098884 425420013811908277416478650838056 := jump s338 (direct 42542001381190827741647877098883 425420013811908277416478650838065 0 (by decide +kernel)) (by decide)
theorem s340 : Prefix 42542001381190827741647877099127 425420013811908277416478650836817 := jump s339 (factored 42542001381190827741647877098884 425420013811908277416478650838056 242 [457, 997, 4651813, 2207887781533463114017] ⟨p457, p997, p4651813, p2207887781533463114017, trivial⟩ (by decide +kernel)) (by decide)
theorem s341 : Prefix 42542001381190827741647877099266 425420013811908277416478650836408 := jump s340 (factored 42542001381190827741647877099127 425420013811908277416478650836817 138 [271, 330413, 531877, 87278869, 1125806793851] ⟨p271, p330413, p531877, p87278869, p1125806793851, trivial⟩ (by decide +kernel)) (by decide)
theorem s342 : Prefix 42542001381190827741647877099272 425420013811908277416478650836396 := jump s341 (direct 42542001381190827741647877099266 425420013811908277416478650836408 5 (by decide +kernel)) (by decide)
theorem s343 : Prefix 42542001381190827741647877099281 425420013811908277416478650836377 := jump s342 (direct 42542001381190827741647877099272 425420013811908277416478650836396 8 (by decide +kernel)) (by decide)
theorem s344 : Prefix 42542001381190827741647877099282 425420013811908277416478650836360 := jump s343 (direct 42542001381190827741647877099281 425420013811908277416478650836377 0 (by decide +kernel)) (by decide)
theorem s345 : Prefix 42542001381190827741647877099285 425420013811908277416478650835799 := jump s344 (direct 42542001381190827741647877099282 425420013811908277416478650836360 2 (by decide +kernel)) (by decide)
theorem s346 : Prefix 42542001381190827741647877099295 425420013811908277416478650835771 := jump s345 (direct 42542001381190827741647877099285 425420013811908277416478650835799 9 (by decide +kernel)) (by decide)
theorem s347 : Prefix 42542001381190827741647877099505 425420013811908277416478650834975 := jump s346 (factored 42542001381190827741647877099295 425420013811908277416478650835771 209 [587, 2557, 33083, 94240349551927332719177] ⟨p587, p2557, p33083, p94240349551927332719177, trivial⟩ (by decide +kernel)) (by decide)
theorem s348 : Prefix 42542001381190827741647877099512 425420013811908277416478650834958 := jump s347 (direct 42542001381190827741647877099505 425420013811908277416478650834975 6 (by decide +kernel)) (by decide)
theorem s349 : Prefix 42542001381190827741647877099514 425420013811908277416478650834954 := jump s348 (direct 42542001381190827741647877099512 425420013811908277416478650834958 1 (by decide +kernel)) (by decide)
theorem s350 : Prefix 42542001381190827741647877099520 425420013811908277416478650834932 := jump s349 (direct 42542001381190827741647877099514 425420013811908277416478650834954 5 (by decide +kernel)) (by decide)
theorem s351 : Prefix 42542001381190827741647877099523 425420013811908277416478650834927 := jump s350 (direct 42542001381190827741647877099520 425420013811908277416478650834932 2 (by decide +kernel)) (by decide)
theorem s352 : Prefix 42542001381190827741647877100891 425420013811908277416478650825023 := jump s351 (factored 42542001381190827741647877099523 425420013811908277416478650834927 1367 [8537, 19674511, 26723946869, 1042559318623] ⟨p8537, p19674511, p26723946869, p1042559318623, trivial⟩ (by decide +kernel)) (by decide)
theorem s353 : Prefix 42542001381190827741647877100894 425420013811908277416478650825018 := jump s352 (direct 42542001381190827741647877100891 425420013811908277416478650825023 2 (by decide +kernel)) (by decide)
theorem s354 : Prefix 42542001381190827741647877100895 425420013811908277416478650824987 := jump s353 (direct 42542001381190827741647877100894 425420013811908277416478650825018 0 (by decide +kernel)) (by decide)
theorem s355 : Prefix 42542001381190827741647877337118 425420013811908277416478650140654 := jump s354 (factored 42542001381190827741647877100895 425420013811908277416478650824987 236222 [448111, 1591732403, 6560771922799632113] ⟨p448111, p1591732403, p6560771922799632113, trivial⟩ (by decide +kernel)) (by decide)
theorem s356 : Prefix 42542001381190827741647877337129 425420013811908277416478650140585 := jump s355 (direct 42542001381190827741647877337118 425420013811908277416478650140654 10 (by decide +kernel)) (by decide)
theorem s357 : Prefix 42542001381190827741647877337132 425420013811908277416478650140574 := jump s356 (direct 42542001381190827741647877337129 425420013811908277416478650140585 2 (by decide +kernel)) (by decide)
theorem s358 : Prefix 42542001381190827741647877337139 425420013811908277416478650140561 := jump s357 (direct 42542001381190827741647877337132 425420013811908277416478650140574 6 (by decide +kernel)) (by decide)
theorem s359 : Prefix 42542001381190827741647877337782 425420013811908277416478650139000 := jump s358 (factored 42542001381190827741647877337139 425420013811908277416478650140561 642 [919, 2657, 1916476669683993643817352023] ⟨p919, p2657, p1916476669683993643817352023, trivial⟩ (by decide +kernel)) (by decide)
theorem s360 : Prefix 42542001381190827741647877337783 425420013811908277416478650138993 := jump s359 (direct 42542001381190827741647877337782 425420013811908277416478650139000 0 (by decide +kernel)) (by decide)
theorem s361 : Prefix 42542001381190827741647877337812 425420013811908277416478650138904 := jump s360 (direct 42542001381190827741647877337783 425420013811908277416478650138993 28 (by decide +kernel)) (by decide)
theorem s362 : Prefix 42542001381190827741647877337822 425420013811908277416478650138882 := jump s361 (direct 42542001381190827741647877337812 425420013811908277416478650138904 9 (by decide +kernel)) (by decide)
theorem s363 : Prefix 42542001381190827741647877337827 425420013811908277416478650138867 := jump s362 (direct 42542001381190827741647877337822 425420013811908277416478650138882 4 (by decide +kernel)) (by decide)
theorem s364 : Prefix 42542001381190827741647877337828 425420013811908277416478650138864 := jump s363 (direct 42542001381190827741647877337827 425420013811908277416478650138867 0 (by decide +kernel)) (by decide)
theorem s365 : Prefix 42542001381190827741647877337843 425420013811908277416478650138833 := jump s364 (direct 42542001381190827741647877337828 425420013811908277416478650138864 14 (by decide +kernel)) (by decide)
theorem s366 : Prefix 42542001381190827741647877337846 425420013811908277416478650138828 := jump s365 (direct 42542001381190827741647877337843 425420013811908277416478650138833 2 (by decide +kernel)) (by decide)
theorem s367 : Prefix 467962015193099105158126527476675 4679620151930991051581265274766749 := restart s366 p4679620151930991051581265274766749
theorem s368 : Prefix 467962015193099105158126527476677 4679620151930991051581265274766745 := jump s367 (direct 467962015193099105158126527476675 4679620151930991051581265274766749 1 (by decide +kernel)) (by decide)
theorem s369 : Prefix 467962015193099105158127534847961 4679620151930991051581262684383441 := jump s368 (factored 467962015193099105158126527476677 4679620151930991051581265274766745 1007371283 [1583012021, 374438902249, 86843658631001] ⟨p1583012021, p374438902249, p86843658631001, trivial⟩ (by decide +kernel)) (by decide)
theorem s370 : Prefix 467962015193099105158127534847964 4679620151930991051581262684383436 := jump s369 (direct 467962015193099105158127534847961 4679620151930991051581262684383441 2 (by decide +kernel)) (by decide)
theorem s371 : Prefix 467962015193099105158127534847966 4679620151930991051581262684382426 := jump s370 (direct 467962015193099105158127534847964 4679620151930991051581262684383436 1 (by decide +kernel)) (by decide)
theorem s372 : Prefix 467962015193099105158127535818542 4679620151930991051581262678806192 := jump s371 (factored 467962015193099105158127534847966 4679620151930991051581262684382426 970575 [4605659, 366812239, 30469665737677649429] ⟨p4605659, p366812239, p30469665737677649429, trivial⟩ (by decide +kernel)) (by decide)
theorem s373 : Prefix 467962015193099105158127535818545 4679620151930991051581262678806187 := jump s372 (direct 467962015193099105158127535818542 4679620151930991051581262678806192 2 (by decide +kernel)) (by decide)
theorem s374 : Prefix 467962015193099105158127535818561 4679620151930991051581262678806131 := jump s373 (direct 467962015193099105158127535818545 4679620151930991051581262678806187 15 (by decide +kernel)) (by decide)
theorem s375 : Prefix 467962015193099105158127535818563 4679620151930991051581262678806127 := jump s374 (direct 467962015193099105158127535818561 4679620151930991051581262678806131 1 (by decide +kernel)) (by decide)
theorem s376 : Prefix 467962015193099105158127535818582 4679620151930991051581262678806080 := jump s375 (direct 467962015193099105158127535818563 4679620151930991051581262678806127 18 (by decide +kernel)) (by decide)
theorem s377 : Prefix 467962015193099105158127535818584 4679620151930991051581262678806076 := jump s376 (direct 467962015193099105158127535818582 4679620151930991051581262678806080 1 (by decide +kernel)) (by decide)
theorem s378 : Prefix 467962015193099105158127535818620 4679620151930991051581262678805998 := jump s377 (direct 467962015193099105158127535818584 4679620151930991051581262678806076 35 (by decide +kernel)) (by decide)
theorem s379 : Prefix 467962015193099105158127535818623 4679620151930991051581262678805983 := jump s378 (direct 467962015193099105158127535818620 4679620151930991051581262678805998 2 (by decide +kernel)) (by decide)
theorem s380 : Prefix 467962015193099105158127535818653 4679620151930991051581262678805883 := jump s379 (direct 467962015193099105158127535818623 4679620151930991051581262678805983 29 (by decide +kernel)) (by decide)
theorem s381 : Prefix 467962015193099105158127535818656 4679620151930991051581262678805878 := jump s380 (direct 467962015193099105158127535818653 4679620151930991051581262678805883 2 (by decide +kernel)) (by decide)
theorem s382 : Prefix 467962015193099105158127535895197 4679620151930991051581262678505831 := jump s381 (factored 467962015193099105158127535818656 4679620151930991051581262678805878 76540 [223507, 634043363, 1401153619, 259243242431] ⟨p223507, p634043363, p1401153619, p259243242431, trivial⟩ (by decide +kernel)) (by decide)
theorem s383 : Prefix 467962015193099105158127535895217 4679620151930991051581262678505765 := jump s382 (direct 467962015193099105158127535895197 4679620151930991051581262678505831 19 (by decide +kernel)) (by decide)
theorem s384 : Prefix 467962015193099105158127535895219 4679620151930991051581262678505761 := jump s383 (direct 467962015193099105158127535895217 4679620151930991051581262678505765 1 (by decide +kernel)) (by decide)
theorem s385 : Prefix 467962015193099105158127535895222 4679620151930991051581262678505728 := jump s384 (direct 467962015193099105158127535895219 4679620151930991051581262678505761 2 (by decide +kernel)) (by decide)
theorem s386 : Prefix 467962015193099105158127535895271 4679620151930991051581262678505621 := jump s385 (direct 467962015193099105158127535895222 4679620151930991051581262678505728 48 (by decide +kernel)) (by decide)
theorem s387 : Prefix 467962015193099105158127535895273 4679620151930991051581262678505617 := jump s386 (direct 467962015193099105158127535895271 4679620151930991051581262678505621 1 (by decide +kernel)) (by decide)
theorem s388 : Prefix 467962015193099105158127535895316 4679620151930991051581262678505522 := jump s387 (direct 467962015193099105158127535895273 4679620151930991051581262678505617 42 (by decide +kernel)) (by decide)
theorem s389 : Prefix 467962015193099105158127535895318 4679620151930991051581262678505518 := jump s388 (direct 467962015193099105158127535895316 4679620151930991051581262678505522 1 (by decide +kernel)) (by decide)
theorem s390 : Prefix 467962015193099105158127535895320 4679620151930991051581262678505510 := jump s389 (direct 467962015193099105158127535895318 4679620151930991051581262678505518 1 (by decide +kernel)) (by decide)
theorem s391 : Prefix 467962015193099105158127535895419 4679620151930991051581262678505245 := jump s390 (direct 467962015193099105158127535895320 4679620151930991051581262678505510 98 (by decide +kernel)) (by decide)
theorem s392 : Prefix 467962015193099105158127535895420 4679620151930991051581262678505242 := jump s391 (direct 467962015193099105158127535895419 4679620151930991051581262678505245 0 (by decide +kernel)) (by decide)
theorem s393 : Prefix 467962015193099105158127535895426 4679620151930991051581262678505220 := jump s392 (direct 467962015193099105158127535895420 4679620151930991051581262678505242 5 (by decide +kernel)) (by decide)
theorem s394 : Prefix 467962015193099105158127535895429 4679620151930991051581262678505215 := jump s393 (direct 467962015193099105158127535895426 4679620151930991051581262678505220 2 (by decide +kernel)) (by decide)
theorem s395 : Prefix 467962015193099105158127535895440 4679620151930991051581262678505182 := jump s394 (direct 467962015193099105158127535895429 4679620151930991051581262678505215 10 (by decide +kernel)) (by decide)
theorem s396 : Prefix 467962015193099105158127535895441 4679620151930991051581262678505173 := jump s395 (direct 467962015193099105158127535895440 4679620151930991051581262678505182 0 (by decide +kernel)) (by decide)
theorem s397 : Prefix 467962015193099105158127535895631 4679620151930991051581262678504173 := jump s396 (factored 467962015193099105158127535895441 4679620151930991051581262678505173 189 [811, 63472036585993713399992481065359] ⟨p811, p63472036585993713399992481065359, trivial⟩ (by decide +kernel)) (by decide)
theorem s398 : Prefix 467962015193099105158151538936333 4679620151930991051581207929474599 := jump s397 (factored 467962015193099105158127535895631 4679620151930991051581262678504173 24003040701 [30745988873, 1674228852546196053109913] ⟨p30745988873, p1674228852546196053109913, trivial⟩ (by decide +kernel)) (by decide)
theorem s399 : Prefix 467962015193099105158151538936334 4679620151930991051581207929474596 := jump s398 (direct 467962015193099105158151538936333 4679620151930991051581207929474599 0 (by decide +kernel)) (by decide)
theorem s400 : Prefix 467962015193099105158151538936382 4679620151930991051581207929474422 := jump s399 (direct 467962015193099105158151538936334 4679620151930991051581207929474596 47 (by decide +kernel)) (by decide)
theorem s401 : Prefix 467962015193099105158151538936387 4679620151930991051581207929474407 := jump s400 (direct 467962015193099105158151538936382 4679620151930991051581207929474422 4 (by decide +kernel)) (by decide)
theorem s402 : Prefix 467962015193099105158151538936388 4679620151930991051581207929474404 := jump s401 (direct 467962015193099105158151538936387 4679620151930991051581207929474407 0 (by decide +kernel)) (by decide)
theorem s403 : Prefix 467962015193099105158151538936389 4679620151930991051581207929474397 := jump s402 (direct 467962015193099105158151538936388 4679620151930991051581207929474404 0 (by decide +kernel)) (by decide)
theorem s404 : Prefix 467962015193099105158151538936533 4679620151930991051581207929473845 := jump s403 (factored 467962015193099105158151538936389 4679620151930991051581207929474397 143 [409, 20274521, 24797687, 250333057186145083] ⟨p409, p20274521, p24797687, p250333057186145083, trivial⟩ (by decide +kernel)) (by decide)
theorem s405 : Prefix 5147582167124090156739359468410379 51475821671240901567393594684103789 := restart s404 p51475821671240901567393594684103789
theorem s406 : Prefix 5147582167124090156739359468410381 51475821671240901567393594684103785 := jump s405 (direct 5147582167124090156739359468410379 51475821671240901567393594684103789 1 (by decide +kernel)) (by decide)
theorem s407 : Prefix 5147582167124090156739359468410393 51475821671240901567393594684103743 := jump s406 (direct 5147582167124090156739359468410381 51475821671240901567393594684103785 11 (by decide +kernel)) (by decide)
theorem s408 : Prefix 5147582167124090156739359468410394 51475821671240901567393594684103736 := jump s407 (direct 5147582167124090156739359468410393 51475821671240901567393594684103743 0 (by decide +kernel)) (by decide)
theorem s409 : Prefix 5147582167124090156739359468491657 51475821671240901567393594683843655 := jump s408 (factored 5147582167124090156739359468410394 51475821671240901567393594684103736 81262 [178819, 3166520550856731763634342779711] ⟨p178819, p3166520550856731763634342779711, trivial⟩ (by decide +kernel)) (by decide)
theorem s410 : Prefix 5147582167124090158320518223703358 51475821671240901563638342640081752 := jump s409 (factored 5147582167124090156739359468491657 51475821671240901567393594683843655 1581158755211700 [2174093288550203, 260446063361542244843] ⟨p2174093288550203, p260446063361542244843, trivial⟩ (by decide +kernel)) (by decide)
theorem s411 : Prefix 5147582167124090158320518223703360 51475821671240901563638342640081748 := jump s410 (direct 5147582167124090158320518223703358 51475821671240901563638342640081752 1 (by decide +kernel)) (by decide)
theorem s412 : Prefix 5147582167124090170039750497193126 51475821671240901514799511715257164 := jump s411 (factored 5147582167124090158320518223703360 51475821671240901563638342640081748 11719232273489765 [37119598651334819, 15254314673558254331] ⟨p37119598651334819, p15254314673558254331, trivial⟩ (by decide +kernel)) (by decide)
theorem s413 : Prefix 5147582167124090170039750497193129 51475821671240901514799511715257159 := jump s412 (direct 5147582167124090170039750497193126 51475821671240901514799511715257164 2 (by decide +kernel)) (by decide)
theorem s414 : Prefix 5147582167124090170039750497193133 51475821671240901514799511715257149 := jump s413 (direct 5147582167124090170039750497193129 51475821671240901514799511715257159 3 (by decide +kernel)) (by decide)
theorem s415 : Prefix 5147582167124090170039750497285165 51475821671240901514799511714679957 := jump s414 (factored 5147582167124090170039750497193133 51475821671240901514799511715257149 92031 [485161, 818372207, 1426130337502299602027] ⟨p485161, p818372207, p1426130337502299602027, trivial⟩ (by decide +kernel)) (by decide)
theorem s416 : Prefix 5147582167124090170039750497285189 51475821671240901514799511714679825 := jump s415 (direct 5147582167124090170039750497285165 51475821671240901514799511714679957 23 (by decide +kernel)) (by decide)
theorem s417 : Prefix 5147582167124090170039750497402886 51475821671240901514799511714385530 := jump s416 (factored 5147582167124090170039750497285189 51475821671240901514799511714679825 117696 [176599, 2728819, 5787107, 203035271352285947] ⟨p176599, p2728819, p5787107, p203035271352285947, trivial⟩ (by decide +kernel)) (by decide)
theorem s418 : Prefix 5147582167124090170039750497403143 51475821671240901514799511714385005 := jump s417 (factored 5147582167124090170039750497402886 51475821671240901514799511714385530 256 [269, 2104959250496839839585102684453101] ⟨p269, p2104959250496839839585102684453101, trivial⟩ (by decide +kernel)) (by decide)
theorem s419 : Prefix 5147582167124090170039750497403144 51475821671240901514799511714385002 := jump s418 (direct 5147582167124090170039750497403143 51475821671240901514799511714385005 0 (by decide +kernel)) (by decide)
theorem s420 : Prefix 5147582167124090170039750497404640 51475821671240901514799511714381468 := jump s419 (factored 5147582167124090170039750497403144 51475821671240901514799511714385002 1495 [2039, 12107, 22937295237445266094845589153] ⟨p2039, p12107, p22937295237445266094845589153, trivial⟩ (by decide +kernel)) (by decide)
theorem s421 : Prefix 5147582167124090170039750497404641 51475821671240901514799511714381465 := jump s420 (direct 5147582167124090170039750497404640 51475821671240901514799511714381468 0 (by decide +kernel)) (by decide)
theorem s422 : Prefix 5147582167124090170039750497404652 51475821671240901514799511714381426 := jump s421 (direct 5147582167124090170039750497404641 51475821671240901514799511714381465 10 (by decide +kernel)) (by decide)
theorem s423 : Prefix 5147582167124090170039750497404653 51475821671240901514799511714381423 := jump s422 (direct 5147582167124090170039750497404652 51475821671240901514799511714381426 0 (by decide +kernel)) (by decide)
theorem s424 : Prefix 5147582167124090170039750497405764 51475821671240901514799511714378512 := jump s423 (factored 5147582167124090170039750497404653 51475821671240901514799511714381423 1110 [1801, 37691, 32728116521, 254872857004571779] ⟨p1801, p37691, p32728116521, p254872857004571779, trivial⟩ (by decide +kernel)) (by decide)
theorem s425 : Prefix 5147582167124090170039750497405775 51475821671240901514799511714378489 := jump s424 (direct 5147582167124090170039750497405764 51475821671240901514799511714378512 10 (by decide +kernel)) (by decide)
theorem s426 : Prefix 5147582167124090170039750497405902 51475821671240901514799511714378226 := jump s425 (direct 5147582167124090170039750497405775 51475821671240901514799511714378489 126 (by decide +kernel)) (by decide)
theorem s427 : Prefix 5147582167124090170039750497405904 51475821671240901514799511714378216 := jump s426 (direct 5147582167124090170039750497405902 51475821671240901514799511714378226 1 (by decide +kernel)) (by decide)
theorem s428 : Prefix 5147582167124090170039750497405905 51475821671240901514799511714378203 := jump s427 (direct 5147582167124090170039750497405904 51475821671240901514799511714378216 0 (by decide +kernel)) (by decide)
theorem s429 : Prefix 5147582167124090170039750497405979 51475821671240901514799511714377951 := jump s428 (direct 5147582167124090170039750497405905 51475821671240901514799511714378203 73 (by decide +kernel)) (by decide)
theorem s430 : Prefix 5147582167124090170039750497405982 51475821671240901514799511714377928 := jump s429 (direct 5147582167124090170039750497405979 51475821671240901514799511714377951 2 (by decide +kernel)) (by decide)
theorem s431 : Prefix 5147582167124090170039750497405997 51475821671240901514799511714377883 := jump s430 (direct 5147582167124090170039750497405982 51475821671240901514799511714377928 14 (by decide +kernel)) (by decide)
theorem s432 : Prefix 5147582167124090170039750497406068 51475821671240901514799511714377440 := jump s431 (direct 5147582167124090170039750497405997 51475821671240901514799511714377883 70 (by decide +kernel)) (by decide)
theorem s433 : Prefix 5147582167124090170039750497407389 51475821671240901514799511714373967 := jump s432 (factored 5147582167124090170039750497406068 51475821671240901514799511714377440 1320 [2153, 228913, 1148898033257458171690948601] ⟨p2153, p228913, p1148898033257458171690948601, trivial⟩ (by decide +kernel)) (by decide)
theorem s434 : Prefix 5147582167124090170039750497407392 51475821671240901514799511714373962 := jump s433 (direct 5147582167124090170039750497407389 51475821671240901514799511714373967 2 (by decide +kernel)) (by decide)
theorem s435 : Prefix 5147582167124090170039750497407396 51475821671240901514799511714373952 := jump s434 (direct 5147582167124090170039750497407392 51475821671240901514799511714373962 3 (by decide +kernel)) (by decide)
theorem s436 : Prefix 5147582167124090170039750497407487 51475821671240901514799511714373753 := jump s435 (direct 5147582167124090170039750497407396 51475821671240901514799511714373952 90 (by decide +kernel)) (by decide)
theorem s437 : Prefix 5147582167124090170039750497407541 51475821671240901514799511714373587 := jump s436 (direct 5147582167124090170039750497407487 51475821671240901514799511714373753 53 (by decide +kernel)) (by decide)
theorem s438 : Prefix 5147582167124090170039750497407542 51475821671240901514799511714373584 := jump s437 (direct 5147582167124090170039750497407541 51475821671240901514799511714373587 0 (by decide +kernel)) (by decide)
theorem s439 : Prefix 5147582167124090170039750497407562 51475821671240901514799511714373518 := jump s438 (direct 5147582167124090170039750497407542 51475821671240901514799511714373584 19 (by decide +kernel)) (by decide)
theorem s440 : Prefix 5147582167124090170039750497407563 51475821671240901514799511714373515 := jump s439 (direct 5147582167124090170039750497407562 51475821671240901514799511714373518 0 (by decide +kernel)) (by decide)
theorem s441 : Prefix 5147582167124090170039750497407569 51475821671240901514799511714373497 := jump s440 (direct 5147582167124090170039750497407563 51475821671240901514799511714373515 5 (by decide +kernel)) (by decide)
theorem s442 : Prefix 5147582167124090170039750497407583 51475821671240901514799511714372597 := jump s441 (direct 5147582167124090170039750497407569 51475821671240901514799511714373497 13 (by decide +kernel)) (by decide)
theorem s443 : Prefix 5147582167124090170039750497407584 51475821671240901514799511714372594 := jump s442 (direct 5147582167124090170039750497407583 51475821671240901514799511714372597 0 (by decide +kernel)) (by decide)
theorem s444 : Prefix 5147582167124090170039750497407585 51475821671240901514799511714372433 := jump s443 (direct 5147582167124090170039750497407584 51475821671240901514799511714372594 0 (by decide +kernel)) (by decide)
theorem s445 : Prefix 5147582167124090170039750497407587 51475821671240901514799511714372429 := jump s444 (direct 5147582167124090170039750497407585 51475821671240901514799511714372433 1 (by decide +kernel)) (by decide)
theorem s446 : Prefix 5147582167124090170039750497407598 51475821671240901514799511714372400 := jump s445 (direct 5147582167124090170039750497407587 51475821671240901514799511714372429 10 (by decide +kernel)) (by decide)
theorem s447 : Prefix 5147582167124090170039750497407609 51475821671240901514799511714372343 := jump s446 (direct 5147582167124090170039750497407598 51475821671240901514799511714372400 10 (by decide +kernel)) (by decide)
theorem s448 : Prefix 5147582167124090170039750497407611 51475821671240901514799511714372339 := jump s447 (direct 5147582167124090170039750497407609 51475821671240901514799511714372343 1 (by decide +kernel)) (by decide)
theorem s449 : Prefix 5147582167124090170039750497452728 51475821671240901514799511708020262 := jump s448 (factored 5147582167124090170039750497407611 51475821671240901514799511714372339 45116 [6306961, 84561937, 1061697769274428918837] ⟨p6306961, p84561937, p1061697769274428918837, trivial⟩ (by decide +kernel)) (by decide)
theorem s450 : Prefix 5147582167124090170039750498991995 51475821671240901514799511703992677 := jump s449 (factored 5147582167124090170039750497452728 51475821671240901514799511708020262 1539266 [2488319, 38514554093, 5908334066109576727] ⟨p2488319, p38514554093, p5908334066109576727, trivial⟩ (by decide +kernel)) (by decide)
theorem s451 : Prefix 5147582167124090170039750498991998 51475821671240901514799511703992672 := jump s450 (direct 5147582167124090170039750498991995 51475821671240901514799511703992677 2 (by decide +kernel)) (by decide)
theorem s452 : Prefix 5147582167124090170039750498992032 51475821671240901514799511703992572 := jump s451 (direct 5147582167124090170039750498991998 51475821671240901514799511703992672 33 (by decide +kernel)) (by decide)
theorem s453 : Prefix 5147582167124090170039750499017316 51475821671240901514799511703857700 := jump s452 (factored 5147582167124090170039750498992032 51475821671240901514799511703992572 25283 [109589, 255056706797699, 20257799148688159] ⟨p109589, p255056706797699, p20257799148688159, trivial⟩ (by decide +kernel)) (by decide)
theorem s454 : Prefix 5147582167124090170039750499017318 51475821671240901514799511703857696 := jump s453 (direct 5147582167124090170039750499017316 51475821671240901514799511703857700 1 (by decide +kernel)) (by decide)
theorem s455 : Prefix 5147582167124090170039750499017325 51475821671240901514799511703857583 := jump s454 (direct 5147582167124090170039750499017318 51475821671240901514799511703857696 6 (by decide +kernel)) (by decide)
theorem s456 : Prefix 5147582167124090170039750499017327 51475821671240901514799511703857579 := jump s455 (direct 5147582167124090170039750499017325 51475821671240901514799511703857583 1 (by decide +kernel)) (by decide)
theorem s457 : Prefix 5147582167124090170039750499017335 51475821671240901514799511703857553 := jump s456 (direct 5147582167124090170039750499017327 51475821671240901514799511703857579 7 (by decide +kernel)) (by decide)
theorem s458 : Prefix 5147582167124090170039750499017360 51475821671240901514799511703857426 := jump s457 (direct 5147582167124090170039750499017335 51475821671240901514799511703857553 24 (by decide +kernel)) (by decide)
theorem s459 : Prefix 5147582167124090171664455442620307 51475821671240901503485771157114071 := jump s458 (factored 5147582167124090170039750499017360 51475821671240901514799511703857426 1624704943602946 [9689035603140409, 58440701590581647941] ⟨p9689035603140409, p58440701590581647941, trivial⟩ (by decide +kernel)) (by decide)
theorem s460 : Prefix 5147582167124090171664455442620308 51475821671240901503485771157114058 := jump s459 (direct 5147582167124090171664455442620307 51475821671240901503485771157114071 0 (by decide +kernel)) (by decide)
theorem s461 : Prefix 5147582167124090171664455442620314 51475821671240901503485771157114042 := jump s460 (direct 5147582167124090171664455442620308 51475821671240901503485771157114058 5 (by decide +kernel)) (by decide)
theorem s462 : Prefix 5147582167124090171664455442620317 51475821671240901503485771157114037 := jump s461 (direct 5147582167124090171664455442620314 51475821671240901503485771157114042 2 (by decide +kernel)) (by decide)
theorem s463 : Prefix 5147582167124090171664455442620357 51475821671240901503485771157113901 := jump s462 (direct 5147582167124090171664455442620317 51475821671240901503485771157114037 39 (by decide +kernel)) (by decide)
theorem s464 : Prefix 5147582167124090171664455442620367 51475821671240901503485771157113869 := jump s463 (direct 5147582167124090171664455442620357 51475821671240901503485771157113901 9 (by decide +kernel)) (by decide)
theorem s465 : Prefix 5147582167124090171664455442620368 51475821671240901503485771157113860 := jump s464 (direct 5147582167124090171664455442620367 51475821671240901503485771157113869 0 (by decide +kernel)) (by decide)
theorem s466 : Prefix 5147582167124090171664455442620372 51475821671240901503485771157113838 := jump s465 (direct 5147582167124090171664455442620368 51475821671240901503485771157113860 3 (by decide +kernel)) (by decide)
theorem s467 : Prefix 5147582167124090171664455442620607 51475821671240901503485771157113363 := jump s466 (factored 5147582167124090171664455442620372 51475821671240901503485771157113838 234 [241, 2349518831467427040462665004138349] ⟨p241, p2349518831467427040462665004138349, trivial⟩ (by decide +kernel)) (by decide)
theorem s468 : Prefix 5147582167124090171664455442620611 51475821671240901503485771157113349 := jump s467 (direct 5147582167124090171664455442620607 51475821671240901503485771157113363 3 (by decide +kernel)) (by decide)
theorem s469 : Prefix 5147582167124090171664455442620614 51475821671240901503485771157113344 := jump s468 (direct 5147582167124090171664455442620611 51475821671240901503485771157113349 2 (by decide +kernel)) (by decide)
theorem s470 : Prefix 5147582167124090171664455442620616 51475821671240901503485771157113296 := jump s469 (direct 5147582167124090171664455442620614 51475821671240901503485771157113344 1 (by decide +kernel)) (by decide)
theorem s471 : Prefix 5147582167124090171664455442620617 51475821671240901503485771157113293 := jump s470 (direct 5147582167124090171664455442620616 51475821671240901503485771157113296 0 (by decide +kernel)) (by decide)
theorem s472 : Prefix 5147582167124090171664455442620620 51475821671240901503485771157113278 := jump s471 (direct 5147582167124090171664455442620617 51475821671240901503485771157113293 2 (by decide +kernel)) (by decide)
theorem s473 : Prefix 5147582167124090171664455442620627 51475821671240901503485771157113223 := jump s472 (direct 5147582167124090171664455442620620 51475821671240901503485771157113278 6 (by decide +kernel)) (by decide)
theorem s474 : Prefix 5147582167124090171664455442620645 51475821671240901503485771157113165 := jump s473 (direct 5147582167124090171664455442620627 51475821671240901503485771157113223 17 (by decide +kernel)) (by decide)
theorem s475 : Prefix 5147582167124090171664455442620647 51475821671240901503485771157113161 := jump s474 (direct 5147582167124090171664455442620645 51475821671240901503485771157113165 1 (by decide +kernel)) (by decide)
theorem s476 : Prefix 5147582167124090171664455442620693 51475821671240901503485771157113063 := jump s475 (direct 5147582167124090171664455442620647 51475821671240901503485771157113161 45 (by decide +kernel)) (by decide)
theorem s477 : Prefix 5147582167124090171664455442620695 51475821671240901503485771157113059 := jump s476 (direct 5147582167124090171664455442620693 51475821671240901503485771157113063 1 (by decide +kernel)) (by decide)
theorem s478 : Prefix 5147582167124090171664455442620698 51475821671240901503485771157113044 := jump s477 (direct 5147582167124090171664455442620695 51475821671240901503485771157113059 2 (by decide +kernel)) (by decide)
theorem s479 : Prefix 5147582167124090171664455442623138 51475821671240901503485771157104618 := jump s478 (factored 5147582167124090171664455442620698 51475821671240901503485771157113044 2439 [5987, 6972467, 443299932571, 30598672261831] ⟨p5987, p6972467, p443299932571, p30598672261831, trivial⟩ (by decide +kernel)) (by decide)
theorem s480 : Prefix 5147582167124090171664455442623140 51475821671240901503485771157104608 := jump s479 (direct 5147582167124090171664455442623138 51475821671240901503485771157104618 1 (by decide +kernel)) (by decide)
theorem s481 : Prefix 5147582167124090171664455442623142 51475821671240901503485771157104594 := jump s480 (direct 5147582167124090171664455442623140 51475821671240901503485771157104608 1 (by decide +kernel)) (by decide)
theorem s482 : Prefix 5147582167124090171664455442623193 51475821671240901503485771157104477 := jump s481 (direct 5147582167124090171664455442623142 51475821671240901503485771157104594 50 (by decide +kernel)) (by decide)
theorem s483 : Prefix 5147582167124090171664455442623194 51475821671240901503485771157104464 := jump s482 (direct 5147582167124090171664455442623193 51475821671240901503485771157104477 0 (by decide +kernel)) (by decide)
theorem s484 : Prefix 5147582167124090171664455442636774 51475821671240901503485771157074524 := jump s483 (factored 5147582167124090171664455442623194 51475821671240901503485771157104464 13579 [16361, 68405199247573, 505937669536202513] ⟨p16361, p68405199247573, p505937669536202513, trivial⟩ (by decide +kernel)) (by decide)
theorem s485 : Prefix 5147582167124090171664455442636775 51475821671240901503485771157074521 := jump s484 (direct 5147582167124090171664455442636774 51475821671240901503485771157074524 0 (by decide +kernel)) (by decide)
theorem s486 : Prefix 5147582167124090171664455442639281 51475821671240901503485771157066683 := jump s485 (factored 5147582167124090171664455442636775 51475821671240901503485771157074521 2505 [5333, 2478355947377, 42841109356867005109] ⟨p5333, p2478355947377, p42841109356867005109, trivial⟩ (by decide +kernel)) (by decide)
theorem s487 : Prefix 5147582167124090171664455442639283 51475821671240901503485771157066679 := jump s486 (direct 5147582167124090171664455442639281 51475821671240901503485771157066683 1 (by decide +kernel)) (by decide)
theorem s488 : Prefix 5147582167124090171664455442639408 51475821671240901503485771157066398 := jump s487 (direct 5147582167124090171664455442639283 51475821671240901503485771157066679 124 (by decide +kernel)) (by decide)
theorem s489 : Prefix 5147582167124090171664455442639412 51475821671240901503485771157066336 := jump s488 (direct 5147582167124090171664455442639408 51475821671240901503485771157066398 3 (by decide +kernel)) (by decide)
theorem s490 : Prefix 5147582167124090171664455442639415 51475821671240901503485771157066331 := jump s489 (direct 5147582167124090171664455442639412 51475821671240901503485771157066336 2 (by decide +kernel)) (by decide)
theorem s491 : Prefix 5147582167124090171664455442639416 51475821671240901503485771157066314 := jump s490 (direct 5147582167124090171664455442639415 51475821671240901503485771157066331 0 (by decide +kernel)) (by decide)
theorem s492 : Prefix 5147582167124090171664455442639418 51475821671240901503485771157066310 := jump s491 (direct 5147582167124090171664455442639416 51475821671240901503485771157066314 1 (by decide +kernel)) (by decide)
theorem s493 : Prefix 5147582167124090171664455442639429 51475821671240901503485771157066281 := jump s492 (direct 5147582167124090171664455442639418 51475821671240901503485771157066310 10 (by decide +kernel)) (by decide)
theorem s494 : Prefix 5147582167124090171664455442639484 51475821671240901503485771157065796 := jump s493 (direct 5147582167124090171664455442639429 51475821671240901503485771157066281 54 (by decide +kernel)) (by decide)
theorem s495 : Prefix 5147582167124090171664455442639487 51475821671240901503485771157065791 := jump s494 (direct 5147582167124090171664455442639484 51475821671240901503485771157065796 2 (by decide +kernel)) (by decide)
theorem s496 : Prefix 5147582167124090171664455442639499 51475821671240901503485771157065743 := jump s495 (direct 5147582167124090171664455442639487 51475821671240901503485771157065791 11 (by decide +kernel)) (by decide)
theorem s497 : Prefix 5147582167124090171664455442667548 51475821671240901503485771156963528 := jump s496 (factored 5147582167124090171664455442639499 51475821671240901503485771157065743 28048 [74167, 2143681323869, 3561435111708883223] ⟨p74167, p2143681323869, p3561435111708883223, trivial⟩ (by decide +kernel)) (by decide)
theorem s498 : Prefix 5147582167124090171664455442667559 51475821671240901503485771156963507 := jump s497 (direct 5147582167124090171664455442667548 51475821671240901503485771156963528 10 (by decide +kernel)) (by decide)
theorem s499 : Prefix 5147582167124090171664455442667561 51475821671240901503485771156963503 := jump s498 (direct 5147582167124090171664455442667559 51475821671240901503485771156963507 1 (by decide +kernel)) (by decide)
theorem s500 : Prefix 5147582167124090171664455442684957 51475821671240901503485771156918651 := jump s499 (factored 5147582167124090171664455442667561 51475821671240901503485771156963503 17395 [27457, 2025948971, 54955869953, 185225296939] ⟨p27457, p2025948971, p54955869953, p185225296939, trivial⟩ (by decide +kernel)) (by decide)
theorem s501 : Prefix 5147582167124090171664455442684968 51475821671240901503485771156918598 := jump s500 (direct 5147582167124090171664455442684957 51475821671240901503485771156918651 10 (by decide +kernel)) (by decide)
theorem s502 : Prefix 5147582167124090171664455442684976 51475821671240901503485771156918502 := jump s501 (direct 5147582167124090171664455442684968 51475821671240901503485771156918598 7 (by decide +kernel)) (by decide)
theorem s503 : Prefix 5147582167124090171664455442684979 51475821671240901503485771156918497 := jump s502 (direct 5147582167124090171664455442684976 51475821671240901503485771156918502 2 (by decide +kernel)) (by decide)
theorem s504 : Prefix 5147582167124090171664455442987500 51475821671240901503485771156041164 := jump s503 (factored 5147582167124090171664455442684979 51475821671240901503485771156918497 302520 [574813, 985075212953864851267285649413] ⟨p574813, p985075212953864851267285649413, trivial⟩ (by decide +kernel)) (by decide)
theorem s505 : Prefix 5147582167124090171664455442987516 51475821671240901503485771156041126 := jump s504 (direct 5147582167124090171664455442987500 51475821671240901503485771156041164 15 (by decide +kernel)) (by decide)
theorem s506 : Prefix 5147582167124090171664455442987517 51475821671240901503485771156041123 := jump s505 (direct 5147582167124090171664455442987516 51475821671240901503485771156041126 0 (by decide +kernel)) (by decide)
theorem s507 : Prefix 5147582167124090171664455442987591 51475821671240901503485771156040887 := jump s506 (direct 5147582167124090171664455442987517 51475821671240901503485771156041123 73 (by decide +kernel)) (by decide)
theorem s508 : Prefix 5147582167124090171664455442987597 51475821671240901503485771156040869 := jump s507 (direct 5147582167124090171664455442987591 51475821671240901503485771156040887 5 (by decide +kernel)) (by decide)
theorem s509 : Prefix 5147582167124090171664455442987602 51475821671240901503485771156040858 := jump s508 (direct 5147582167124090171664455442987597 51475821671240901503485771156040869 4 (by decide +kernel)) (by decide)
theorem s510 : Prefix 5147582167124090171664455454582263 51475821671240901503485771119546821 := jump s509 (factored 5147582167124090171664455442987602 51475821671240901503485771156040858 11594660 [24899377, 22740891805592160669381497617] ⟨p24899377, p22740891805592160669381497617, trivial⟩ (by decide +kernel)) (by decide)
theorem s511 : Prefix 5147582167124090171664455454582271 51475821671240901503485771119546801 := jump s510 (direct 5147582167124090171664455454582263 51475821671240901503485771119546821 7 (by decide +kernel)) (by decide)
theorem s512 : Prefix 5147582167124090171664455454582275 51475821671240901503485771119546787 := jump s511 (direct 5147582167124090171664455454582271 51475821671240901503485771119546801 3 (by decide +kernel)) (by decide)
theorem s513 : Prefix 5147582167124090171664455454582277 51475821671240901503485771119546783 := jump s512 (direct 5147582167124090171664455454582275 51475821671240901503485771119546787 1 (by decide +kernel)) (by decide)
theorem s514 : Prefix 5147582167124090171664455454582283 51475821671240901503485771119546771 := jump s513 (direct 5147582167124090171664455454582277 51475821671240901503485771119546783 5 (by decide +kernel)) (by decide)
theorem s515 : Prefix 5147582167124090171664455454582307 51475821671240901503485771119546719 := jump s514 (direct 5147582167124090171664455454582283 51475821671240901503485771119546771 23 (by decide +kernel)) (by decide)
theorem s516 : Prefix 5147582167124090171664455454582310 51475821671240901503485771119546714 := jump s515 (direct 5147582167124090171664455454582307 51475821671240901503485771119546719 2 (by decide +kernel)) (by decide)
theorem s517 : Prefix 56623403838364991675150226574129025 566234038383649916751502265741290249 := restart s516 p566234038383649916751502265741290249
theorem s518 : Prefix 56623403838364991675150226574129027 566234038383649916751502265741290245 := jump s517 (direct 56623403838364991675150226574129025 566234038383649916751502265741290249 1 (by decide +kernel)) (by decide)
theorem s519 : Prefix 56623403838364991675150226574129043 566234038383649916751502265741290031 := jump s518 (direct 56623403838364991675150226574129027 566234038383649916751502265741290245 15 (by decide +kernel)) (by decide)
theorem s520 : Prefix 56623403838364991675150226574129047 566234038383649916751502265741289979 := jump s519 (direct 56623403838364991675150226574129043 566234038383649916751502265741290031 3 (by decide +kernel)) (by decide)
theorem s521 : Prefix 56623403838364991675150378379442916 566234038383649916751501905203669480 := jump s520 (factored 56623403838364991675150226574129047 566234038383649916751502265741289979 151805313868 [208732306631, 29840011461336041830359899] ⟨p208732306631, p29840011461336041830359899, trivial⟩ (by decide +kernel)) (by decide)
theorem s522 : Prefix 56623403838364991675150378379442917 566234038383649916751501905203669473 := jump s521 (direct 56623403838364991675150378379442916 566234038383649916751501905203669480 0 (by decide +kernel)) (by decide)
theorem s523 : Prefix 56623403838364991675150378379442918 566234038383649916751501905203669470 := jump s522 (direct 56623403838364991675150378379442917 566234038383649916751501905203669473 0 (by decide +kernel)) (by decide)
theorem s524 : Prefix 56623403838364991704393169199289375 566234038383649916657924598862008867 := jump s523 (factored 56623403838364991675150378379442918 566234038383649916751501905203669470 29242790819846456 [64334515521814147, 96815439918999667387] ⟨p64334515521814147, p96815439918999667387, trivial⟩ (by decide +kernel)) (by decide)
theorem s525 : Prefix 56623403838364991704393169199298173 566234038383649916657924598861984387 := jump s524 (factored 56623403838364991704393169199289375 566234038383649916657924598862008867 8797 [15683, 11453281207, 34676047697229713618009] ⟨p15683, p11453281207, p34676047697229713618009, trivial⟩ (by decide +kernel)) (by decide)
theorem s526 : Prefix 56623403838364991704393169199298174 566234038383649916657924598861984384 := jump s525 (direct 56623403838364991704393169199298173 566234038383649916657924598861984387 0 (by decide +kernel)) (by decide)
theorem s527 : Prefix 56623403838364991704393169199298204 566234038383649916657924598861984294 := jump s526 (direct 56623403838364991704393169199298174 566234038383649916657924598861984384 29 (by decide +kernel)) (by decide)
theorem s528 : Prefix 56623403838364991704393169199298205 566234038383649916657924598861984257 := jump s527 (direct 56623403838364991704393169199298204 566234038383649916657924598861984294 0 (by decide +kernel)) (by decide)
theorem s529 : Prefix 56623403838364991704393169199298214 566234038383649916657924598861984230 := jump s528 (direct 56623403838364991704393169199298205 566234038383649916657924598861984257 8 (by decide +kernel)) (by decide)
theorem s530 : Prefix 56623403838364991704393169199298215 566234038383649916657924598861984181 := jump s529 (direct 56623403838364991704393169199298214 566234038383649916657924598861984230 0 (by decide +kernel)) (by decide)
theorem s531 : Prefix 622857442222014908362317768061282397 6228574422220149083623177680612823969 := restart s530 p6228574422220149083623177680612823969
theorem s532 : Prefix 622857442222014908362317768061282399 6228574422220149083623177680612823965 := jump s531 (direct 622857442222014908362317768061282397 6228574422220149083623177680612823969 1 (by decide +kernel)) (by decide)
theorem s533 : Prefix 622857442222014908362317768061282424 6228574422220149083623177680612823792 := jump s532 (direct 622857442222014908362317768061282399 6228574422220149083623177680612823965 24 (by decide +kernel)) (by decide)
theorem s534 : Prefix 622857442222014908362317768061282426 6228574422220149083623177680612823788 := jump s533 (direct 622857442222014908362317768061282424 6228574422220149083623177680612823792 1 (by decide +kernel)) (by decide)
theorem s535 : Prefix 622857442222014908362317768061282431 6228574422220149083623177680612823777 := jump s534 (direct 622857442222014908362317768061282426 6228574422220149083623177680612823788 4 (by decide +kernel)) (by decide)
theorem s536 : Prefix 622857442222014908362317768061283841 6228574422220149083623177680612817021 := jump s535 (factored 622857442222014908362317768061282431 6228574422220149083623177680612823777 1409 [5347, 968731666127, 13227192156651829569581] ⟨p5347, p968731666127, p13227192156651829569581, trivial⟩ (by decide +kernel)) (by decide)
theorem s537 : Prefix 622857442222014908362317768061285234 6228574422220149083623177680612811958 := jump s536 (factored 622857442222014908362317768061283841 6228574422220149083623177680612817021 1392 [3671, 574522792079, 32485510520932907925181] ⟨p3671, p574522792079, p32485510520932907925181, trivial⟩ (by decide +kernel)) (by decide)
theorem s538 : Prefix 622857442222014908362317768061285237 6228574422220149083623177680612811899 := jump s537 (direct 622857442222014908362317768061285234 6228574422220149083623177680612811958 2 (by decide +kernel)) (by decide)
theorem s539 : Prefix 622857442222014908362317768061285248 6228574422220149083623177680612811878 := jump s538 (direct 622857442222014908362317768061285237 6228574422220149083623177680612811899 10 (by decide +kernel)) (by decide)
theorem s540 : Prefix 622857442222014908362317768061285249 6228574422220149083623177680612811875 := jump s539 (direct 622857442222014908362317768061285248 6228574422220149083623177680612811878 0 (by decide +kernel)) (by decide)
theorem s541 : Prefix 622857442222014908362317768061285349 6228574422220149083623177680612811675 := jump s540 (direct 622857442222014908362317768061285249 6228574422220149083623177680612811875 99 (by decide +kernel)) (by decide)
theorem s542 : Prefix 622857442222014908362317768061285351 6228574422220149083623177680612811671 := jump s541 (direct 622857442222014908362317768061285349 6228574422220149083623177680612811675 1 (by decide +kernel)) (by decide)
theorem s543 : Prefix 622857442222014908362317768061285355 6228574422220149083623177680612811637 := jump s542 (direct 622857442222014908362317768061285351 6228574422220149083623177680612811671 3 (by decide +kernel)) (by decide)
theorem s544 : Prefix 622857442222014908362317768061295813 6228574422220149083623177680612789107 := jump s543 (factored 622857442222014908362317768061285355 6228574422220149083623177680612811637 10457 [12073, 15416499792843577, 368112327136539049] ⟨p12073, p15416499792843577, p368112327136539049, trivial⟩ (by decide +kernel)) (by decide)
theorem s545 : Prefix 622857442222014908362317768061295815 6228574422220149083623177680612789099 := jump s544 (direct 622857442222014908362317768061295813 6228574422220149083623177680612789107 1 (by decide +kernel)) (by decide)
theorem s546 : Prefix 622857442222014908362317768061295821 6228574422220149083623177680612788867 := jump s545 (direct 622857442222014908362317768061295815 6228574422220149083623177680612789099 5 (by decide +kernel)) (by decide)
theorem s547 : Prefix 622857442222014908362317768061295824 6228574422220149083623177680612788862 := jump s546 (direct 622857442222014908362317768061295821 6228574422220149083623177680612788867 2 (by decide +kernel)) (by decide)
theorem s548 : Prefix 622857442222014908362317768061298167 6228574422220149083623177680612776249 := jump s547 (factored 622857442222014908362317768061295824 6228574422220149083623177680612788862 2342 [10271, 43006547, 155107943406055569716247337] ⟨p10271, p43006547, p155107943406055569716247337, trivial⟩ (by decide +kernel)) (by decide)
theorem s549 : Prefix 622857442222014908362317768061298170 6228574422220149083623177680612776238 := jump s548 (direct 622857442222014908362317768061298167 6228574422220149083623177680612776249 2 (by decide +kernel)) (by decide)
theorem s550 : Prefix 622857442222014908362317768061298400 6228574422220149083623177680612773698 := jump s549 (factored 622857442222014908362317768061298170 6228574422220149083623177680612776238 229 [2311, 29647043982873924673238837943202399] ⟨p2311, p29647043982873924673238837943202399, trivial⟩ (by decide +kernel)) (by decide)
theorem s551 : Prefix 622857442222014908362317768061298406 6228574422220149083623177680612773662 := jump s550 (direct 622857442222014908362317768061298400 6228574422220149083623177680612773698 5 (by decide +kernel)) (by decide)
theorem s552 : Prefix 622857442222014908362317768061298412 6228574422220149083623177680612773650 := jump s551 (direct 622857442222014908362317768061298406 6228574422220149083623177680612773662 5 (by decide +kernel)) (by decide)
theorem s553 : Prefix 622857442222014908362317768061298444 6228574422220149083623177680612773536 := jump s552 (direct 622857442222014908362317768061298412 6228574422220149083623177680612773650 31 (by decide +kernel)) (by decide)
theorem s554 : Prefix 622857442222014908362317768061298446 6228574422220149083623177680612773532 := jump s553 (direct 622857442222014908362317768061298444 6228574422220149083623177680612773536 1 (by decide +kernel)) (by decide)
theorem s555 : Prefix 622857442222014908362317768061298455 6228574422220149083623177680612773501 := jump s554 (direct 622857442222014908362317768061298446 6228574422220149083623177680612773532 8 (by decide +kernel)) (by decide)
theorem s556 : Prefix 622857442222014908362317768061298458 6228574422220149083623177680612773496 := jump s555 (direct 622857442222014908362317768061298455 6228574422220149083623177680612773501 2 (by decide +kernel)) (by decide)
theorem s557 : Prefix 622857442222014908362317768061299999 6228574422220149083623177680612770007 := jump s556 (factored 622857442222014908362317768061298458 6228574422220149083623177680612773496 1540 [1949, 76189352740797427, 461397481836993563] ⟨p1949, p76189352740797427, p461397481836993563, trivial⟩ (by decide +kernel)) (by decide)
theorem s558 : Prefix 622857442222014908362317768061300000 6228574422220149083623177680612769896 := jump s557 (direct 622857442222014908362317768061299999 6228574422220149083623177680612770007 0 (by decide +kernel)) (by decide)
theorem s559 : Prefix 622857442222014908362317768061300032 6228574422220149083623177680612769806 := jump s558 (direct 622857442222014908362317768061300000 6228574422220149083623177680612769896 31 (by decide +kernel)) (by decide)
theorem s560 : Prefix 622857442222014908362317768061300033 6228574422220149083623177680612769803 := jump s559 (direct 622857442222014908362317768061300032 6228574422220149083623177680612769806 0 (by decide +kernel)) (by decide)
theorem s561 : Prefix 622857442222014908362317768061300118 6228574422220149083623177680612769556 := jump s560 (direct 622857442222014908362317768061300033 6228574422220149083623177680612769803 84 (by decide +kernel)) (by decide)
theorem s562 : Prefix 622857442222014908362317768061300120 6228574422220149083623177680612769548 := jump s561 (direct 622857442222014908362317768061300118 6228574422220149083623177680612769556 1 (by decide +kernel)) (by decide)
theorem s563 : Prefix 622857442222014908362317768061300275 6228574422220149083623177680612769063 := jump s562 (factored 622857442222014908362317768061300120 6228574422220149083623177680612769548 154 [331, 43313, 2089831, 309031633, 7399817007085781] ⟨p331, p43313, p2089831, p309031633, p7399817007085781, trivial⟩ (by decide +kernel)) (by decide)
theorem s564 : Prefix 622857442222014908362317768061300281 6228574422220149083623177680612769051 := jump s563 (direct 622857442222014908362317768061300275 6228574422220149083623177680612769063 5 (by decide +kernel)) (by decide)
theorem s565 : Prefix 622857442222014908362317768061963185 6228574422220149083623177680611269959 := jump s564 (factored 622857442222014908362317768061300281 6228574422220149083623177680612769051 662903 [836189, 81936402708504464803836159632261] ⟨p836189, p81936402708504464803836159632261, trivial⟩ (by decide +kernel)) (by decide)
theorem s566 : Prefix 622857442222014908362317768061963186 6228574422220149083623177680611269956 := jump s565 (direct 622857442222014908362317768061963185 6228574422220149083623177680611269959 0 (by decide +kernel)) (by decide)
theorem s567 : Prefix 622857442222014908362317768062022847 6228574422220149083623177680611150573 := jump s566 (factored 622857442222014908362317768061963186 6228574422220149083623177680611269956 59660 [59723, 1147201557932817171271619886588623] ⟨p59723, p1147201557932817171271619886588623, trivial⟩ (by decide +kernel)) (by decide)
theorem s568 : Prefix 622857442222014908362317768062022850 6228574422220149083623177680611150568 := jump s567 (direct 622857442222014908362317768062022847 6228574422220149083623177680611150573 2 (by decide +kernel)) (by decide)
theorem s569 : Prefix 622857442222014908362317768062022867 6228574422220149083623177680611150509 := jump s568 (direct 622857442222014908362317768062022850 6228574422220149083623177680611150568 16 (by decide +kernel)) (by decide)
theorem s570 : Prefix 622857442222014908362317768062024975 6228574422220149083623177680611012561 := jump s569 (factored 622857442222014908362317768062022867 6228574422220149083623177680611150509 2107 [8287, 135841, 1000476551, 1763977013, 34486831789] ⟨p8287, p135841, p1000476551, p1763977013, p34486831789, trivial⟩ (by decide +kernel)) (by decide)
theorem s571 : Prefix 622857442222014908362317768062024989 6228574422220149083623177680611012519 := jump s570 (direct 622857442222014908362317768062024975 6228574422220149083623177680611012561 13 (by decide +kernel)) (by decide)
theorem s572 : Prefix 622857442222014908362317768062024992 6228574422220149083623177680611012508 := jump s571 (direct 622857442222014908362317768062024989 6228574422220149083623177680611012519 2 (by decide +kernel)) (by decide)
theorem s573 : Prefix 622857442222014908362317768062025032 6228574422220149083623177680611012422 := jump s572 (direct 622857442222014908362317768062024992 6228574422220149083623177680611012508 39 (by decide +kernel)) (by decide)
theorem s574 : Prefix 622857442222014908362317768062025033 6228574422220149083623177680611012415 := jump s573 (direct 622857442222014908362317768062025032 6228574422220149083623177680611012422 0 (by decide +kernel)) (by decide)
theorem s575 : Prefix 622857442222014908362317768062025034 6228574422220149083623177680611012412 := jump s574 (direct 622857442222014908362317768062025033 6228574422220149083623177680611012415 0 (by decide +kernel)) (by decide)
theorem s576 : Prefix 622857442222014908362317768062025122 6228574422220149083623177680611012222 := jump s575 (direct 622857442222014908362317768062025034 6228574422220149083623177680611012412 87 (by decide +kernel)) (by decide)
theorem s577 : Prefix 622857442222014908362317768062026352 6228574422220149083623177680611008286 := jump s576 (factored 622857442222014908362317768062025122 6228574422220149083623177680611012222 1229 [2707, 25310054911127314340544866821843507] ⟨p2707, p25310054911127314340544866821843507, trivial⟩ (by decide +kernel)) (by decide)
theorem s578 : Prefix 622857442222014908362317768062026570 6228574422220149083623177680611006442 := jump s577 (factored 622857442222014908362317768062026352 6228574422220149083623177680611008286 217 [1627, 5303, 120291240337, 66014320921248022937] ⟨p1627, p5303, p120291240337, p66014320921248022937, trivial⟩ (by decide +kernel)) (by decide)
theorem s579 : Prefix 622857442222014908362317768062026584 6228574422220149083623177680611005588 := jump s578 (direct 622857442222014908362317768062026570 6228574422220149083623177680611006442 13 (by decide +kernel)) (by decide)
theorem s580 : Prefix 622857442222014908362317768062026596 6228574422220149083623177680611005546 := jump s579 (direct 622857442222014908362317768062026584 6228574422220149083623177680611005588 11 (by decide +kernel)) (by decide)
theorem s581 : Prefix 622857442222014908362317768062026613 6228574422220149083623177680611005501 := jump s580 (direct 622857442222014908362317768062026596 6228574422220149083623177680611005546 16 (by decide +kernel)) (by decide)
theorem s582 : Prefix 622857442222014908362317768062026615 6228574422220149083623177680611005497 := jump s581 (direct 622857442222014908362317768062026613 6228574422220149083623177680611005501 1 (by decide +kernel)) (by decide)
theorem s583 : Prefix 622857442222014908362317768062026645 6228574422220149083623177680611005317 := jump s582 (direct 622857442222014908362317768062026615 6228574422220149083623177680611005497 29 (by decide +kernel)) (by decide)
theorem s584 : Prefix 622857442222014908362317768062026648 6228574422220149083623177680611005304 := jump s583 (direct 622857442222014908362317768062026645 6228574422220149083623177680611005317 2 (by decide +kernel)) (by decide)
theorem s585 : Prefix 622857442222014908362317768062026650 6228574422220149083623177680611005296 := jump s584 (direct 622857442222014908362317768062026648 6228574422220149083623177680611005304 1 (by decide +kernel)) (by decide)
theorem s586 : Prefix 622857442222014908362317768062026651 6228574422220149083623177680611005293 := jump s585 (direct 622857442222014908362317768062026650 6228574422220149083623177680611005296 0 (by decide +kernel)) (by decide)
theorem s587 : Prefix 622857442222014908362317768062026652 6228574422220149083623177680611005280 := jump s586 (direct 622857442222014908362317768062026651 6228574422220149083623177680611005293 0 (by decide +kernel)) (by decide)
theorem s588 : Prefix 622857442222014908362317768062026781 6228574422220149083623177680611003725 := jump s587 (direct 622857442222014908362317768062026652 6228574422220149083623177680611005280 128 (by decide +kernel)) (by decide)
theorem s589 : Prefix 622857442222014908362317768062026783 6228574422220149083623177680611003715 := jump s588 (direct 622857442222014908362317768062026781 6228574422220149083623177680611003725 1 (by decide +kernel)) (by decide)
theorem s590 : Prefix 622857442222014908362317768062026813 6228574422220149083623177680611003655 := jump s589 (direct 622857442222014908362317768062026783 6228574422220149083623177680611003715 29 (by decide +kernel)) (by decide)
theorem s591 : Prefix 622857442222014908362317768062026818 6228574422220149083623177680611003644 := jump s590 (direct 622857442222014908362317768062026813 6228574422220149083623177680611003655 4 (by decide +kernel)) (by decide)
theorem s592 : Prefix 622857442222014908362317768062026821 6228574422220149083623177680611003629 := jump s591 (direct 622857442222014908362317768062026818 6228574422220149083623177680611003644 2 (by decide +kernel)) (by decide)
theorem s593 : Prefix 622857442222014908362317768062026865 6228574422220149083623177680611003539 := jump s592 (direct 622857442222014908362317768062026821 6228574422220149083623177680611003629 43 (by decide +kernel)) (by decide)
theorem s594 : Prefix 622857442222014908362317768062026867 6228574422220149083623177680611003535 := jump s593 (direct 622857442222014908362317768062026865 6228574422220149083623177680611003539 1 (by decide +kernel)) (by decide)
theorem s595 : Prefix 622857442222014908362317768062026874 6228574422220149083623177680611003500 := jump s594 (direct 622857442222014908362317768062026867 6228574422220149083623177680611003535 6 (by decide +kernel)) (by decide)
theorem s596 : Prefix 622857442222014908362317768062026875 6228574422220149083623177680611003469 := jump s595 (direct 622857442222014908362317768062026874 6228574422220149083623177680611003500 0 (by decide +kernel)) (by decide)
theorem s597 : Prefix 622857442222014908362317768062026876 6228574422220149083623177680611003466 := jump s596 (direct 622857442222014908362317768062026875 6228574422220149083623177680611003469 0 (by decide +kernel)) (by decide)
theorem s598 : Prefix 622857442222014908362317768062026881 6228574422220149083623177680611003455 := jump s597 (direct 622857442222014908362317768062026876 6228574422220149083623177680611003466 4 (by decide +kernel)) (by decide)
theorem s599 : Prefix 622857442222014908362317768062028091 6228574422220149083623177680611000943 := jump s598 (factored 622857442222014908362317768062026881 6228574422220149083623177680611003455 1209 [1303, 52581979005695809608484232146377823] ⟨p1303, p52581979005695809608484232146377823, trivial⟩ (by decide +kernel)) (by decide)
theorem s600 : Prefix 6851431864442163991985495448673029035 68514318644421639919854954486730290349 := restart s599 p68514318644421639919854954486730290349
theorem checked_prefix : ∀ i, 1 ≤ i → i ≤ 6851431864442163991985495448673029034 → a i = 0 → (10*i+9).Prime := fun i hi hle => s600.ok i hi (Nat.lt_succ_of_le hle)
end Verify
open OMA.S_oeis_a261310

namespace ZeroSpacing

def N₀ := 6851431864442163991985495448673029034

theorem last_zero : a N₀ = 0 := by
  have hl {t v : ℕ} (h : Verify.Prefix t v) (hp : (10*(t+v)+9).Prime) :
      a (t+v) = 0 := by
    have hc : Verify.Clear t v v := by
      apply Verify.factored t v v [10*(t+v)+9] ⟨hp, trivial⟩
      simp [Nat.mod_eq_of_lt (show v < 10*(t+v)+9 by omega)]
    exact (Verify.skip h hc le_rfl).val.trans (Nat.sub_self v)
  rw [show N₀ = 622857442222014908362317768062028091 + 6228574422220149083623177680611000943 by decide +kernel]
  exact hl (t := 622857442222014908362317768062028091) (v := 6228574422220149083623177680611000943) Verify.s599 Verify.p68514318644421639919854954486730290349

theorem necessary {n : ℕ} (hn : 1 ≤ n) (hz : a n = 0) (hbad : ¬ (X n).Prime) :
    ∃ b, N₀ ≤ b ∧ Cycle b n ∧ 142 ≤ K b n ∧
      13*(n-(b+1)) + 2 + r (X n) ≤ 7*X b + 6*(X n).sqrt ∧
      n-(b+1) ≤ (K b n+1)*B b ∧
      X b < (12*(K b n+1)+1)^(20*((K b n).sqrt+1)+4) ∧
      (1000000000 < K b n ∨ 28 ≤ G b n) ∧
      (G b n = 0 → 1200000000000000000 ≤ K b n) ∧
      X b < 11532 * (K b n + 1)^2 * (12*(G b n+1)+1)^(20*((G b n).sqrt+1)) ∧
      (∀ m, 0 < m → Nat.Coprime m 10 → (∀ t, b < t → t < n → g t ∣ m) →
        9*X b < 20*m) := by
  have hbig : N₀ < n := by
    by_contra! h
    exact hbad (Verify.checked_prefix n hn h hz)
  let b := Nat.findGreatest (fun i => a i = 0) (n-1)
  have hle : b ≤ n-1 := Nat.findGreatest_le _
  have hl : N₀ ≤ n-1 := by omega
  have hb : N₀ ≤ b := Nat.le_findGreatest hl last_zero
  have hpos : 1 ≤ N₀ := by decide +kernel
  have h : Cycle b n := by
    refine ⟨by omega, Nat.findGreatest_spec (P := fun i => a i = 0) hl last_zero, by omega, ?_, hz⟩
    intro i hbi hin
    exact Nat.findGreatest_is_greatest (P := fun i => a i = 0) hbi (by omega)
  have hp : 68514318644421639919854954486730290349 ≤ X b := by
    unfold X
    unfold N₀ at hb
    omega
  exact ⟨b, hb, h, h.at_least_142 hp hbad,
    small_gap h.pos h.start h.lt h.mid h.stop hbad, h.time_bound hbad, h.jump_lower hbad,
    (h.dichotomy hp hbad).1, (h.dichotomy hp hbad).2, h.combined_bound hbad,
    fun _ hm hc hd => h.large_multiple hm hc hd (by omega) hbad⟩

theorem prime_of_few_jumps {b n : ℕ} (h : Cycle b n) (hk : K b n ≤ 141) :
    (10*n+9).Prime := by
  by_contra hbad
  obtain ⟨c, _, h', hc, _⟩ := necessary (h.pos.trans h.lt.le) h.stop hbad
  rcases lt_trichotomy c b with hlt | rfl | hgt
  · exact h'.mid b hlt h.lt h.start
  · omega
  · exact h.mid c hgt h'.lt h'.start

end ZeroSpacing
#print axioms ZeroSpacing.prime_of_few_jumps
#print axioms ZeroSpacing.necessary
#print axioms ZeroSpacing.Cycle.composite_needs_jumps
