import OMAStatements.S_oeis_a261310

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
    (h : qs.prod = p-1 ∧ mp p a 256 (p-1) = 1%p ∧
      (qs.all fun q => mp p a 256 ((p-1)/q) != 1%p) = true) : p.Prime := by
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
namespace ZeroSpacing

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h
namespace Tail
theorem block2 {k z : ℕ} (hbig : 2365300100298933078067126427717491584618660050642269 ≤ X b) (hw : 14039527830079534284650780 * B b ≤ X b)
    (c : Covered b n 14039527830079534284650780 k z) :
    Covered b n 14039527830079534284650780 (k+2) (2*z+3543038552+2*(11+3543079511)) :=
  h.group (m := 2) c hw 3962521243593829 3543079511 3543038552 (by decide +kernel) (by decide +kernel)
    (le_trans (by decide +kernel) (Nat.mul_le_mul_left 3543038552 hbig))
theorem block3 {k z : ℕ} (hbig : 2365300100298933078067126427717491584618660050642269 ≤ X b) (hw : 14039527830079534284650780 * B b ≤ X b)
    (c : Covered b n 14039527830079534284650780 k z) :
    Covered b n 14039527830079534284650780 (k+3) (2*z+97378512208928+3*(11+97378521886701)) :=
  h.group (m := 3) c hw 144174788835 97378521886701 97378512208928 (by decide +kernel) (by decide +kernel)
    (le_trans (by decide +kernel) (Nat.mul_le_mul_left 97378512208928 hbig))
theorem block4 {k z : ℕ} (hbig : 2365300100298933078067126427717491584618660050642269 ≤ X b) (hw : 14039527830079534284650780 * B b ≤ X b)
    (c : Covered b n 14039527830079534284650780 k z) :
    Covered b n 14039527830079534284650780 (k+4) (2*z+44865605188952011+4*(11+44865605496391313)) :=
  h.group (m := 4) c hw 312924069 44865605496391313 44865605188952011 (by decide +kernel) (by decide +kernel)
    (le_trans (by decide +kernel) (Nat.mul_le_mul_left 44865605188952011 hbig))
theorem block5 {k z : ℕ} (hbig : 2365300100298933078067126427717491584618660050642269 ≤ X b) (hw : 14039527830079534284650780 * B b ≤ X b)
    (c : Covered b n 14039527830079534284650780 k z) :
    Covered b n 14039527830079534284650780 (k+5) (2*z+2676374721480772329+5*(11+2676376131579866929)) :=
  h.group (m := 5) c hw 5245723 2676376131579866929 2676374721480772329 (by decide +kernel) (by decide +kernel)
    (le_trans (by decide +kernel) (Nat.mul_le_mul_left 2676374721480772329 hbig))
theorem block6 {k z : ℕ} (hbig : 2365300100298933078067126427717491584618660050642269 ≤ X b) (hw : 14039527830079534284650780 * B b ≤ X b)
    (c : Covered b n 14039527830079534284650780 k z) :
    Covered b n 14039527830079534284650780 (k+6) (2*z+49643281024559600533+6*(11+49642792642717342270)) :=
  h.group (m := 6) c hw 282811 49642792642717342270 49643281024559600533 (by decide +kernel) (by decide +kernel)
    (le_trans (by decide +kernel) (Nat.mul_le_mul_left 49643281024559600533 hbig))
theorem block7 {k z : ℕ} (hbig : 2365300100298933078067126427717491584618660050642269 ≤ X b) (hw : 14039527830079534284650780 * B b ≤ X b)
    (c : Covered b n 14039527830079534284650780 k z) :
    Covered b n 14039527830079534284650780 (k+7) (2*z+443703839291357064908+7*(11+443699128692229766913)) :=
  h.group (m := 7) c hw 31642 443699128692229766913 443703839291357064908 (by decide +kernel) (by decide +kernel)
    (le_trans (by decide +kernel) (Nat.mul_le_mul_left 443703839291357064908 hbig))
theorem block8 {k z : ℕ} (hbig : 2365300100298933078067126427717491584618660050642269 ≤ X b) (hw : 14039527830079534284650780 * B b ≤ X b)
    (c : Covered b n 14039527830079534284650780 k z) :
    Covered b n 14039527830079534284650780 (k+8) (2*z+2437761175092507087282+8*(11+2437418026055474702197)) :=
  h.group (m := 8) c hw 5760 2437418026055474702197 2437761175092507087282 (by decide +kernel) (by decide +kernel)
    (le_trans (by decide +kernel) (Nat.mul_le_mul_left 2437761175092507087282 hbig))
theorem block9 {k z : ℕ} (hbig : 2365300100298933078067126427717491584618660050642269 ≤ X b) (hw : 14039527830079534284650780 * B b ≤ X b)
    (c : Covered b n 14039527830079534284650780 k z) :
    Covered b n 14039527830079534284650780 (k+9) (2*z+9516206024473018435805+9*(11+9524781431532926923101)) :=
  h.group (m := 9) c hw 1474 9524781431532926923101 9516206024473018435805 (by decide +kernel) (by decide +kernel)
    (le_trans (by decide +kernel) (Nat.mul_le_mul_left 9516206024473018435805 hbig))
theorem block10 {k z : ℕ} (hbig : 2365300100298933078067126427717491584618660050642269 ≤ X b) (hw : 14039527830079534284650780 * B b ≤ X b)
    (c : Covered b n 14039527830079534284650780 k z) :
    Covered b n 14039527830079534284650780 (k+10) (2*z+28831026961498401066208+10*(11+29067345403891375330540)) :=
  h.group (m := 10) c hw 483 29067345403891375330540 28831026961498401066208 (by decide +kernel) (by decide +kernel)
    (le_trans (by decide +kernel) (Nat.mul_le_mul_left 28831026961498401066208 hbig))
theorem block11 {k z : ℕ} (hbig : 2365300100298933078067126427717491584618660050642269 ≤ X b) (hw : 14039527830079534284650780 * B b ≤ X b)
    (c : Covered b n 14039527830079534284650780 k z) :
    Covered b n 14039527830079534284650780 (k+11) (2*z+74168592735806852399816+11*(11+73505381309316933427491)) :=
  h.group (m := 11) c hw 191 73505381309316933427491 74168592735806852399816 (by decide +kernel) (by decide +kernel)
    (le_trans (by decide +kernel) (Nat.mul_le_mul_left 74168592735806852399816 hbig))
end Tail
omit h in
theorem scale_tail (hbig : 2365300100298933078067126427717491584618660050642269 ≤ X b) :
    14039527830079534284650780 * B b ≤ X b := by
  have hs : B b * B b ≤ 11 * X b + 10 := Nat.sqrt_le _
  have ht : 14039527830079534284650780 * 14039527830079534284650780 * (11 * X b + 10) ≤ X b * X b := by
    nlinarith only [hbig, Nat.mul_le_mul_right (X b) hbig]
  have hu := (Nat.mul_le_mul_left (14039527830079534284650780*14039527830079534284650780) hs).trans ht
  nlinarith only [hu]

set_option maxHeartbeats 600000 in
theorem tail_count (hbig : 2365300100298933078067126427717491584618660050642269 ≤ X b)
    (hcomp : ¬ (X n).Prime) : 228 ≤ K b n := by
  let W : ℕ := 14039527830079534284650780
  have hw := scale_tail hbig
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
  have h27 : Covered b n W 27 4294967274 := h.single (k := 26) (z := 2147483626) h26 hw
  have h28 : Covered b n W 28 8589934570 := h.single (k := 27) (z := 4294967274) h27 hw
  have h30 : Covered b n W 30 27809066736 := Tail.block2 h (k := 28) (z := 8589934570) hbig hw h28
  have h32 : Covered b n W 32 66247331068 := Tail.block2 h (k := 30) (z := 27809066736) hbig hw h30
  have h34 : Covered b n W 34 143123859732 := Tail.block2 h (k := 32) (z := 66247331068) hbig hw h32
  have h36 : Covered b n W 36 296876917060 := Tail.block2 h (k := 34) (z := 143123859732) hbig hw h34
  have h38 : Covered b n W 38 604383031716 := Tail.block2 h (k := 36) (z := 296876917060) hbig hw h36
  have h40 : Covered b n W 40 1219395261028 := Tail.block2 h (k := 38) (z := 604383031716) hbig hw h38
  have h42 : Covered b n W 42 2449419719652 := Tail.block2 h (k := 40) (z := 1219395261028) hbig hw h40
  have h44 : Covered b n W 44 4909468636900 := Tail.block2 h (k := 42) (z := 2449419719652) hbig hw h42
  have h46 : Covered b n W 46 9829566471396 := Tail.block2 h (k := 44) (z := 4909468636900) hbig hw h44
  have h48 : Covered b n W 48 19669762140388 := Tail.block2 h (k := 46) (z := 9829566471396) hbig hw h46
  have h50 : Covered b n W 50 39350153478372 := Tail.block2 h (k := 48) (z := 19669762140388) hbig hw h48
  have h52 : Covered b n W 52 78710936154340 := Tail.block2 h (k := 50) (z := 39350153478372) hbig hw h50
  have h54 : Covered b n W 54 157432501506276 := Tail.block2 h (k := 52) (z := 78710936154340) hbig hw h52
  have h56 : Covered b n W 56 314875632210148 := Tail.block2 h (k := 54) (z := 157432501506276) hbig hw h54
  have h58 : Covered b n W 58 629761893617892 := Tail.block2 h (k := 56) (z := 314875632210148) hbig hw h56
  have h61 : Covered b n W 61 1649037865104848 := Tail.block3 h (k := 58) (z := 629761893617892) hbig hw h58
  have h64 : Covered b n W 64 3687589808078760 := Tail.block3 h (k := 61) (z := 1649037865104848) hbig hw h61
  have h67 : Covered b n W 67 7764693694026584 := Tail.block3 h (k := 64) (z := 3687589808078760) hbig hw h64
  have h70 : Covered b n W 70 15918901465922232 := Tail.block3 h (k := 67) (z := 7764693694026584) hbig hw h67
  have h73 : Covered b n W 73 32227317009713528 := Tail.block3 h (k := 70) (z := 15918901465922232) hbig hw h70
  have h76 : Covered b n W 76 64844148097296120 := Tail.block3 h (k := 73) (z := 32227317009713528) hbig hw h73
  have h79 : Covered b n W 79 130077810272461304 := Tail.block3 h (k := 76) (z := 64844148097296120) hbig hw h76
  have h82 : Covered b n W 82 260545134622791672 := Tail.block3 h (k := 79) (z := 130077810272461304) hbig hw h79
  have h85 : Covered b n W 85 521479783323452408 := Tail.block3 h (k := 82) (z := 260545134622791672) hbig hw h82
  have h88 : Covered b n W 88 1043349080724773880 := Tail.block3 h (k := 85) (z := 521479783323452408) hbig hw h85
  have h92 : Covered b n W 92 2311026188624065067 := Tail.block4 h (k := 88) (z := 1043349080724773880) hbig hw h88
  have h96 : Covered b n W 96 4846380404422647441 := Tail.block4 h (k := 92) (z := 2311026188624065067) hbig hw h92
  have h100 : Covered b n W 100 9917088836019812189 := Tail.block4 h (k := 96) (z := 4846380404422647441) hbig hw h96
  have h104 : Covered b n W 104 20058505699214141685 := Tail.block4 h (k := 100) (z := 9917088836019812189) hbig hw h100
  have h108 : Covered b n W 108 40341339425602800677 := Tail.block4 h (k := 104) (z := 20058505699214141685) hbig hw h104
  have h112 : Covered b n W 112 80907006878380118661 := Tail.block4 h (k := 108) (z := 40341339425602800677) hbig hw h108
  have h117 : Covered b n W 117 177872269136140344351 := Tail.block5 h (k := 112) (z := 80907006878380118661) hbig hw h112
  have h122 : Covered b n W 122 371802793651660795731 := Tail.block5 h (k := 117) (z := 177872269136140344351) hbig hw h117
  have h127 : Covered b n W 127 759663842682701698491 := Tail.block5 h (k := 122) (z := 371802793651660795731) hbig hw h122
  have h132 : Covered b n W 132 1535385940744783504011 := Tail.block5 h (k := 127) (z := 759663842682701698491) hbig hw h127
  have h138 : Covered b n W 138 3418271918370430662241 := Tail.block6 h (k := 132) (z := 1535385940744783504011) hbig hw h132
  have h144 : Covered b n W 144 7184043873621724978701 := Tail.block6 h (k := 138) (z := 3418271918370430662241) hbig hw h138
  have h150 : Covered b n W 150 14715587784124313611621 := Tail.block6 h (k := 144) (z := 7184043873621724978701) hbig hw h144
  have h157 : Covered b n W 157 32980773308385592656618 := Tail.block7 h (k := 150) (z := 14715587784124313611621) hbig hw h150
  have h164 : Covered b n W 164 69511144356908150746612 := Tail.block7 h (k := 157) (z := 32980773308385592656618) hbig hw h157
  have h171 : Covered b n W 171 142571886453953266926600 := Tail.block7 h (k := 164) (z := 69511144356908150746612) hbig hw h164
  have h179 : Covered b n W 179 307080878291442838558146 := Tail.block8 h (k := 171) (z := 142571886453953266926600) hbig hw h171
  have h187 : Covered b n W 187 636098861966421981821238 := Tail.block8 h (k := 179) (z := 307080878291442838558146) hbig hw h179
  have h196 : Covered b n W 196 1367436962841113324386289 := Tail.block9 h (k := 187) (z := 636098861966421981821238) hbig hw h187
  have h206 : Covered b n W 206 3054378406682638803144296 := Tail.block10 h (k := 196) (z := 1367436962841113324386289) hbig hw h196
  have h216 : Covered b n W 216 6428261294365689760660310 := Tail.block10 h (k := 206) (z := 3054378406682638803144296) hbig hw h206
  have h227 : Covered b n W 227 13739250375869672641422958 := Tail.block11 h (k := 216) (z := 6428261294365689760660310) hbig hw h216
  clear * - h hbig hw hcomp h227 W
  have hc : ¬ (C n).Prime := by simpa [C, h.stop] using hcomp
  by_contra! hs
  have he := h.pre_bound h227 hw h.lt le_rfl hc (by omega)
  have hl : X b ≤ H n := by
    have := h.lt
    rw [H, h.stop]
    unfold X
    omega
  have hup := Nat.mul_le_mul_left W hl
  have hlt := Nat.mul_lt_mul_of_pos_right (show 13739250375869672641422958+11 < W by decide +kernel)
    (show 0 < X b by omega)
  exact (not_le_of_gt hlt) (hup.trans he)
end Cycle
end ZeroSpacing
namespace Verify
theorem p521 : Nat.Prime 521 := luc 521 3 [2, 2, 2, 5, 13] ⟨p2, p2, p2, p5, p13, trivial⟩ (by decide +kernel)
theorem p733 : Nat.Prime 733 := luc 733 6 [2, 2, 3, 61] ⟨p2, p2, p3, p61, trivial⟩ (by decide +kernel)
theorem p751 : Nat.Prime 751 := luc 751 3 [2, 3, 5, 5, 5] ⟨p2, p3, p5, p5, p5, trivial⟩ (by decide +kernel)
theorem p757 : Nat.Prime 757 := luc 757 2 [2, 2, 3, 3, 3, 7] ⟨p2, p2, p3, p3, p3, p7, trivial⟩ (by decide +kernel)
theorem p773 : Nat.Prime 773 := luc 773 2 [2, 2, 193] ⟨p2, p2, p193, trivial⟩ (by decide +kernel)
theorem p829 : Nat.Prime 829 := luc 829 2 [2, 2, 3, 3, 23] ⟨p2, p2, p3, p3, p23, trivial⟩ (by decide +kernel)
theorem p857 : Nat.Prime 857 := luc 857 3 [2, 2, 2, 107] ⟨p2, p2, p2, p107, trivial⟩ (by decide +kernel)
theorem p881 : Nat.Prime 881 := luc 881 3 [2, 2, 2, 2, 5, 11] ⟨p2, p2, p2, p2, p5, p11, trivial⟩ (by decide +kernel)
theorem p887 : Nat.Prime 887 := luc 887 5 [2, 443] ⟨p2, p443, trivial⟩ (by decide +kernel)
theorem p907 : Nat.Prime 907 := luc 907 2 [2, 3, 151] ⟨p2, p3, p151, trivial⟩ (by decide +kernel)
theorem p911 : Nat.Prime 911 := luc 911 17 [2, 5, 7, 13] ⟨p2, p5, p7, p13, trivial⟩ (by decide +kernel)
theorem p941 : Nat.Prime 941 := luc 941 2 [2, 2, 5, 47] ⟨p2, p2, p5, p47, trivial⟩ (by decide +kernel)
theorem p947 : Nat.Prime 947 := luc 947 2 [2, 11, 43] ⟨p2, p11, p43, trivial⟩ (by decide +kernel)
theorem p983 : Nat.Prime 983 := luc 983 5 [2, 491] ⟨p2, p491, trivial⟩ (by decide +kernel)
theorem p991 : Nat.Prime 991 := luc 991 6 [2, 3, 3, 5, 11] ⟨p2, p3, p3, p5, p11, trivial⟩ (by decide +kernel)
theorem p1021 : Nat.Prime 1021 := luc 1021 10 [2, 2, 3, 5, 17] ⟨p2, p2, p3, p5, p17, trivial⟩ (by decide +kernel)
theorem p1031 : Nat.Prime 1031 := luc 1031 14 [2, 5, 103] ⟨p2, p5, p103, trivial⟩ (by decide +kernel)
theorem p1049 : Nat.Prime 1049 := luc 1049 3 [2, 2, 2, 131] ⟨p2, p2, p2, p131, trivial⟩ (by decide +kernel)
theorem p1069 : Nat.Prime 1069 := luc 1069 6 [2, 2, 3, 89] ⟨p2, p2, p3, p89, trivial⟩ (by decide +kernel)
theorem p1103 : Nat.Prime 1103 := luc 1103 5 [2, 19, 29] ⟨p2, p19, p29, trivial⟩ (by decide +kernel)
theorem p1163 : Nat.Prime 1163 := luc 1163 5 [2, 7, 83] ⟨p2, p7, p83, trivial⟩ (by decide +kernel)
theorem p1181 : Nat.Prime 1181 := luc 1181 7 [2, 2, 5, 59] ⟨p2, p2, p5, p59, trivial⟩ (by decide +kernel)
theorem p1213 : Nat.Prime 1213 := luc 1213 2 [2, 2, 3, 101] ⟨p2, p2, p3, p101, trivial⟩ (by decide +kernel)
theorem p1223 : Nat.Prime 1223 := luc 1223 5 [2, 13, 47] ⟨p2, p13, p47, trivial⟩ (by decide +kernel)
theorem p1237 : Nat.Prime 1237 := luc 1237 2 [2, 2, 3, 103] ⟨p2, p2, p3, p103, trivial⟩ (by decide +kernel)
theorem p1259 : Nat.Prime 1259 := luc 1259 2 [2, 17, 37] ⟨p2, p17, p37, trivial⟩ (by decide +kernel)
theorem p1277 : Nat.Prime 1277 := luc 1277 2 [2, 2, 11, 29] ⟨p2, p2, p11, p29, trivial⟩ (by decide +kernel)
theorem p1279 : Nat.Prime 1279 := luc 1279 3 [2, 3, 3, 71] ⟨p2, p3, p3, p71, trivial⟩ (by decide +kernel)
theorem p1291 : Nat.Prime 1291 := luc 1291 2 [2, 3, 5, 43] ⟨p2, p3, p5, p43, trivial⟩ (by decide +kernel)
theorem p1321 : Nat.Prime 1321 := luc 1321 13 [2, 2, 2, 3, 5, 11] ⟨p2, p2, p2, p3, p5, p11, trivial⟩ (by decide +kernel)
theorem p1361 : Nat.Prime 1361 := luc 1361 3 [2, 2, 2, 2, 5, 17] ⟨p2, p2, p2, p2, p5, p17, trivial⟩ (by decide +kernel)
theorem p1373 : Nat.Prime 1373 := luc 1373 2 [2, 2, 7, 7, 7] ⟨p2, p2, p7, p7, p7, trivial⟩ (by decide +kernel)
theorem p1399 : Nat.Prime 1399 := luc 1399 13 [2, 3, 233] ⟨p2, p3, p233, trivial⟩ (by decide +kernel)
theorem p1451 : Nat.Prime 1451 := luc 1451 2 [2, 5, 5, 29] ⟨p2, p5, p5, p29, trivial⟩ (by decide +kernel)
theorem p1459 : Nat.Prime 1459 := luc 1459 3 [2, 3, 3, 3, 3, 3, 3] ⟨p2, p3, p3, p3, p3, p3, p3, trivial⟩ (by decide +kernel)
theorem p1471 : Nat.Prime 1471 := luc 1471 6 [2, 3, 5, 7, 7] ⟨p2, p3, p5, p7, p7, trivial⟩ (by decide +kernel)
theorem p1481 : Nat.Prime 1481 := luc 1481 3 [2, 2, 2, 5, 37] ⟨p2, p2, p2, p5, p37, trivial⟩ (by decide +kernel)
theorem p1483 : Nat.Prime 1483 := luc 1483 2 [2, 3, 13, 19] ⟨p2, p3, p13, p19, trivial⟩ (by decide +kernel)
theorem p1487 : Nat.Prime 1487 := luc 1487 5 [2, 743] ⟨p2, p743, trivial⟩ (by decide +kernel)
theorem p1493 : Nat.Prime 1493 := luc 1493 2 [2, 2, 373] ⟨p2, p2, p373, trivial⟩ (by decide +kernel)
theorem p1511 : Nat.Prime 1511 := luc 1511 11 [2, 5, 151] ⟨p2, p5, p151, trivial⟩ (by decide +kernel)
theorem p1531 : Nat.Prime 1531 := luc 1531 2 [2, 3, 3, 5, 17] ⟨p2, p3, p3, p5, p17, trivial⟩ (by decide +kernel)
theorem p1543 : Nat.Prime 1543 := luc 1543 5 [2, 3, 257] ⟨p2, p3, p257, trivial⟩ (by decide +kernel)
theorem p1549 : Nat.Prime 1549 := luc 1549 2 [2, 2, 3, 3, 43] ⟨p2, p2, p3, p3, p43, trivial⟩ (by decide +kernel)
theorem p1571 : Nat.Prime 1571 := luc 1571 2 [2, 5, 157] ⟨p2, p5, p157, trivial⟩ (by decide +kernel)
theorem p1579 : Nat.Prime 1579 := luc 1579 3 [2, 3, 263] ⟨p2, p3, p263, trivial⟩ (by decide +kernel)
theorem p1601 : Nat.Prime 1601 := luc 1601 3 [2, 2, 2, 2, 2, 2, 5, 5] ⟨p2, p2, p2, p2, p2, p2, p5, p5, trivial⟩ (by decide +kernel)
theorem p1657 : Nat.Prime 1657 := luc 1657 11 [2, 2, 2, 3, 3, 23] ⟨p2, p2, p2, p3, p3, p23, trivial⟩ (by decide +kernel)
theorem p1663 : Nat.Prime 1663 := luc 1663 3 [2, 3, 277] ⟨p2, p3, p277, trivial⟩ (by decide +kernel)
theorem p1693 : Nat.Prime 1693 := luc 1693 2 [2, 2, 3, 3, 47] ⟨p2, p2, p3, p3, p47, trivial⟩ (by decide +kernel)
theorem p1747 : Nat.Prime 1747 := luc 1747 2 [2, 3, 3, 97] ⟨p2, p3, p3, p97, trivial⟩ (by decide +kernel)
theorem p1783 : Nat.Prime 1783 := luc 1783 10 [2, 3, 3, 3, 3, 11] ⟨p2, p3, p3, p3, p3, p11, trivial⟩ (by decide +kernel)
theorem p1811 : Nat.Prime 1811 := luc 1811 6 [2, 5, 181] ⟨p2, p5, p181, trivial⟩ (by decide +kernel)
theorem p1823 : Nat.Prime 1823 := luc 1823 5 [2, 911] ⟨p2, p911, trivial⟩ (by decide +kernel)
theorem p1867 : Nat.Prime 1867 := luc 1867 2 [2, 3, 311] ⟨p2, p3, p311, trivial⟩ (by decide +kernel)
theorem p1873 : Nat.Prime 1873 := luc 1873 10 [2, 2, 2, 2, 3, 3, 13] ⟨p2, p2, p2, p2, p3, p3, p13, trivial⟩ (by decide +kernel)
theorem p1933 : Nat.Prime 1933 := luc 1933 5 [2, 2, 3, 7, 23] ⟨p2, p2, p3, p7, p23, trivial⟩ (by decide +kernel)
theorem p1951 : Nat.Prime 1951 := luc 1951 3 [2, 3, 5, 5, 13] ⟨p2, p3, p5, p5, p13, trivial⟩ (by decide +kernel)
theorem p1993 : Nat.Prime 1993 := luc 1993 5 [2, 2, 2, 3, 83] ⟨p2, p2, p2, p3, p83, trivial⟩ (by decide +kernel)
theorem p1999 : Nat.Prime 1999 := luc 1999 3 [2, 3, 3, 3, 37] ⟨p2, p3, p3, p3, p37, trivial⟩ (by decide +kernel)
theorem p2003 : Nat.Prime 2003 := luc 2003 5 [2, 7, 11, 13] ⟨p2, p7, p11, p13, trivial⟩ (by decide +kernel)
theorem p2053 : Nat.Prime 2053 := luc 2053 2 [2, 2, 3, 3, 3, 19] ⟨p2, p2, p3, p3, p3, p19, trivial⟩ (by decide +kernel)
theorem p2063 : Nat.Prime 2063 := luc 2063 5 [2, 1031] ⟨p2, p1031, trivial⟩ (by decide +kernel)
theorem p2081 : Nat.Prime 2081 := luc 2081 3 [2, 2, 2, 2, 2, 5, 13] ⟨p2, p2, p2, p2, p2, p5, p13, trivial⟩ (by decide +kernel)
theorem p2083 : Nat.Prime 2083 := luc 2083 2 [2, 3, 347] ⟨p2, p3, p347, trivial⟩ (by decide +kernel)
theorem p2111 : Nat.Prime 2111 := luc 2111 7 [2, 5, 211] ⟨p2, p5, p211, trivial⟩ (by decide +kernel)
theorem p2129 : Nat.Prime 2129 := luc 2129 3 [2, 2, 2, 2, 7, 19] ⟨p2, p2, p2, p2, p7, p19, trivial⟩ (by decide +kernel)
theorem p2131 : Nat.Prime 2131 := luc 2131 2 [2, 3, 5, 71] ⟨p2, p3, p5, p71, trivial⟩ (by decide +kernel)
theorem p2179 : Nat.Prime 2179 := luc 2179 7 [2, 3, 3, 11, 11] ⟨p2, p3, p3, p11, p11, trivial⟩ (by decide +kernel)
theorem p2203 : Nat.Prime 2203 := luc 2203 5 [2, 3, 367] ⟨p2, p3, p367, trivial⟩ (by decide +kernel)
theorem p2207 : Nat.Prime 2207 := luc 2207 5 [2, 1103] ⟨p2, p1103, trivial⟩ (by decide +kernel)
theorem p2237 : Nat.Prime 2237 := luc 2237 2 [2, 2, 13, 43] ⟨p2, p2, p13, p43, trivial⟩ (by decide +kernel)
theorem p2269 : Nat.Prime 2269 := luc 2269 2 [2, 2, 3, 3, 3, 3, 7] ⟨p2, p2, p3, p3, p3, p3, p7, trivial⟩ (by decide +kernel)
theorem p2371 : Nat.Prime 2371 := luc 2371 2 [2, 3, 5, 79] ⟨p2, p3, p5, p79, trivial⟩ (by decide +kernel)
theorem p2393 : Nat.Prime 2393 := luc 2393 3 [2, 2, 2, 13, 23] ⟨p2, p2, p2, p13, p23, trivial⟩ (by decide +kernel)
theorem p2399 : Nat.Prime 2399 := luc 2399 11 [2, 11, 109] ⟨p2, p11, p109, trivial⟩ (by decide +kernel)
theorem p2437 : Nat.Prime 2437 := luc 2437 2 [2, 2, 3, 7, 29] ⟨p2, p2, p3, p7, p29, trivial⟩ (by decide +kernel)
theorem p2441 : Nat.Prime 2441 := luc 2441 6 [2, 2, 2, 5, 61] ⟨p2, p2, p2, p5, p61, trivial⟩ (by decide +kernel)
theorem p2447 : Nat.Prime 2447 := luc 2447 5 [2, 1223] ⟨p2, p1223, trivial⟩ (by decide +kernel)
theorem p2473 : Nat.Prime 2473 := luc 2473 5 [2, 2, 2, 3, 103] ⟨p2, p2, p2, p3, p103, trivial⟩ (by decide +kernel)
theorem p2543 : Nat.Prime 2543 := luc 2543 5 [2, 31, 41] ⟨p2, p31, p41, trivial⟩ (by decide +kernel)
theorem p2551 : Nat.Prime 2551 := luc 2551 6 [2, 3, 5, 5, 17] ⟨p2, p3, p5, p5, p17, trivial⟩ (by decide +kernel)
theorem p2617 : Nat.Prime 2617 := luc 2617 5 [2, 2, 2, 3, 109] ⟨p2, p2, p2, p3, p109, trivial⟩ (by decide +kernel)
theorem p2659 : Nat.Prime 2659 := luc 2659 2 [2, 3, 443] ⟨p2, p3, p443, trivial⟩ (by decide +kernel)
theorem p2663 : Nat.Prime 2663 := luc 2663 5 [2, 11, 11, 11] ⟨p2, p11, p11, p11, trivial⟩ (by decide +kernel)
theorem p2693 : Nat.Prime 2693 := luc 2693 2 [2, 2, 673] ⟨p2, p2, p673, trivial⟩ (by decide +kernel)
theorem p2699 : Nat.Prime 2699 := luc 2699 2 [2, 19, 71] ⟨p2, p19, p71, trivial⟩ (by decide +kernel)
theorem p2741 : Nat.Prime 2741 := luc 2741 2 [2, 2, 5, 137] ⟨p2, p2, p5, p137, trivial⟩ (by decide +kernel)
theorem p2753 : Nat.Prime 2753 := luc 2753 3 [2, 2, 2, 2, 2, 2, 43] ⟨p2, p2, p2, p2, p2, p2, p43, trivial⟩ (by decide +kernel)
theorem p2767 : Nat.Prime 2767 := luc 2767 3 [2, 3, 461] ⟨p2, p3, p461, trivial⟩ (by decide +kernel)
theorem p2879 : Nat.Prime 2879 := luc 2879 7 [2, 1439] ⟨p2, p1439, trivial⟩ (by decide +kernel)
theorem p2887 : Nat.Prime 2887 := luc 2887 5 [2, 3, 13, 37] ⟨p2, p3, p13, p37, trivial⟩ (by decide +kernel)
theorem p2909 : Nat.Prime 2909 := luc 2909 2 [2, 2, 727] ⟨p2, p2, p727, trivial⟩ (by decide +kernel)
theorem p2917 : Nat.Prime 2917 := luc 2917 5 [2, 2, 3, 3, 3, 3, 3, 3] ⟨p2, p2, p3, p3, p3, p3, p3, p3, trivial⟩ (by decide +kernel)
theorem p2939 : Nat.Prime 2939 := luc 2939 2 [2, 13, 113] ⟨p2, p13, p113, trivial⟩ (by decide +kernel)
theorem p2963 : Nat.Prime 2963 := luc 2963 2 [2, 1481] ⟨p2, p1481, trivial⟩ (by decide +kernel)
theorem p3023 : Nat.Prime 3023 := luc 3023 5 [2, 1511] ⟨p2, p1511, trivial⟩ (by decide +kernel)
theorem p3041 : Nat.Prime 3041 := luc 3041 3 [2, 2, 2, 2, 2, 5, 19] ⟨p2, p2, p2, p2, p2, p5, p19, trivial⟩ (by decide +kernel)
theorem p3121 : Nat.Prime 3121 := luc 3121 7 [2, 2, 2, 2, 3, 5, 13] ⟨p2, p2, p2, p2, p3, p5, p13, trivial⟩ (by decide +kernel)
theorem p3169 : Nat.Prime 3169 := luc 3169 7 [2, 2, 2, 2, 2, 3, 3, 11] ⟨p2, p2, p2, p2, p2, p3, p3, p11, trivial⟩ (by decide +kernel)
theorem p3181 : Nat.Prime 3181 := luc 3181 7 [2, 2, 3, 5, 53] ⟨p2, p2, p3, p5, p53, trivial⟩ (by decide +kernel)
theorem p3203 : Nat.Prime 3203 := luc 3203 2 [2, 1601] ⟨p2, p1601, trivial⟩ (by decide +kernel)
theorem p3229 : Nat.Prime 3229 := luc 3229 6 [2, 2, 3, 269] ⟨p2, p2, p3, p269, trivial⟩ (by decide +kernel)
theorem p3299 : Nat.Prime 3299 := luc 3299 2 [2, 17, 97] ⟨p2, p17, p97, trivial⟩ (by decide +kernel)
theorem p3329 : Nat.Prime 3329 := luc 3329 3 [2, 2, 2, 2, 2, 2, 2, 2, 13] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p13, trivial⟩ (by decide +kernel)
theorem p3331 : Nat.Prime 3331 := luc 3331 3 [2, 3, 3, 5, 37] ⟨p2, p3, p3, p5, p37, trivial⟩ (by decide +kernel)
theorem p3359 : Nat.Prime 3359 := luc 3359 11 [2, 23, 73] ⟨p2, p23, p73, trivial⟩ (by decide +kernel)
theorem p3361 : Nat.Prime 3361 := luc 3361 22 [2, 2, 2, 2, 2, 3, 5, 7] ⟨p2, p2, p2, p2, p2, p3, p5, p7, trivial⟩ (by decide +kernel)
theorem p3389 : Nat.Prime 3389 := luc 3389 3 [2, 2, 7, 11, 11] ⟨p2, p2, p7, p11, p11, trivial⟩ (by decide +kernel)
theorem p3433 : Nat.Prime 3433 := luc 3433 5 [2, 2, 2, 3, 11, 13] ⟨p2, p2, p2, p3, p11, p13, trivial⟩ (by decide +kernel)
theorem p3469 : Nat.Prime 3469 := luc 3469 2 [2, 2, 3, 17, 17] ⟨p2, p2, p3, p17, p17, trivial⟩ (by decide +kernel)
theorem p3517 : Nat.Prime 3517 := luc 3517 2 [2, 2, 3, 293] ⟨p2, p2, p3, p293, trivial⟩ (by decide +kernel)
theorem p3613 : Nat.Prime 3613 := luc 3613 2 [2, 2, 3, 7, 43] ⟨p2, p2, p3, p7, p43, trivial⟩ (by decide +kernel)
theorem p3643 : Nat.Prime 3643 := luc 3643 2 [2, 3, 607] ⟨p2, p3, p607, trivial⟩ (by decide +kernel)
theorem p3677 : Nat.Prime 3677 := luc 3677 2 [2, 2, 919] ⟨p2, p2, p919, trivial⟩ (by decide +kernel)
theorem p3701 : Nat.Prime 3701 := luc 3701 2 [2, 2, 5, 5, 37] ⟨p2, p2, p5, p5, p37, trivial⟩ (by decide +kernel)
theorem p3733 : Nat.Prime 3733 := luc 3733 2 [2, 2, 3, 311] ⟨p2, p2, p3, p311, trivial⟩ (by decide +kernel)
theorem p3761 : Nat.Prime 3761 := luc 3761 3 [2, 2, 2, 2, 5, 47] ⟨p2, p2, p2, p2, p5, p47, trivial⟩ (by decide +kernel)
theorem p3779 : Nat.Prime 3779 := luc 3779 2 [2, 1889] ⟨p2, p1889, trivial⟩ (by decide +kernel)
theorem p3833 : Nat.Prime 3833 := luc 3833 3 [2, 2, 2, 479] ⟨p2, p2, p2, p479, trivial⟩ (by decide +kernel)
theorem p3847 : Nat.Prime 3847 := luc 3847 5 [2, 3, 641] ⟨p2, p3, p641, trivial⟩ (by decide +kernel)
theorem p3851 : Nat.Prime 3851 := luc 3851 2 [2, 5, 5, 7, 11] ⟨p2, p5, p5, p7, p11, trivial⟩ (by decide +kernel)
theorem p3907 : Nat.Prime 3907 := luc 3907 2 [2, 3, 3, 7, 31] ⟨p2, p3, p3, p7, p31, trivial⟩ (by decide +kernel)
theorem p4007 : Nat.Prime 4007 := luc 4007 5 [2, 2003] ⟨p2, p2003, trivial⟩ (by decide +kernel)
theorem p4021 : Nat.Prime 4021 := luc 4021 2 [2, 2, 3, 5, 67] ⟨p2, p2, p3, p5, p67, trivial⟩ (by decide +kernel)
theorem p4079 : Nat.Prime 4079 := luc 4079 11 [2, 2039] ⟨p2, p2039, trivial⟩ (by decide +kernel)
theorem p4133 : Nat.Prime 4133 := luc 4133 2 [2, 2, 1033] ⟨p2, p2, p1033, trivial⟩ (by decide +kernel)
theorem p4231 : Nat.Prime 4231 := luc 4231 3 [2, 3, 3, 5, 47] ⟨p2, p3, p3, p5, p47, trivial⟩ (by decide +kernel)
theorem p4253 : Nat.Prime 4253 := luc 4253 2 [2, 2, 1063] ⟨p2, p2, p1063, trivial⟩ (by decide +kernel)
theorem p4441 : Nat.Prime 4441 := luc 4441 21 [2, 2, 2, 3, 5, 37] ⟨p2, p2, p2, p3, p5, p37, trivial⟩ (by decide +kernel)
theorem p4523 : Nat.Prime 4523 := luc 4523 5 [2, 7, 17, 19] ⟨p2, p7, p17, p19, trivial⟩ (by decide +kernel)
theorem p4583 : Nat.Prime 4583 := luc 4583 5 [2, 29, 79] ⟨p2, p29, p79, trivial⟩ (by decide +kernel)
theorem p4591 : Nat.Prime 4591 := luc 4591 11 [2, 3, 3, 3, 5, 17] ⟨p2, p3, p3, p3, p5, p17, trivial⟩ (by decide +kernel)
theorem p4603 : Nat.Prime 4603 := luc 4603 2 [2, 3, 13, 59] ⟨p2, p3, p13, p59, trivial⟩ (by decide +kernel)
theorem p4721 : Nat.Prime 4721 := luc 4721 6 [2, 2, 2, 2, 5, 59] ⟨p2, p2, p2, p2, p5, p59, trivial⟩ (by decide +kernel)
theorem p4729 : Nat.Prime 4729 := luc 4729 17 [2, 2, 2, 3, 197] ⟨p2, p2, p2, p3, p197, trivial⟩ (by decide +kernel)
theorem p4789 : Nat.Prime 4789 := luc 4789 2 [2, 2, 3, 3, 7, 19] ⟨p2, p2, p3, p3, p7, p19, trivial⟩ (by decide +kernel)
theorem p4861 : Nat.Prime 4861 := luc 4861 11 [2, 2, 3, 3, 3, 3, 3, 5] ⟨p2, p2, p3, p3, p3, p3, p3, p5, trivial⟩ (by decide +kernel)
theorem p4951 : Nat.Prime 4951 := luc 4951 6 [2, 3, 3, 5, 5, 11] ⟨p2, p3, p3, p5, p5, p11, trivial⟩ (by decide +kernel)
theorem p5077 : Nat.Prime 5077 := luc 5077 2 [2, 2, 3, 3, 3, 47] ⟨p2, p2, p3, p3, p3, p47, trivial⟩ (by decide +kernel)
theorem p5081 : Nat.Prime 5081 := luc 5081 3 [2, 2, 2, 5, 127] ⟨p2, p2, p2, p5, p127, trivial⟩ (by decide +kernel)
theorem p5099 : Nat.Prime 5099 := luc 5099 2 [2, 2549] ⟨p2, p2549, trivial⟩ (by decide +kernel)
theorem p5167 : Nat.Prime 5167 := luc 5167 6 [2, 3, 3, 7, 41] ⟨p2, p3, p3, p7, p41, trivial⟩ (by decide +kernel)
theorem p5209 : Nat.Prime 5209 := luc 5209 17 [2, 2, 2, 3, 7, 31] ⟨p2, p2, p2, p3, p7, p31, trivial⟩ (by decide +kernel)
theorem p5233 : Nat.Prime 5233 := luc 5233 10 [2, 2, 2, 2, 3, 109] ⟨p2, p2, p2, p2, p3, p109, trivial⟩ (by decide +kernel)
theorem p5261 : Nat.Prime 5261 := luc 5261 2 [2, 2, 5, 263] ⟨p2, p2, p5, p263, trivial⟩ (by decide +kernel)
theorem p5381 : Nat.Prime 5381 := luc 5381 3 [2, 2, 5, 269] ⟨p2, p2, p5, p269, trivial⟩ (by decide +kernel)
theorem p5399 : Nat.Prime 5399 := luc 5399 7 [2, 2699] ⟨p2, p2699, trivial⟩ (by decide +kernel)
theorem p5449 : Nat.Prime 5449 := luc 5449 7 [2, 2, 2, 3, 227] ⟨p2, p2, p2, p3, p227, trivial⟩ (by decide +kernel)
theorem p5477 : Nat.Prime 5477 := luc 5477 2 [2, 2, 37, 37] ⟨p2, p2, p37, p37, trivial⟩ (by decide +kernel)
theorem p5501 : Nat.Prime 5501 := luc 5501 2 [2, 2, 5, 5, 5, 11] ⟨p2, p2, p5, p5, p5, p11, trivial⟩ (by decide +kernel)
theorem p5519 : Nat.Prime 5519 := luc 5519 13 [2, 31, 89] ⟨p2, p31, p89, trivial⟩ (by decide +kernel)
theorem p5521 : Nat.Prime 5521 := luc 5521 11 [2, 2, 2, 2, 3, 5, 23] ⟨p2, p2, p2, p2, p3, p5, p23, trivial⟩ (by decide +kernel)
theorem p5527 : Nat.Prime 5527 := luc 5527 5 [2, 3, 3, 307] ⟨p2, p3, p3, p307, trivial⟩ (by decide +kernel)
theorem p5531 : Nat.Prime 5531 := luc 5531 10 [2, 5, 7, 79] ⟨p2, p5, p7, p79, trivial⟩ (by decide +kernel)
theorem p5569 : Nat.Prime 5569 := luc 5569 13 [2, 2, 2, 2, 2, 2, 3, 29] ⟨p2, p2, p2, p2, p2, p2, p3, p29, trivial⟩ (by decide +kernel)
theorem p5641 : Nat.Prime 5641 := luc 5641 14 [2, 2, 2, 3, 5, 47] ⟨p2, p2, p2, p3, p5, p47, trivial⟩ (by decide +kernel)
theorem p5651 : Nat.Prime 5651 := luc 5651 2 [2, 5, 5, 113] ⟨p2, p5, p5, p113, trivial⟩ (by decide +kernel)
theorem p5669 : Nat.Prime 5669 := luc 5669 3 [2, 2, 13, 109] ⟨p2, p2, p13, p109, trivial⟩ (by decide +kernel)
theorem p5779 : Nat.Prime 5779 := luc 5779 2 [2, 3, 3, 3, 107] ⟨p2, p3, p3, p3, p107, trivial⟩ (by decide +kernel)
theorem p5927 : Nat.Prime 5927 := luc 5927 5 [2, 2963] ⟨p2, p2963, trivial⟩ (by decide +kernel)
theorem p6067 : Nat.Prime 6067 := luc 6067 2 [2, 3, 3, 337] ⟨p2, p3, p3, p337, trivial⟩ (by decide +kernel)
theorem p6073 : Nat.Prime 6073 := luc 6073 10 [2, 2, 2, 3, 11, 23] ⟨p2, p2, p2, p3, p11, p23, trivial⟩ (by decide +kernel)
theorem p6079 : Nat.Prime 6079 := luc 6079 17 [2, 3, 1013] ⟨p2, p3, p1013, trivial⟩ (by decide +kernel)
theorem p6143 : Nat.Prime 6143 := luc 6143 5 [2, 37, 83] ⟨p2, p37, p83, trivial⟩ (by decide +kernel)
theorem p6217 : Nat.Prime 6217 := luc 6217 5 [2, 2, 2, 3, 7, 37] ⟨p2, p2, p2, p3, p7, p37, trivial⟩ (by decide +kernel)
theorem p6299 : Nat.Prime 6299 := luc 6299 2 [2, 47, 67] ⟨p2, p47, p67, trivial⟩ (by decide +kernel)
theorem p6317 : Nat.Prime 6317 := luc 6317 2 [2, 2, 1579] ⟨p2, p2, p1579, trivial⟩ (by decide +kernel)
theorem p6323 : Nat.Prime 6323 := luc 6323 2 [2, 29, 109] ⟨p2, p29, p109, trivial⟩ (by decide +kernel)
theorem p6329 : Nat.Prime 6329 := luc 6329 3 [2, 2, 2, 7, 113] ⟨p2, p2, p2, p7, p113, trivial⟩ (by decide +kernel)
theorem p6359 : Nat.Prime 6359 := luc 6359 13 [2, 11, 17, 17] ⟨p2, p11, p17, p17, trivial⟩ (by decide +kernel)
theorem p6571 : Nat.Prime 6571 := luc 6571 3 [2, 3, 3, 5, 73] ⟨p2, p3, p3, p5, p73, trivial⟩ (by decide +kernel)
theorem p6581 : Nat.Prime 6581 := luc 6581 14 [2, 2, 5, 7, 47] ⟨p2, p2, p5, p7, p47, trivial⟩ (by decide +kernel)
theorem p6709 : Nat.Prime 6709 := luc 6709 2 [2, 2, 3, 13, 43] ⟨p2, p2, p3, p13, p43, trivial⟩ (by decide +kernel)
theorem p6719 : Nat.Prime 6719 := luc 6719 11 [2, 3359] ⟨p2, p3359, trivial⟩ (by decide +kernel)
theorem p6779 : Nat.Prime 6779 := luc 6779 2 [2, 3389] ⟨p2, p3389, trivial⟩ (by decide +kernel)
theorem p6857 : Nat.Prime 6857 := luc 6857 3 [2, 2, 2, 857] ⟨p2, p2, p2, p857, trivial⟩ (by decide +kernel)
theorem p6947 : Nat.Prime 6947 := luc 6947 2 [2, 23, 151] ⟨p2, p23, p151, trivial⟩ (by decide +kernel)
theorem p7013 : Nat.Prime 7013 := luc 7013 2 [2, 2, 1753] ⟨p2, p2, p1753, trivial⟩ (by decide +kernel)
theorem p7069 : Nat.Prime 7069 := luc 7069 2 [2, 2, 3, 19, 31] ⟨p2, p2, p3, p19, p31, trivial⟩ (by decide +kernel)
theorem p7121 : Nat.Prime 7121 := luc 7121 3 [2, 2, 2, 2, 5, 89] ⟨p2, p2, p2, p2, p5, p89, trivial⟩ (by decide +kernel)
theorem p7177 : Nat.Prime 7177 := luc 7177 10 [2, 2, 2, 3, 13, 23] ⟨p2, p2, p2, p3, p13, p23, trivial⟩ (by decide +kernel)
theorem p7193 : Nat.Prime 7193 := luc 7193 3 [2, 2, 2, 29, 31] ⟨p2, p2, p2, p29, p31, trivial⟩ (by decide +kernel)
theorem p7207 : Nat.Prime 7207 := luc 7207 3 [2, 3, 1201] ⟨p2, p3, p1201, trivial⟩ (by decide +kernel)
theorem p7237 : Nat.Prime 7237 := luc 7237 2 [2, 2, 3, 3, 3, 67] ⟨p2, p2, p3, p3, p3, p67, trivial⟩ (by decide +kernel)
theorem p7369 : Nat.Prime 7369 := luc 7369 7 [2, 2, 2, 3, 307] ⟨p2, p2, p2, p3, p307, trivial⟩ (by decide +kernel)
theorem p7393 : Nat.Prime 7393 := luc 7393 5 [2, 2, 2, 2, 2, 3, 7, 11] ⟨p2, p2, p2, p2, p2, p3, p7, p11, trivial⟩ (by decide +kernel)
theorem p7523 : Nat.Prime 7523 := luc 7523 2 [2, 3761] ⟨p2, p3761, trivial⟩ (by decide +kernel)
theorem p7559 : Nat.Prime 7559 := luc 7559 13 [2, 3779] ⟨p2, p3779, trivial⟩ (by decide +kernel)
theorem p7669 : Nat.Prime 7669 := luc 7669 2 [2, 2, 3, 3, 3, 71] ⟨p2, p2, p3, p3, p3, p71, trivial⟩ (by decide +kernel)
theorem p7741 : Nat.Prime 7741 := luc 7741 7 [2, 2, 3, 3, 5, 43] ⟨p2, p2, p3, p3, p5, p43, trivial⟩ (by decide +kernel)
theorem p7789 : Nat.Prime 7789 := luc 7789 2 [2, 2, 3, 11, 59] ⟨p2, p2, p3, p11, p59, trivial⟩ (by decide +kernel)
theorem p7867 : Nat.Prime 7867 := luc 7867 3 [2, 3, 3, 19, 23] ⟨p2, p3, p3, p19, p23, trivial⟩ (by decide +kernel)
theorem p7879 : Nat.Prime 7879 := luc 7879 3 [2, 3, 13, 101] ⟨p2, p3, p13, p101, trivial⟩ (by decide +kernel)
theorem p7883 : Nat.Prime 7883 := luc 7883 2 [2, 7, 563] ⟨p2, p7, p563, trivial⟩ (by decide +kernel)
theorem p7951 : Nat.Prime 7951 := luc 7951 6 [2, 3, 5, 5, 53] ⟨p2, p3, p5, p5, p53, trivial⟩ (by decide +kernel)
theorem p8111 : Nat.Prime 8111 := luc 8111 11 [2, 5, 811] ⟨p2, p5, p811, trivial⟩ (by decide +kernel)
theorem p8191 : Nat.Prime 8191 := luc 8191 17 [2, 3, 3, 5, 7, 13] ⟨p2, p3, p3, p5, p7, p13, trivial⟩ (by decide +kernel)
theorem p8317 : Nat.Prime 8317 := luc 8317 6 [2, 2, 3, 3, 3, 7, 11] ⟨p2, p2, p3, p3, p3, p7, p11, trivial⟩ (by decide +kernel)
theorem p8419 : Nat.Prime 8419 := luc 8419 3 [2, 3, 23, 61] ⟨p2, p3, p23, p61, trivial⟩ (by decide +kernel)
theorem p8429 : Nat.Prime 8429 := luc 8429 2 [2, 2, 7, 7, 43] ⟨p2, p2, p7, p7, p43, trivial⟩ (by decide +kernel)
theorem p8443 : Nat.Prime 8443 := luc 8443 2 [2, 3, 3, 7, 67] ⟨p2, p3, p3, p7, p67, trivial⟩ (by decide +kernel)
theorem p8539 : Nat.Prime 8539 := luc 8539 2 [2, 3, 1423] ⟨p2, p3, p1423, trivial⟩ (by decide +kernel)
theorem p8677 : Nat.Prime 8677 := luc 8677 2 [2, 2, 3, 3, 241] ⟨p2, p2, p3, p3, p241, trivial⟩ (by decide +kernel)
theorem p8681 : Nat.Prime 8681 := luc 8681 15 [2, 2, 2, 5, 7, 31] ⟨p2, p2, p2, p5, p7, p31, trivial⟩ (by decide +kernel)
theorem p8867 : Nat.Prime 8867 := luc 8867 2 [2, 11, 13, 31] ⟨p2, p11, p13, p31, trivial⟩ (by decide +kernel)
theorem p8893 : Nat.Prime 8893 := luc 8893 5 [2, 2, 3, 3, 13, 19] ⟨p2, p2, p3, p3, p13, p19, trivial⟩ (by decide +kernel)
theorem p8923 : Nat.Prime 8923 := luc 8923 2 [2, 3, 1487] ⟨p2, p3, p1487, trivial⟩ (by decide +kernel)
theorem p8929 : Nat.Prime 8929 := luc 8929 11 [2, 2, 2, 2, 2, 3, 3, 31] ⟨p2, p2, p2, p2, p2, p3, p3, p31, trivial⟩ (by decide +kernel)
theorem p8933 : Nat.Prime 8933 := luc 8933 2 [2, 2, 7, 11, 29] ⟨p2, p2, p7, p11, p29, trivial⟩ (by decide +kernel)
theorem p8951 : Nat.Prime 8951 := luc 8951 13 [2, 5, 5, 179] ⟨p2, p5, p5, p179, trivial⟩ (by decide +kernel)
theorem p9013 : Nat.Prime 9013 := luc 9013 5 [2, 2, 3, 751] ⟨p2, p2, p3, p751, trivial⟩ (by decide +kernel)
theorem p9029 : Nat.Prime 9029 := luc 9029 2 [2, 2, 37, 61] ⟨p2, p2, p37, p61, trivial⟩ (by decide +kernel)
theorem p9049 : Nat.Prime 9049 := luc 9049 7 [2, 2, 2, 3, 13, 29] ⟨p2, p2, p2, p3, p13, p29, trivial⟩ (by decide +kernel)
theorem p9067 : Nat.Prime 9067 := luc 9067 3 [2, 3, 1511] ⟨p2, p3, p1511, trivial⟩ (by decide +kernel)
theorem p9161 : Nat.Prime 9161 := luc 9161 3 [2, 2, 2, 5, 229] ⟨p2, p2, p2, p5, p229, trivial⟩ (by decide +kernel)
theorem p9181 : Nat.Prime 9181 := luc 9181 2 [2, 2, 3, 3, 3, 5, 17] ⟨p2, p2, p3, p3, p3, p5, p17, trivial⟩ (by decide +kernel)
theorem p9371 : Nat.Prime 9371 := luc 9371 2 [2, 5, 937] ⟨p2, p5, p937, trivial⟩ (by decide +kernel)
theorem p9437 : Nat.Prime 9437 := luc 9437 2 [2, 2, 7, 337] ⟨p2, p2, p7, p337, trivial⟩ (by decide +kernel)
theorem p9533 : Nat.Prime 9533 := luc 9533 2 [2, 2, 2383] ⟨p2, p2, p2383, trivial⟩ (by decide +kernel)
theorem p9697 : Nat.Prime 9697 := luc 9697 10 [2, 2, 2, 2, 2, 3, 101] ⟨p2, p2, p2, p2, p2, p3, p101, trivial⟩ (by decide +kernel)
theorem p9907 : Nat.Prime 9907 := luc 9907 2 [2, 3, 13, 127] ⟨p2, p3, p13, p127, trivial⟩ (by decide +kernel)
theorem p10093 : Nat.Prime 10093 := luc 10093 2 [2, 2, 3, 29, 29] ⟨p2, p2, p3, p29, p29, trivial⟩ (by decide +kernel)
theorem p10163 : Nat.Prime 10163 := luc 10163 2 [2, 5081] ⟨p2, p5081, trivial⟩ (by decide +kernel)
theorem p10243 : Nat.Prime 10243 := luc 10243 7 [2, 3, 3, 569] ⟨p2, p3, p3, p569, trivial⟩ (by decide +kernel)
theorem p10267 : Nat.Prime 10267 := luc 10267 2 [2, 3, 29, 59] ⟨p2, p3, p29, p59, trivial⟩ (by decide +kernel)
theorem p10301 : Nat.Prime 10301 := luc 10301 2 [2, 2, 5, 5, 103] ⟨p2, p2, p5, p5, p103, trivial⟩ (by decide +kernel)
theorem p10321 : Nat.Prime 10321 := luc 10321 7 [2, 2, 2, 2, 3, 5, 43] ⟨p2, p2, p2, p2, p3, p5, p43, trivial⟩ (by decide +kernel)
theorem p10331 : Nat.Prime 10331 := luc 10331 2 [2, 5, 1033] ⟨p2, p5, p1033, trivial⟩ (by decide +kernel)
theorem p10457 : Nat.Prime 10457 := luc 10457 3 [2, 2, 2, 1307] ⟨p2, p2, p2, p1307, trivial⟩ (by decide +kernel)
theorem p10499 : Nat.Prime 10499 := luc 10499 2 [2, 29, 181] ⟨p2, p29, p181, trivial⟩ (by decide +kernel)
theorem p10657 : Nat.Prime 10657 := luc 10657 7 [2, 2, 2, 2, 2, 3, 3, 37] ⟨p2, p2, p2, p2, p2, p3, p3, p37, trivial⟩ (by decide +kernel)
theorem p10667 : Nat.Prime 10667 := luc 10667 2 [2, 5333] ⟨p2, p5333, trivial⟩ (by decide +kernel)
theorem p10687 : Nat.Prime 10687 := luc 10687 5 [2, 3, 13, 137] ⟨p2, p3, p13, p137, trivial⟩ (by decide +kernel)
theorem p10799 : Nat.Prime 10799 := luc 10799 19 [2, 5399] ⟨p2, p5399, trivial⟩ (by decide +kernel)
theorem p10861 : Nat.Prime 10861 := luc 10861 2 [2, 2, 3, 5, 181] ⟨p2, p2, p3, p5, p181, trivial⟩ (by decide +kernel)
theorem p10957 : Nat.Prime 10957 := luc 10957 5 [2, 2, 3, 11, 83] ⟨p2, p2, p3, p11, p83, trivial⟩ (by decide +kernel)
theorem p11117 : Nat.Prime 11117 := luc 11117 3 [2, 2, 7, 397] ⟨p2, p2, p7, p397, trivial⟩ (by decide +kernel)
theorem p11311 : Nat.Prime 11311 := luc 11311 3 [2, 3, 5, 13, 29] ⟨p2, p3, p5, p13, p29, trivial⟩ (by decide +kernel)
theorem p11317 : Nat.Prime 11317 := luc 11317 2 [2, 2, 3, 23, 41] ⟨p2, p2, p3, p23, p41, trivial⟩ (by decide +kernel)
theorem p11329 : Nat.Prime 11329 := luc 11329 7 [2, 2, 2, 2, 2, 2, 3, 59] ⟨p2, p2, p2, p2, p2, p2, p3, p59, trivial⟩ (by decide +kernel)
theorem p11483 : Nat.Prime 11483 := luc 11483 2 [2, 5741] ⟨p2, p5741, trivial⟩ (by decide +kernel)
theorem p11593 : Nat.Prime 11593 := luc 11593 5 [2, 2, 2, 3, 3, 7, 23] ⟨p2, p2, p2, p3, p3, p7, p23, trivial⟩ (by decide +kernel)
theorem p11617 : Nat.Prime 11617 := luc 11617 10 [2, 2, 2, 2, 2, 3, 11, 11] ⟨p2, p2, p2, p2, p2, p3, p11, p11, trivial⟩ (by decide +kernel)
theorem p11777 : Nat.Prime 11777 := luc 11777 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 23] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p23, trivial⟩ (by decide +kernel)
theorem p11779 : Nat.Prime 11779 := luc 11779 2 [2, 3, 13, 151] ⟨p2, p3, p13, p151, trivial⟩ (by decide +kernel)
theorem p11827 : Nat.Prime 11827 := luc 11827 2 [2, 3, 3, 3, 3, 73] ⟨p2, p3, p3, p3, p3, p73, trivial⟩ (by decide +kernel)
theorem p11959 : Nat.Prime 11959 := luc 11959 3 [2, 3, 1993] ⟨p2, p3, p1993, trivial⟩ (by decide +kernel)
theorem p12289 : Nat.Prime 12289 := luc 12289 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, trivial⟩ (by decide +kernel)
theorem p12421 : Nat.Prime 12421 := luc 12421 7 [2, 2, 3, 3, 3, 5, 23] ⟨p2, p2, p3, p3, p3, p5, p23, trivial⟩ (by decide +kernel)
theorem p12613 : Nat.Prime 12613 := luc 12613 2 [2, 2, 3, 1051] ⟨p2, p2, p3, p1051, trivial⟩ (by decide +kernel)
theorem p12641 : Nat.Prime 12641 := luc 12641 3 [2, 2, 2, 2, 2, 5, 79] ⟨p2, p2, p2, p2, p2, p5, p79, trivial⟩ (by decide +kernel)
theorem p12781 : Nat.Prime 12781 := luc 12781 2 [2, 2, 3, 3, 5, 71] ⟨p2, p2, p3, p3, p5, p71, trivial⟩ (by decide +kernel)
theorem p12917 : Nat.Prime 12917 := luc 12917 2 [2, 2, 3229] ⟨p2, p2, p3229, trivial⟩ (by decide +kernel)
theorem p13267 : Nat.Prime 13267 := luc 13267 3 [2, 3, 3, 11, 67] ⟨p2, p3, p3, p11, p67, trivial⟩ (by decide +kernel)
theorem p13463 : Nat.Prime 13463 := luc 13463 5 [2, 53, 127] ⟨p2, p53, p127, trivial⟩ (by decide +kernel)
theorem p13757 : Nat.Prime 13757 := luc 13757 2 [2, 2, 19, 181] ⟨p2, p2, p19, p181, trivial⟩ (by decide +kernel)
theorem p13759 : Nat.Prime 13759 := luc 13759 6 [2, 3, 2293] ⟨p2, p3, p2293, trivial⟩ (by decide +kernel)
theorem p13763 : Nat.Prime 13763 := luc 13763 2 [2, 7, 983] ⟨p2, p7, p983, trivial⟩ (by decide +kernel)
theorem p13901 : Nat.Prime 13901 := luc 13901 2 [2, 2, 5, 5, 139] ⟨p2, p2, p5, p5, p139, trivial⟩ (by decide +kernel)
theorem p14051 : Nat.Prime 14051 := luc 14051 2 [2, 5, 5, 281] ⟨p2, p5, p5, p281, trivial⟩ (by decide +kernel)
theorem p14071 : Nat.Prime 14071 := luc 14071 7 [2, 3, 5, 7, 67] ⟨p2, p3, p5, p7, p67, trivial⟩ (by decide +kernel)
theorem p14153 : Nat.Prime 14153 := luc 14153 3 [2, 2, 2, 29, 61] ⟨p2, p2, p2, p29, p61, trivial⟩ (by decide +kernel)
theorem p14321 : Nat.Prime 14321 := luc 14321 3 [2, 2, 2, 2, 5, 179] ⟨p2, p2, p2, p2, p5, p179, trivial⟩ (by decide +kernel)
theorem p14479 : Nat.Prime 14479 := luc 14479 3 [2, 3, 19, 127] ⟨p2, p3, p19, p127, trivial⟩ (by decide +kernel)
theorem p14551 : Nat.Prime 14551 := luc 14551 3 [2, 3, 5, 5, 97] ⟨p2, p3, p5, p5, p97, trivial⟩ (by decide +kernel)
theorem p14683 : Nat.Prime 14683 := luc 14683 3 [2, 3, 2447] ⟨p2, p3, p2447, trivial⟩ (by decide +kernel)
theorem p14879 : Nat.Prime 14879 := luc 14879 7 [2, 43, 173] ⟨p2, p43, p173, trivial⟩ (by decide +kernel)
theorem p15073 : Nat.Prime 15073 := luc 15073 5 [2, 2, 2, 2, 2, 3, 157] ⟨p2, p2, p2, p2, p2, p3, p157, trivial⟩ (by decide +kernel)
theorem p15107 : Nat.Prime 15107 := luc 15107 2 [2, 7, 13, 83] ⟨p2, p7, p13, p83, trivial⟩ (by decide +kernel)
theorem p15161 : Nat.Prime 15161 := luc 15161 3 [2, 2, 2, 5, 379] ⟨p2, p2, p2, p5, p379, trivial⟩ (by decide +kernel)
theorem p15259 : Nat.Prime 15259 := luc 15259 2 [2, 3, 2543] ⟨p2, p3, p2543, trivial⟩ (by decide +kernel)
theorem p15263 : Nat.Prime 15263 := luc 15263 5 [2, 13, 587] ⟨p2, p13, p587, trivial⟩ (by decide +kernel)
theorem p15361 : Nat.Prime 15361 := luc 15361 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p5, trivial⟩ (by decide +kernel)
theorem p15373 : Nat.Prime 15373 := luc 15373 2 [2, 2, 3, 3, 7, 61] ⟨p2, p2, p3, p3, p7, p61, trivial⟩ (by decide +kernel)
theorem p15461 : Nat.Prime 15461 := luc 15461 2 [2, 2, 5, 773] ⟨p2, p2, p5, p773, trivial⟩ (by decide +kernel)
theorem p15581 : Nat.Prime 15581 := luc 15581 2 [2, 2, 5, 19, 41] ⟨p2, p2, p5, p19, p41, trivial⟩ (by decide +kernel)
theorem p15649 : Nat.Prime 15649 := luc 15649 11 [2, 2, 2, 2, 2, 3, 163] ⟨p2, p2, p2, p2, p2, p3, p163, trivial⟩ (by decide +kernel)
theorem p15737 : Nat.Prime 15737 := luc 15737 3 [2, 2, 2, 7, 281] ⟨p2, p2, p2, p7, p281, trivial⟩ (by decide +kernel)
theorem p15791 : Nat.Prime 15791 := luc 15791 29 [2, 5, 1579] ⟨p2, p5, p1579, trivial⟩ (by decide +kernel)
theorem p15797 : Nat.Prime 15797 := luc 15797 2 [2, 2, 11, 359] ⟨p2, p2, p11, p359, trivial⟩ (by decide +kernel)
theorem p15959 : Nat.Prime 15959 := luc 15959 11 [2, 79, 101] ⟨p2, p79, p101, trivial⟩ (by decide +kernel)
theorem p16063 : Nat.Prime 16063 := luc 16063 5 [2, 3, 2677] ⟨p2, p3, p2677, trivial⟩ (by decide +kernel)
theorem p16073 : Nat.Prime 16073 := luc 16073 3 [2, 2, 2, 7, 7, 41] ⟨p2, p2, p2, p7, p7, p41, trivial⟩ (by decide +kernel)
theorem p16519 : Nat.Prime 16519 := luc 16519 3 [2, 3, 2753] ⟨p2, p3, p2753, trivial⟩ (by decide +kernel)
theorem p16703 : Nat.Prime 16703 := luc 16703 5 [2, 7, 1193] ⟨p2, p7, p1193, trivial⟩ (by decide +kernel)
theorem p16759 : Nat.Prime 16759 := luc 16759 3 [2, 3, 3, 7, 7, 19] ⟨p2, p3, p3, p7, p7, p19, trivial⟩ (by decide +kernel)
theorem p16843 : Nat.Prime 16843 := luc 16843 2 [2, 3, 7, 401] ⟨p2, p3, p7, p401, trivial⟩ (by decide +kernel)
theorem p16889 : Nat.Prime 16889 := luc 16889 3 [2, 2, 2, 2111] ⟨p2, p2, p2, p2111, trivial⟩ (by decide +kernel)
theorem p16903 : Nat.Prime 16903 := luc 16903 3 [2, 3, 3, 3, 313] ⟨p2, p3, p3, p3, p313, trivial⟩ (by decide +kernel)
theorem p16963 : Nat.Prime 16963 := luc 16963 2 [2, 3, 11, 257] ⟨p2, p3, p11, p257, trivial⟩ (by decide +kernel)
theorem p17509 : Nat.Prime 17509 := luc 17509 2 [2, 2, 3, 1459] ⟨p2, p2, p3, p1459, trivial⟩ (by decide +kernel)
theorem p17627 : Nat.Prime 17627 := luc 17627 2 [2, 7, 1259] ⟨p2, p7, p1259, trivial⟩ (by decide +kernel)
theorem p17683 : Nat.Prime 17683 := luc 17683 5 [2, 3, 7, 421] ⟨p2, p3, p7, p421, trivial⟩ (by decide +kernel)
theorem p17713 : Nat.Prime 17713 := luc 17713 7 [2, 2, 2, 2, 3, 3, 3, 41] ⟨p2, p2, p2, p2, p3, p3, p3, p41, trivial⟩ (by decide +kernel)
theorem p17761 : Nat.Prime 17761 := luc 17761 19 [2, 2, 2, 2, 2, 3, 5, 37] ⟨p2, p2, p2, p2, p2, p3, p5, p37, trivial⟩ (by decide +kernel)
theorem p17903 : Nat.Prime 17903 := luc 17903 5 [2, 8951] ⟨p2, p8951, trivial⟩ (by decide +kernel)
theorem p17923 : Nat.Prime 17923 := luc 17923 2 [2, 3, 29, 103] ⟨p2, p3, p29, p103, trivial⟩ (by decide +kernel)
theorem p18287 : Nat.Prime 18287 := luc 18287 5 [2, 41, 223] ⟨p2, p41, p223, trivial⟩ (by decide +kernel)
theorem p18461 : Nat.Prime 18461 := luc 18461 2 [2, 2, 5, 13, 71] ⟨p2, p2, p5, p13, p71, trivial⟩ (by decide +kernel)
theorem p18481 : Nat.Prime 18481 := luc 18481 13 [2, 2, 2, 2, 3, 5, 7, 11] ⟨p2, p2, p2, p2, p3, p5, p7, p11, trivial⟩ (by decide +kernel)
theorem p18493 : Nat.Prime 18493 := luc 18493 2 [2, 2, 3, 23, 67] ⟨p2, p2, p3, p23, p67, trivial⟩ (by decide +kernel)
theorem p18553 : Nat.Prime 18553 := luc 18553 5 [2, 2, 2, 3, 773] ⟨p2, p2, p2, p3, p773, trivial⟩ (by decide +kernel)
theorem p18593 : Nat.Prime 18593 := luc 18593 3 [2, 2, 2, 2, 2, 7, 83] ⟨p2, p2, p2, p2, p2, p7, p83, trivial⟩ (by decide +kernel)
theorem p18713 : Nat.Prime 18713 := luc 18713 3 [2, 2, 2, 2339] ⟨p2, p2, p2, p2339, trivial⟩ (by decide +kernel)
theorem p18731 : Nat.Prime 18731 := luc 18731 2 [2, 5, 1873] ⟨p2, p5, p1873, trivial⟩ (by decide +kernel)
theorem p18743 : Nat.Prime 18743 := luc 18743 5 [2, 9371] ⟨p2, p9371, trivial⟩ (by decide +kernel)
theorem p18773 : Nat.Prime 18773 := luc 18773 2 [2, 2, 13, 19, 19] ⟨p2, p2, p13, p19, p19, trivial⟩ (by decide +kernel)
theorem p18859 : Nat.Prime 18859 := luc 18859 2 [2, 3, 7, 449] ⟨p2, p3, p7, p449, trivial⟩ (by decide +kernel)
theorem p19001 : Nat.Prime 19001 := luc 19001 3 [2, 2, 2, 5, 5, 5, 19] ⟨p2, p2, p2, p5, p5, p5, p19, trivial⟩ (by decide +kernel)
theorem p19333 : Nat.Prime 19333 := luc 19333 2 [2, 2, 3, 3, 3, 179] ⟨p2, p2, p3, p3, p3, p179, trivial⟩ (by decide +kernel)
theorem p19447 : Nat.Prime 19447 := luc 19447 3 [2, 3, 7, 463] ⟨p2, p3, p7, p463, trivial⟩ (by decide +kernel)
theorem p19489 : Nat.Prime 19489 := luc 19489 19 [2, 2, 2, 2, 2, 3, 7, 29] ⟨p2, p2, p2, p2, p2, p3, p7, p29, trivial⟩ (by decide +kernel)
theorem p19553 : Nat.Prime 19553 := luc 19553 3 [2, 2, 2, 2, 2, 13, 47] ⟨p2, p2, p2, p2, p2, p13, p47, trivial⟩ (by decide +kernel)
theorem p19927 : Nat.Prime 19927 := luc 19927 6 [2, 3, 3, 3, 3, 3, 41] ⟨p2, p3, p3, p3, p3, p3, p41, trivial⟩ (by decide +kernel)
theorem p20047 : Nat.Prime 20047 := luc 20047 3 [2, 3, 13, 257] ⟨p2, p3, p13, p257, trivial⟩ (by decide +kernel)
theorem p20089 : Nat.Prime 20089 := luc 20089 7 [2, 2, 2, 3, 3, 3, 3, 31] ⟨p2, p2, p2, p3, p3, p3, p3, p31, trivial⟩ (by decide +kernel)
theorem p20663 : Nat.Prime 20663 := luc 20663 5 [2, 10331] ⟨p2, p10331, trivial⟩ (by decide +kernel)
theorem p20707 : Nat.Prime 20707 := luc 20707 5 [2, 3, 7, 17, 29] ⟨p2, p3, p7, p17, p29, trivial⟩ (by decide +kernel)
theorem p20897 : Nat.Prime 20897 := luc 20897 3 [2, 2, 2, 2, 2, 653] ⟨p2, p2, p2, p2, p2, p653, trivial⟩ (by decide +kernel)
theorem p20939 : Nat.Prime 20939 := luc 20939 2 [2, 19, 19, 29] ⟨p2, p19, p19, p29, trivial⟩ (by decide +kernel)
theorem p20983 : Nat.Prime 20983 := luc 20983 3 [2, 3, 13, 269] ⟨p2, p3, p13, p269, trivial⟩ (by decide +kernel)
theorem p21521 : Nat.Prime 21521 := luc 21521 3 [2, 2, 2, 2, 5, 269] ⟨p2, p2, p2, p2, p5, p269, trivial⟩ (by decide +kernel)
theorem p21601 : Nat.Prime 21601 := luc 21601 7 [2, 2, 2, 2, 2, 3, 3, 3, 5, 5] ⟨p2, p2, p2, p2, p2, p3, p3, p3, p5, p5, trivial⟩ (by decide +kernel)
theorem p21737 : Nat.Prime 21737 := luc 21737 6 [2, 2, 2, 11, 13, 19] ⟨p2, p2, p2, p11, p13, p19, trivial⟩ (by decide +kernel)
theorem p21839 : Nat.Prime 21839 := luc 21839 11 [2, 61, 179] ⟨p2, p61, p179, trivial⟩ (by decide +kernel)
theorem p22067 : Nat.Prime 22067 := luc 22067 2 [2, 11, 17, 59] ⟨p2, p11, p17, p59, trivial⟩ (by decide +kernel)
theorem p22709 : Nat.Prime 22709 := luc 22709 2 [2, 2, 7, 811] ⟨p2, p2, p7, p811, trivial⟩ (by decide +kernel)
theorem p22721 : Nat.Prime 22721 := luc 22721 3 [2, 2, 2, 2, 2, 2, 5, 71] ⟨p2, p2, p2, p2, p2, p2, p5, p71, trivial⟩ (by decide +kernel)
theorem p22937 : Nat.Prime 22937 := luc 22937 3 [2, 2, 2, 47, 61] ⟨p2, p2, p2, p47, p61, trivial⟩ (by decide +kernel)
theorem p23087 : Nat.Prime 23087 := luc 23087 5 [2, 7, 17, 97] ⟨p2, p7, p17, p97, trivial⟩ (by decide +kernel)
theorem p23279 : Nat.Prime 23279 := luc 23279 7 [2, 103, 113] ⟨p2, p103, p113, trivial⟩ (by decide +kernel)
theorem p23339 : Nat.Prime 23339 := luc 23339 2 [2, 7, 1667] ⟨p2, p7, p1667, trivial⟩ (by decide +kernel)
theorem p23957 : Nat.Prime 23957 := luc 23957 2 [2, 2, 53, 113] ⟨p2, p2, p53, p113, trivial⟩ (by decide +kernel)
theorem p24113 : Nat.Prime 24113 := luc 24113 3 [2, 2, 2, 2, 11, 137] ⟨p2, p2, p2, p2, p11, p137, trivial⟩ (by decide +kernel)
theorem p24317 : Nat.Prime 24317 := luc 24317 2 [2, 2, 6079] ⟨p2, p2, p6079, trivial⟩ (by decide +kernel)
theorem p24809 : Nat.Prime 24809 := luc 24809 6 [2, 2, 2, 7, 443] ⟨p2, p2, p2, p7, p443, trivial⟩ (by decide +kernel)
theorem p24841 : Nat.Prime 24841 := luc 24841 14 [2, 2, 2, 3, 3, 3, 5, 23] ⟨p2, p2, p2, p3, p3, p3, p5, p23, trivial⟩ (by decide +kernel)
theorem p25031 : Nat.Prime 25031 := luc 25031 13 [2, 5, 2503] ⟨p2, p5, p2503, trivial⟩ (by decide +kernel)
theorem p25073 : Nat.Prime 25073 := luc 25073 3 [2, 2, 2, 2, 1567] ⟨p2, p2, p2, p2, p1567, trivial⟩ (by decide +kernel)
theorem p25097 : Nat.Prime 25097 := luc 25097 3 [2, 2, 2, 3137] ⟨p2, p2, p2, p3137, trivial⟩ (by decide +kernel)
theorem p25303 : Nat.Prime 25303 := luc 25303 3 [2, 3, 4217] ⟨p2, p3, p4217, trivial⟩ (by decide +kernel)
theorem p25579 : Nat.Prime 25579 := luc 25579 2 [2, 3, 3, 7, 7, 29] ⟨p2, p3, p3, p7, p7, p29, trivial⟩ (by decide +kernel)
theorem p25633 : Nat.Prime 25633 := luc 25633 5 [2, 2, 2, 2, 2, 3, 3, 89] ⟨p2, p2, p2, p2, p2, p3, p3, p89, trivial⟩ (by decide +kernel)
theorem p26263 : Nat.Prime 26263 := luc 26263 3 [2, 3, 3, 1459] ⟨p2, p3, p3, p1459, trivial⟩ (by decide +kernel)
theorem p26417 : Nat.Prime 26417 := luc 26417 3 [2, 2, 2, 2, 13, 127] ⟨p2, p2, p2, p2, p13, p127, trivial⟩ (by decide +kernel)
theorem p26647 : Nat.Prime 26647 := luc 26647 3 [2, 3, 4441] ⟨p2, p3, p4441, trivial⟩ (by decide +kernel)
theorem p26987 : Nat.Prime 26987 := luc 26987 2 [2, 103, 131] ⟨p2, p103, p131, trivial⟩ (by decide +kernel)
theorem p27277 : Nat.Prime 27277 := luc 27277 6 [2, 2, 3, 2273] ⟨p2, p2, p3, p2273, trivial⟩ (by decide +kernel)
theorem p27481 : Nat.Prime 27481 := luc 27481 7 [2, 2, 2, 3, 5, 229] ⟨p2, p2, p2, p3, p5, p229, trivial⟩ (by decide +kernel)
theorem p27487 : Nat.Prime 27487 := luc 27487 3 [2, 3, 3, 3, 509] ⟨p2, p3, p3, p3, p509, trivial⟩ (by decide +kernel)
theorem p27527 : Nat.Prime 27527 := luc 27527 5 [2, 13763] ⟨p2, p13763, trivial⟩ (by decide +kernel)
theorem p27743 : Nat.Prime 27743 := luc 27743 5 [2, 11, 13, 97] ⟨p2, p11, p13, p97, trivial⟩ (by decide +kernel)
theorem p27793 : Nat.Prime 27793 := luc 27793 5 [2, 2, 2, 2, 3, 3, 193] ⟨p2, p2, p2, p2, p3, p3, p193, trivial⟩ (by decide +kernel)
theorem p28087 : Nat.Prime 28087 := luc 28087 3 [2, 3, 31, 151] ⟨p2, p3, p31, p151, trivial⟩ (by decide +kernel)
theorem p28151 : Nat.Prime 28151 := luc 28151 7 [2, 5, 5, 563] ⟨p2, p5, p5, p563, trivial⟩ (by decide +kernel)
theorem p28393 : Nat.Prime 28393 := luc 28393 15 [2, 2, 2, 3, 7, 13, 13] ⟨p2, p2, p2, p3, p7, p13, p13, trivial⟩ (by decide +kernel)
theorem p28687 : Nat.Prime 28687 := luc 28687 6 [2, 3, 7, 683] ⟨p2, p3, p7, p683, trivial⟩ (by decide +kernel)
theorem p28817 : Nat.Prime 28817 := luc 28817 3 [2, 2, 2, 2, 1801] ⟨p2, p2, p2, p2, p1801, trivial⟩ (by decide +kernel)
theorem p28859 : Nat.Prime 28859 := luc 28859 2 [2, 47, 307] ⟨p2, p47, p307, trivial⟩ (by decide +kernel)
theorem p28949 : Nat.Prime 28949 := luc 28949 2 [2, 2, 7237] ⟨p2, p2, p7237, trivial⟩ (by decide +kernel)
theorem p29033 : Nat.Prime 29033 := luc 29033 3 [2, 2, 2, 19, 191] ⟨p2, p2, p2, p19, p191, trivial⟩ (by decide +kernel)
theorem p29167 : Nat.Prime 29167 := luc 29167 3 [2, 3, 4861] ⟨p2, p3, p4861, trivial⟩ (by decide +kernel)
theorem p29759 : Nat.Prime 29759 := luc 29759 7 [2, 14879] ⟨p2, p14879, trivial⟩ (by decide +kernel)
theorem p29833 : Nat.Prime 29833 := luc 29833 5 [2, 2, 2, 3, 11, 113] ⟨p2, p2, p2, p3, p11, p113, trivial⟩ (by decide +kernel)
theorem p30323 : Nat.Prime 30323 := luc 30323 2 [2, 15161] ⟨p2, p15161, trivial⟩ (by decide +kernel)
theorem p30341 : Nat.Prime 30341 := luc 30341 2 [2, 2, 5, 37, 41] ⟨p2, p2, p5, p37, p41, trivial⟩ (by decide +kernel)
theorem p30497 : Nat.Prime 30497 := luc 30497 3 [2, 2, 2, 2, 2, 953] ⟨p2, p2, p2, p2, p2, p953, trivial⟩ (by decide +kernel)
theorem p30809 : Nat.Prime 30809 := luc 30809 3 [2, 2, 2, 3851] ⟨p2, p2, p2, p3851, trivial⟩ (by decide +kernel)
theorem p30839 : Nat.Prime 30839 := luc 30839 7 [2, 17, 907] ⟨p2, p17, p907, trivial⟩ (by decide +kernel)
theorem p31151 : Nat.Prime 31151 := luc 31151 7 [2, 5, 5, 7, 89] ⟨p2, p5, p5, p7, p89, trivial⟩ (by decide +kernel)
theorem p31649 : Nat.Prime 31649 := luc 31649 3 [2, 2, 2, 2, 2, 23, 43] ⟨p2, p2, p2, p2, p2, p23, p43, trivial⟩ (by decide +kernel)
theorem p32059 : Nat.Prime 32059 := luc 32059 2 [2, 3, 3, 13, 137] ⟨p2, p3, p3, p13, p137, trivial⟩ (by decide +kernel)
theorem p32099 : Nat.Prime 32099 := luc 32099 2 [2, 11, 1459] ⟨p2, p11, p1459, trivial⟩ (by decide +kernel)
theorem p32779 : Nat.Prime 32779 := luc 32779 3 [2, 3, 3, 3, 607] ⟨p2, p3, p3, p3, p607, trivial⟩ (by decide +kernel)
theorem p32993 : Nat.Prime 32993 := luc 32993 3 [2, 2, 2, 2, 2, 1031] ⟨p2, p2, p2, p2, p2, p1031, trivial⟩ (by decide +kernel)
theorem p33181 : Nat.Prime 33181 := luc 33181 6 [2, 2, 3, 5, 7, 79] ⟨p2, p2, p3, p5, p7, p79, trivial⟩ (by decide +kernel)
theorem p33773 : Nat.Prime 33773 := luc 33773 2 [2, 2, 8443] ⟨p2, p2, p8443, trivial⟩ (by decide +kernel)
theorem p34337 : Nat.Prime 34337 := luc 34337 3 [2, 2, 2, 2, 2, 29, 37] ⟨p2, p2, p2, p2, p2, p29, p37, trivial⟩ (by decide +kernel)
theorem p34429 : Nat.Prime 34429 := luc 34429 2 [2, 2, 3, 19, 151] ⟨p2, p2, p3, p19, p151, trivial⟩ (by decide +kernel)
theorem p34457 : Nat.Prime 34457 := luc 34457 3 [2, 2, 2, 59, 73] ⟨p2, p2, p2, p59, p73, trivial⟩ (by decide +kernel)
theorem p35423 : Nat.Prime 35423 := luc 35423 5 [2, 89, 199] ⟨p2, p89, p199, trivial⟩ (by decide +kernel)
theorem p35449 : Nat.Prime 35449 := luc 35449 13 [2, 2, 2, 3, 7, 211] ⟨p2, p2, p2, p3, p7, p211, trivial⟩ (by decide +kernel)
theorem p36563 : Nat.Prime 36563 := luc 36563 2 [2, 101, 181] ⟨p2, p101, p181, trivial⟩ (by decide +kernel)
theorem p37423 : Nat.Prime 37423 := luc 37423 6 [2, 3, 3, 3, 3, 3, 7, 11] ⟨p2, p3, p3, p3, p3, p3, p7, p11, trivial⟩ (by decide +kernel)
theorem p37501 : Nat.Prime 37501 := luc 37501 2 [2, 2, 3, 5, 5, 5, 5, 5] ⟨p2, p2, p3, p5, p5, p5, p5, p5, trivial⟩ (by decide +kernel)
theorem p37547 : Nat.Prime 37547 := luc 37547 2 [2, 18773] ⟨p2, p18773, trivial⟩ (by decide +kernel)
theorem p37993 : Nat.Prime 37993 := luc 37993 10 [2, 2, 2, 3, 1583] ⟨p2, p2, p2, p3, p1583, trivial⟩ (by decide +kernel)
theorem p38707 : Nat.Prime 38707 := luc 38707 2 [2, 3, 6451] ⟨p2, p3, p6451, trivial⟩ (by decide +kernel)
theorem p38713 : Nat.Prime 38713 := luc 38713 5 [2, 2, 2, 3, 1613] ⟨p2, p2, p2, p3, p1613, trivial⟩ (by decide +kernel)
theorem p39107 : Nat.Prime 39107 := luc 39107 2 [2, 19553] ⟨p2, p19553, trivial⟩ (by decide +kernel)
theorem p39409 : Nat.Prime 39409 := luc 39409 7 [2, 2, 2, 2, 3, 821] ⟨p2, p2, p2, p2, p3, p821, trivial⟩ (by decide +kernel)
theorem p39929 : Nat.Prime 39929 := luc 39929 3 [2, 2, 2, 7, 23, 31] ⟨p2, p2, p2, p7, p23, p31, trivial⟩ (by decide +kernel)
theorem p40189 : Nat.Prime 40189 := luc 40189 2 [2, 2, 3, 17, 197] ⟨p2, p2, p3, p17, p197, trivial⟩ (by decide +kernel)
theorem p40459 : Nat.Prime 40459 := luc 40459 2 [2, 3, 11, 613] ⟨p2, p3, p11, p613, trivial⟩ (by decide +kernel)
theorem p40973 : Nat.Prime 40973 := luc 40973 2 [2, 2, 10243] ⟨p2, p2, p10243, trivial⟩ (by decide +kernel)
theorem p41381 : Nat.Prime 41381 := luc 41381 3 [2, 2, 5, 2069] ⟨p2, p2, p5, p2069, trivial⟩ (by decide +kernel)
theorem p42571 : Nat.Prime 42571 := luc 42571 2 [2, 3, 3, 5, 11, 43] ⟨p2, p3, p3, p5, p11, p43, trivial⟩ (by decide +kernel)
theorem p43787 : Nat.Prime 43787 := luc 43787 2 [2, 21893] ⟨p2, p21893, trivial⟩ (by decide +kernel)
theorem p43961 : Nat.Prime 43961 := luc 43961 6 [2, 2, 2, 5, 7, 157] ⟨p2, p2, p2, p5, p7, p157, trivial⟩ (by decide +kernel)
theorem p44497 : Nat.Prime 44497 := luc 44497 5 [2, 2, 2, 2, 3, 3, 3, 103] ⟨p2, p2, p2, p2, p3, p3, p3, p103, trivial⟩ (by decide +kernel)
theorem p44533 : Nat.Prime 44533 := luc 44533 2 [2, 2, 3, 3, 1237] ⟨p2, p2, p3, p3, p1237, trivial⟩ (by decide +kernel)
theorem p45337 : Nat.Prime 45337 := luc 45337 5 [2, 2, 2, 3, 1889] ⟨p2, p2, p2, p3, p1889, trivial⟩ (by decide +kernel)
theorem p46141 : Nat.Prime 46141 := luc 46141 10 [2, 2, 3, 5, 769] ⟨p2, p2, p3, p5, p769, trivial⟩ (by decide +kernel)
theorem p46327 : Nat.Prime 46327 := luc 46327 3 [2, 3, 7, 1103] ⟨p2, p3, p7, p1103, trivial⟩ (by decide +kernel)
theorem p46559 : Nat.Prime 46559 := luc 46559 7 [2, 23279] ⟨p2, p23279, trivial⟩ (by decide +kernel)
theorem p46727 : Nat.Prime 46727 := luc 46727 5 [2, 61, 383] ⟨p2, p61, p383, trivial⟩ (by decide +kernel)
theorem p47279 : Nat.Prime 47279 := luc 47279 7 [2, 7, 11, 307] ⟨p2, p7, p11, p307, trivial⟩ (by decide +kernel)
theorem p47659 : Nat.Prime 47659 := luc 47659 2 [2, 3, 13, 13, 47] ⟨p2, p3, p13, p13, p47, trivial⟩ (by decide +kernel)
theorem p47837 : Nat.Prime 47837 := luc 47837 2 [2, 2, 11959] ⟨p2, p2, p11959, trivial⟩ (by decide +kernel)
theorem p47951 : Nat.Prime 47951 := luc 47951 7 [2, 5, 5, 7, 137] ⟨p2, p5, p5, p7, p137, trivial⟩ (by decide +kernel)
theorem p49451 : Nat.Prime 49451 := luc 49451 10 [2, 5, 5, 23, 43] ⟨p2, p5, p5, p23, p43, trivial⟩ (by decide +kernel)
theorem p49937 : Nat.Prime 49937 := luc 49937 3 [2, 2, 2, 2, 3121] ⟨p2, p2, p2, p2, p3121, trivial⟩ (by decide +kernel)
theorem p50147 : Nat.Prime 50147 := luc 50147 2 [2, 25073] ⟨p2, p25073, trivial⟩ (by decide +kernel)
theorem p50461 : Nat.Prime 50461 := luc 50461 7 [2, 2, 3, 5, 29, 29] ⟨p2, p2, p3, p5, p29, p29, trivial⟩ (by decide +kernel)
theorem p51031 : Nat.Prime 51031 := luc 51031 3 [2, 3, 3, 3, 3, 3, 3, 5, 7] ⟨p2, p3, p3, p3, p3, p3, p3, p5, p7, trivial⟩ (by decide +kernel)
theorem p51199 : Nat.Prime 51199 := luc 51199 12 [2, 3, 7, 23, 53] ⟨p2, p3, p7, p23, p53, trivial⟩ (by decide +kernel)
theorem p52081 : Nat.Prime 52081 := luc 52081 17 [2, 2, 2, 2, 3, 5, 7, 31] ⟨p2, p2, p2, p2, p3, p5, p7, p31, trivial⟩ (by decide +kernel)
theorem p52189 : Nat.Prime 52189 := luc 52189 13 [2, 2, 3, 4349] ⟨p2, p2, p3, p4349, trivial⟩ (by decide +kernel)
theorem p52453 : Nat.Prime 52453 := luc 52453 2 [2, 2, 3, 3, 31, 47] ⟨p2, p2, p3, p3, p31, p47, trivial⟩ (by decide +kernel)
theorem p52543 : Nat.Prime 52543 := luc 52543 3 [2, 3, 3, 3, 7, 139] ⟨p2, p3, p3, p3, p7, p139, trivial⟩ (by decide +kernel)
theorem p52783 : Nat.Prime 52783 := luc 52783 5 [2, 3, 19, 463] ⟨p2, p3, p19, p463, trivial⟩ (by decide +kernel)
theorem p52883 : Nat.Prime 52883 := luc 52883 2 [2, 137, 193] ⟨p2, p137, p193, trivial⟩ (by decide +kernel)
theorem p52999 : Nat.Prime 52999 := luc 52999 3 [2, 3, 11, 11, 73] ⟨p2, p3, p11, p11, p73, trivial⟩ (by decide +kernel)
theorem p53047 : Nat.Prime 53047 := luc 53047 3 [2, 3, 3, 7, 421] ⟨p2, p3, p3, p7, p421, trivial⟩ (by decide +kernel)
theorem p53381 : Nat.Prime 53381 := luc 53381 2 [2, 2, 5, 17, 157] ⟨p2, p2, p5, p17, p157, trivial⟩ (by decide +kernel)
theorem p53629 : Nat.Prime 53629 := luc 53629 6 [2, 2, 3, 41, 109] ⟨p2, p2, p3, p41, p109, trivial⟩ (by decide +kernel)
theorem p55411 : Nat.Prime 55411 := luc 55411 2 [2, 3, 5, 1847] ⟨p2, p3, p5, p1847, trivial⟩ (by decide +kernel)
theorem p55487 : Nat.Prime 55487 := luc 55487 5 [2, 27743] ⟨p2, p27743, trivial⟩ (by decide +kernel)
theorem p55871 : Nat.Prime 55871 := luc 55871 7 [2, 5, 37, 151] ⟨p2, p5, p37, p151, trivial⟩ (by decide +kernel)
theorem p55921 : Nat.Prime 55921 := luc 55921 21 [2, 2, 2, 2, 3, 5, 233] ⟨p2, p2, p2, p2, p3, p5, p233, trivial⟩ (by decide +kernel)
theorem p56629 : Nat.Prime 56629 := luc 56629 2 [2, 2, 3, 3, 11, 11, 13] ⟨p2, p2, p3, p3, p11, p11, p13, trivial⟩ (by decide +kernel)
theorem p57899 : Nat.Prime 57899 := luc 57899 2 [2, 28949] ⟨p2, p28949, trivial⟩ (by decide +kernel)
theorem p58151 : Nat.Prime 58151 := luc 58151 7 [2, 5, 5, 1163] ⟨p2, p5, p5, p1163, trivial⟩ (by decide +kernel)
theorem p59833 : Nat.Prime 59833 := luc 59833 5 [2, 2, 2, 3, 3, 3, 277] ⟨p2, p2, p2, p3, p3, p3, p277, trivial⟩ (by decide +kernel)
theorem p60521 : Nat.Prime 60521 := luc 60521 3 [2, 2, 2, 5, 17, 89] ⟨p2, p2, p2, p5, p17, p89, trivial⟩ (by decide +kernel)
theorem p61933 : Nat.Prime 61933 := luc 61933 5 [2, 2, 3, 13, 397] ⟨p2, p2, p3, p13, p397, trivial⟩ (by decide +kernel)
theorem p62627 : Nat.Prime 62627 := luc 62627 2 [2, 173, 181] ⟨p2, p173, p181, trivial⟩ (by decide +kernel)
theorem p62761 : Nat.Prime 62761 := luc 62761 7 [2, 2, 2, 3, 5, 523] ⟨p2, p2, p2, p3, p5, p523, trivial⟩ (by decide +kernel)
theorem p63059 : Nat.Prime 63059 := luc 63059 2 [2, 41, 769] ⟨p2, p41, p769, trivial⟩ (by decide +kernel)
theorem p63367 : Nat.Prime 63367 := luc 63367 3 [2, 3, 59, 179] ⟨p2, p3, p59, p179, trivial⟩ (by decide +kernel)
theorem p63389 : Nat.Prime 63389 := luc 63389 2 [2, 2, 13, 23, 53] ⟨p2, p2, p13, p23, p53, trivial⟩ (by decide +kernel)
theorem p63467 : Nat.Prime 63467 := luc 63467 2 [2, 13, 2441] ⟨p2, p13, p2441, trivial⟩ (by decide +kernel)
theorem p64013 : Nat.Prime 64013 := luc 64013 2 [2, 2, 13, 1231] ⟨p2, p2, p13, p1231, trivial⟩ (by decide +kernel)
theorem p64633 : Nat.Prime 64633 := luc 64633 5 [2, 2, 2, 3, 2693] ⟨p2, p2, p2, p3, p2693, trivial⟩ (by decide +kernel)
theorem p64921 : Nat.Prime 64921 := luc 64921 7 [2, 2, 2, 3, 5, 541] ⟨p2, p2, p2, p3, p5, p541, trivial⟩ (by decide +kernel)
theorem p65633 : Nat.Prime 65633 := luc 65633 3 [2, 2, 2, 2, 2, 7, 293] ⟨p2, p2, p2, p2, p2, p7, p293, trivial⟩ (by decide +kernel)
theorem p67547 : Nat.Prime 67547 := luc 67547 2 [2, 33773] ⟨p2, p33773, trivial⟩ (by decide +kernel)
theorem p68819 : Nat.Prime 68819 := luc 68819 2 [2, 19, 1811] ⟨p2, p19, p1811, trivial⟩ (by decide +kernel)
theorem p69239 : Nat.Prime 69239 := luc 69239 7 [2, 13, 2663] ⟨p2, p13, p2663, trivial⟩ (by decide +kernel)
theorem p70067 : Nat.Prime 70067 := luc 70067 2 [2, 53, 661] ⟨p2, p53, p661, trivial⟩ (by decide +kernel)
theorem p70663 : Nat.Prime 70663 := luc 70663 3 [2, 3, 11777] ⟨p2, p3, p11777, trivial⟩ (by decide +kernel)
theorem p71287 : Nat.Prime 71287 := luc 71287 3 [2, 3, 109, 109] ⟨p2, p3, p109, p109, trivial⟩ (by decide +kernel)
theorem p71293 : Nat.Prime 71293 := luc 71293 5 [2, 2, 3, 13, 457] ⟨p2, p2, p3, p13, p457, trivial⟩ (by decide +kernel)
theorem p73973 : Nat.Prime 73973 := luc 73973 2 [2, 2, 18493] ⟨p2, p2, p18493, trivial⟩ (by decide +kernel)
theorem p75337 : Nat.Prime 75337 := luc 75337 5 [2, 2, 2, 3, 43, 73] ⟨p2, p2, p2, p3, p43, p73, trivial⟩ (by decide +kernel)
theorem p75541 : Nat.Prime 75541 := luc 75541 2 [2, 2, 3, 5, 1259] ⟨p2, p2, p3, p5, p1259, trivial⟩ (by decide +kernel)
theorem p75821 : Nat.Prime 75821 := luc 75821 2 [2, 2, 5, 17, 223] ⟨p2, p2, p5, p17, p223, trivial⟩ (by decide +kernel)
theorem p76163 : Nat.Prime 76163 := luc 76163 2 [2, 113, 337] ⟨p2, p113, p337, trivial⟩ (by decide +kernel)
theorem p76507 : Nat.Prime 76507 := luc 76507 2 [2, 3, 41, 311] ⟨p2, p3, p41, p311, trivial⟩ (by decide +kernel)
theorem p76603 : Nat.Prime 76603 := luc 76603 2 [2, 3, 17, 751] ⟨p2, p3, p17, p751, trivial⟩ (by decide +kernel)
theorem p76847 : Nat.Prime 76847 := luc 76847 5 [2, 7, 11, 499] ⟨p2, p7, p11, p499, trivial⟩ (by decide +kernel)
theorem p77369 : Nat.Prime 77369 := luc 77369 3 [2, 2, 2, 19, 509] ⟨p2, p2, p2, p19, p509, trivial⟩ (by decide +kernel)
theorem p77587 : Nat.Prime 77587 := luc 77587 2 [2, 3, 67, 193] ⟨p2, p3, p67, p193, trivial⟩ (by decide +kernel)
theorem p79357 : Nat.Prime 79357 := luc 79357 7 [2, 2, 3, 17, 389] ⟨p2, p2, p3, p17, p389, trivial⟩ (by decide +kernel)
theorem p83933 : Nat.Prime 83933 := luc 83933 2 [2, 2, 20983] ⟨p2, p2, p20983, trivial⟩ (by decide +kernel)
theorem p84131 : Nat.Prime 84131 := luc 84131 2 [2, 5, 47, 179] ⟨p2, p5, p47, p179, trivial⟩ (by decide +kernel)
theorem p84247 : Nat.Prime 84247 := luc 84247 5 [2, 3, 19, 739] ⟨p2, p3, p19, p739, trivial⟩ (by decide +kernel)
theorem p86929 : Nat.Prime 86929 := luc 86929 14 [2, 2, 2, 2, 3, 1811] ⟨p2, p2, p2, p2, p3, p1811, trivial⟩ (by decide +kernel)
theorem p87509 : Nat.Prime 87509 := luc 87509 2 [2, 2, 131, 167] ⟨p2, p2, p131, p167, trivial⟩ (by decide +kernel)
theorem p88007 : Nat.Prime 88007 := luc 88007 5 [2, 79, 557] ⟨p2, p79, p557, trivial⟩ (by decide +kernel)
theorem p88937 : Nat.Prime 88937 := luc 88937 3 [2, 2, 2, 11117] ⟨p2, p2, p2, p11117, trivial⟩ (by decide +kernel)
theorem p92761 : Nat.Prime 92761 := luc 92761 26 [2, 2, 2, 3, 5, 773] ⟨p2, p2, p2, p3, p5, p773, trivial⟩ (by decide +kernel)
theorem p92767 : Nat.Prime 92767 := luc 92767 3 [2, 3, 15461] ⟨p2, p3, p15461, trivial⟩ (by decide +kernel)
theorem p94559 : Nat.Prime 94559 := luc 94559 11 [2, 47279] ⟨p2, p47279, trivial⟩ (by decide +kernel)
theorem p94597 : Nat.Prime 94597 := luc 94597 5 [2, 2, 3, 7883] ⟨p2, p2, p3, p7883, trivial⟩ (by decide +kernel)
theorem p95527 : Nat.Prime 95527 := luc 95527 3 [2, 3, 3, 3, 29, 61] ⟨p2, p3, p3, p3, p29, p61, trivial⟩ (by decide +kernel)
theorem p96337 : Nat.Prime 96337 := luc 96337 5 [2, 2, 2, 2, 3, 3, 3, 223] ⟨p2, p2, p2, p2, p3, p3, p3, p223, trivial⟩ (by decide +kernel)
theorem p96821 : Nat.Prime 96821 := luc 96821 2 [2, 2, 5, 47, 103] ⟨p2, p2, p5, p47, p103, trivial⟩ (by decide +kernel)
theorem p97687 : Nat.Prime 97687 := luc 97687 5 [2, 3, 3, 3, 3, 3, 3, 67] ⟨p2, p3, p3, p3, p3, p3, p3, p67, trivial⟩ (by decide +kernel)
theorem p97987 : Nat.Prime 97987 := luc 97987 2 [2, 3, 7, 2333] ⟨p2, p3, p7, p2333, trivial⟩ (by decide +kernel)
theorem p98443 : Nat.Prime 98443 := luc 98443 2 [2, 3, 3, 3, 1823] ⟨p2, p3, p3, p3, p1823, trivial⟩ (by decide +kernel)
theorem p99259 : Nat.Prime 99259 := luc 99259 2 [2, 3, 71, 233] ⟨p2, p3, p71, p233, trivial⟩ (by decide +kernel)
theorem p100297 : Nat.Prime 100297 := luc 100297 13 [2, 2, 2, 3, 3, 7, 199] ⟨p2, p2, p2, p3, p3, p7, p199, trivial⟩ (by decide +kernel)
theorem p100393 : Nat.Prime 100393 := luc 100393 5 [2, 2, 2, 3, 47, 89] ⟨p2, p2, p2, p3, p47, p89, trivial⟩ (by decide +kernel)
theorem p100519 : Nat.Prime 100519 := luc 100519 6 [2, 3, 11, 1523] ⟨p2, p3, p11, p1523, trivial⟩ (by decide +kernel)
theorem p100703 : Nat.Prime 100703 := luc 100703 5 [2, 7, 7193] ⟨p2, p7, p7193, trivial⟩ (by decide +kernel)
theorem p100829 : Nat.Prime 100829 := luc 100829 2 [2, 2, 7, 13, 277] ⟨p2, p2, p7, p13, p277, trivial⟩ (by decide +kernel)
theorem p100927 : Nat.Prime 100927 := luc 100927 3 [2, 3, 3, 3, 3, 7, 89] ⟨p2, p3, p3, p3, p3, p7, p89, trivial⟩ (by decide +kernel)
theorem p101419 : Nat.Prime 101419 := luc 101419 2 [2, 3, 16903] ⟨p2, p3, p16903, trivial⟩ (by decide +kernel)
theorem p101603 : Nat.Prime 101603 := luc 101603 2 [2, 37, 1373] ⟨p2, p37, p1373, trivial⟩ (by decide +kernel)
theorem p102317 : Nat.Prime 102317 := luc 102317 2 [2, 2, 25579] ⟨p2, p2, p25579, trivial⟩ (by decide +kernel)
theorem p102911 : Nat.Prime 102911 := luc 102911 7 [2, 5, 41, 251] ⟨p2, p5, p41, p251, trivial⟩ (by decide +kernel)
theorem p103141 : Nat.Prime 103141 := luc 103141 6 [2, 2, 3, 3, 3, 5, 191] ⟨p2, p2, p3, p3, p3, p5, p191, trivial⟩ (by decide +kernel)
theorem p105613 : Nat.Prime 105613 := luc 105613 2 [2, 2, 3, 13, 677] ⟨p2, p2, p3, p13, p677, trivial⟩ (by decide +kernel)
theorem p105953 : Nat.Prime 105953 := luc 105953 3 [2, 2, 2, 2, 2, 7, 11, 43] ⟨p2, p2, p2, p2, p2, p7, p11, p43, trivial⟩ (by decide +kernel)
theorem p110261 : Nat.Prime 110261 := luc 110261 2 [2, 2, 5, 37, 149] ⟨p2, p2, p5, p37, p149, trivial⟩ (by decide +kernel)
theorem p110597 : Nat.Prime 110597 := luc 110597 2 [2, 2, 43, 643] ⟨p2, p2, p43, p643, trivial⟩ (by decide +kernel)
theorem p112459 : Nat.Prime 112459 := luc 112459 2 [2, 3, 18743] ⟨p2, p3, p18743, trivial⟩ (by decide +kernel)
theorem p113111 : Nat.Prime 113111 := luc 113111 11 [2, 5, 11311] ⟨p2, p5, p11311, trivial⟩ (by decide +kernel)
theorem p113501 : Nat.Prime 113501 := luc 113501 2 [2, 2, 5, 5, 5, 227] ⟨p2, p2, p5, p5, p5, p227, trivial⟩ (by decide +kernel)
theorem p114691 : Nat.Prime 114691 := luc 114691 2 [2, 3, 5, 3823] ⟨p2, p3, p5, p3823, trivial⟩ (by decide +kernel)
theorem p117529 : Nat.Prime 117529 := luc 117529 7 [2, 2, 2, 3, 59, 83] ⟨p2, p2, p2, p3, p59, p83, trivial⟩ (by decide +kernel)
theorem p117763 : Nat.Prime 117763 := luc 117763 2 [2, 3, 19, 1033] ⟨p2, p3, p19, p1033, trivial⟩ (by decide +kernel)
theorem p118661 : Nat.Prime 118661 := luc 118661 2 [2, 2, 5, 17, 349] ⟨p2, p2, p5, p17, p349, trivial⟩ (by decide +kernel)
theorem p118757 : Nat.Prime 118757 := luc 118757 2 [2, 2, 11, 2699] ⟨p2, p2, p11, p2699, trivial⟩ (by decide +kernel)
theorem p119489 : Nat.Prime 119489 := luc 119489 3 [2, 2, 2, 2, 2, 2, 1867] ⟨p2, p2, p2, p2, p2, p2, p1867, trivial⟩ (by decide +kernel)
theorem p125053 : Nat.Prime 125053 := luc 125053 6 [2, 2, 3, 17, 613] ⟨p2, p2, p3, p17, p613, trivial⟩ (by decide +kernel)
theorem p125669 : Nat.Prime 125669 := luc 125669 2 [2, 2, 89, 353] ⟨p2, p2, p89, p353, trivial⟩ (by decide +kernel)
theorem p128837 : Nat.Prime 128837 := luc 128837 2 [2, 2, 31, 1039] ⟨p2, p2, p31, p1039, trivial⟩ (by decide +kernel)
theorem p131111 : Nat.Prime 131111 := luc 131111 13 [2, 5, 7, 1873] ⟨p2, p5, p7, p1873, trivial⟩ (by decide +kernel)
theorem p131267 : Nat.Prime 131267 := luc 131267 2 [2, 65633] ⟨p2, p65633, trivial⟩ (by decide +kernel)
theorem p132637 : Nat.Prime 132637 := luc 132637 2 [2, 2, 3, 7, 1579] ⟨p2, p2, p3, p7, p1579, trivial⟩ (by decide +kernel)
theorem p133351 : Nat.Prime 133351 := luc 133351 3 [2, 3, 5, 5, 7, 127] ⟨p2, p3, p5, p5, p7, p127, trivial⟩ (by decide +kernel)
theorem p134293 : Nat.Prime 134293 := luc 134293 7 [2, 2, 3, 19, 19, 31] ⟨p2, p2, p3, p19, p19, p31, trivial⟩ (by decide +kernel)
theorem p134371 : Nat.Prime 134371 := luc 134371 2 [2, 3, 3, 5, 1493] ⟨p2, p3, p3, p5, p1493, trivial⟩ (by decide +kernel)
theorem p137183 : Nat.Prime 137183 := luc 137183 5 [2, 113, 607] ⟨p2, p113, p607, trivial⟩ (by decide +kernel)
theorem p138181 : Nat.Prime 138181 := luc 138181 2 [2, 2, 3, 5, 7, 7, 47] ⟨p2, p2, p3, p5, p7, p7, p47, trivial⟩ (by decide +kernel)
theorem p139813 : Nat.Prime 139813 := luc 139813 5 [2, 2, 3, 61, 191] ⟨p2, p2, p3, p61, p191, trivial⟩ (by decide +kernel)
theorem p142157 : Nat.Prime 142157 := luc 142157 2 [2, 2, 7, 5077] ⟨p2, p2, p7, p5077, trivial⟩ (by decide +kernel)
theorem p143807 : Nat.Prime 143807 := luc 143807 5 [2, 13, 5531] ⟨p2, p13, p5531, trivial⟩ (by decide +kernel)
theorem p144839 : Nat.Prime 144839 := luc 144839 7 [2, 139, 521] ⟨p2, p139, p521, trivial⟩ (by decide +kernel)
theorem p144967 : Nat.Prime 144967 := luc 144967 3 [2, 3, 37, 653] ⟨p2, p3, p37, p653, trivial⟩ (by decide +kernel)
theorem p145709 : Nat.Prime 145709 := luc 145709 2 [2, 2, 73, 499] ⟨p2, p2, p73, p499, trivial⟩ (by decide +kernel)
theorem p147571 : Nat.Prime 147571 := luc 147571 2 [2, 3, 5, 4919] ⟨p2, p3, p5, p4919, trivial⟩ (by decide +kernel)
theorem p148079 : Nat.Prime 148079 := luc 148079 7 [2, 7, 7, 1511] ⟨p2, p7, p7, p1511, trivial⟩ (by decide +kernel)
theorem p149899 : Nat.Prime 149899 := luc 149899 2 [2, 3, 7, 43, 83] ⟨p2, p3, p7, p43, p83, trivial⟩ (by decide +kernel)
theorem p151579 : Nat.Prime 151579 := luc 151579 2 [2, 3, 3, 3, 7, 401] ⟨p2, p3, p3, p3, p7, p401, trivial⟩ (by decide +kernel)
theorem p151643 : Nat.Prime 151643 := luc 151643 2 [2, 75821] ⟨p2, p75821, trivial⟩ (by decide +kernel)
theorem p152041 : Nat.Prime 152041 := luc 152041 11 [2, 2, 2, 3, 5, 7, 181] ⟨p2, p2, p2, p3, p5, p7, p181, trivial⟩ (by decide +kernel)
theorem p152657 : Nat.Prime 152657 := luc 152657 3 [2, 2, 2, 2, 7, 29, 47] ⟨p2, p2, p2, p2, p7, p29, p47, trivial⟩ (by decide +kernel)
theorem p153739 : Nat.Prime 153739 := luc 153739 2 [2, 3, 3, 3, 3, 13, 73] ⟨p2, p3, p3, p3, p3, p13, p73, trivial⟩ (by decide +kernel)
theorem p154897 : Nat.Prime 154897 := luc 154897 11 [2, 2, 2, 2, 3, 7, 461] ⟨p2, p2, p2, p2, p3, p7, p461, trivial⟩ (by decide +kernel)
theorem p158863 : Nat.Prime 158863 := luc 158863 10 [2, 3, 11, 29, 83] ⟨p2, p3, p11, p29, p83, trivial⟩ (by decide +kernel)
theorem p160243 : Nat.Prime 160243 := luc 160243 14 [2, 3, 17, 1571] ⟨p2, p3, p17, p1571, trivial⟩ (by decide +kernel)
theorem p160481 : Nat.Prime 160481 := luc 160481 3 [2, 2, 2, 2, 2, 5, 17, 59] ⟨p2, p2, p2, p2, p2, p5, p17, p59, trivial⟩ (by decide +kernel)
theorem p162251 : Nat.Prime 162251 := luc 162251 2 [2, 5, 5, 5, 11, 59] ⟨p2, p5, p5, p5, p11, p59, trivial⟩ (by decide +kernel)
theorem p162853 : Nat.Prime 162853 := luc 162853 2 [2, 2, 3, 41, 331] ⟨p2, p2, p3, p41, p331, trivial⟩ (by decide +kernel)
theorem p163847 : Nat.Prime 163847 := luc 163847 5 [2, 17, 61, 79] ⟨p2, p17, p61, p79, trivial⟩ (by decide +kernel)
theorem p168263 : Nat.Prime 168263 := luc 168263 5 [2, 84131] ⟨p2, p84131, trivial⟩ (by decide +kernel)
theorem p175631 : Nat.Prime 175631 := luc 175631 7 [2, 5, 7, 13, 193] ⟨p2, p5, p7, p13, p193, trivial⟩ (by decide +kernel)
theorem p181459 : Nat.Prime 181459 := luc 181459 11 [2, 3, 3, 17, 593] ⟨p2, p3, p3, p17, p593, trivial⟩ (by decide +kernel)
theorem p185221 : Nat.Prime 185221 := luc 185221 2 [2, 2, 3, 3, 3, 5, 7, 7, 7] ⟨p2, p2, p3, p3, p3, p5, p7, p7, p7, trivial⟩ (by decide +kernel)
theorem p185531 : Nat.Prime 185531 := luc 185531 2 [2, 5, 18553] ⟨p2, p5, p18553, trivial⟩ (by decide +kernel)
theorem p186103 : Nat.Prime 186103 := luc 186103 3 [2, 3, 3, 7, 7, 211] ⟨p2, p3, p3, p7, p7, p211, trivial⟩ (by decide +kernel)
theorem p189479 : Nat.Prime 189479 := luc 189479 11 [2, 211, 449] ⟨p2, p211, p449, trivial⟩ (by decide +kernel)
theorem p192949 : Nat.Prime 192949 := luc 192949 2 [2, 2, 3, 7, 2297] ⟨p2, p2, p3, p7, p2297, trivial⟩ (by decide +kernel)
theorem p201829 : Nat.Prime 201829 := luc 201829 6 [2, 2, 3, 11, 11, 139] ⟨p2, p2, p3, p11, p11, p139, trivial⟩ (by decide +kernel)
theorem p204797 : Nat.Prime 204797 := luc 204797 2 [2, 2, 51199] ⟨p2, p2, p51199, trivial⟩ (by decide +kernel)
theorem p205823 : Nat.Prime 205823 := luc 205823 5 [2, 102911] ⟨p2, p102911, trivial⟩ (by decide +kernel)
theorem p207257 : Nat.Prime 207257 := luc 207257 3 [2, 2, 2, 7, 3701] ⟨p2, p2, p2, p7, p3701, trivial⟩ (by decide +kernel)
theorem p207341 : Nat.Prime 207341 := luc 207341 2 [2, 2, 5, 7, 1481] ⟨p2, p2, p5, p7, p1481, trivial⟩ (by decide +kernel)
theorem p207433 : Nat.Prime 207433 := luc 207433 5 [2, 2, 2, 3, 3, 43, 67] ⟨p2, p2, p2, p3, p3, p43, p67, trivial⟩ (by decide +kernel)
theorem p208933 : Nat.Prime 208933 := luc 208933 2 [2, 2, 3, 23, 757] ⟨p2, p2, p3, p23, p757, trivial⟩ (by decide +kernel)
theorem p209063 : Nat.Prime 209063 := luc 209063 5 [2, 7, 109, 137] ⟨p2, p7, p109, p137, trivial⟩ (by decide +kernel)
theorem p210173 : Nat.Prime 210173 := luc 210173 2 [2, 2, 52543] ⟨p2, p2, p52543, trivial⟩ (by decide +kernel)
theorem p213253 : Nat.Prime 213253 := luc 213253 2 [2, 2, 3, 13, 1367] ⟨p2, p2, p3, p13, p1367, trivial⟩ (by decide +kernel)
theorem p219001 : Nat.Prime 219001 := luc 219001 11 [2, 2, 2, 3, 5, 5, 5, 73] ⟨p2, p2, p2, p3, p5, p5, p5, p73, trivial⟩ (by decide +kernel)
theorem p221261 : Nat.Prime 221261 := luc 221261 2 [2, 2, 5, 13, 23, 37] ⟨p2, p2, p5, p13, p23, p37, trivial⟩ (by decide +kernel)
theorem p223061 : Nat.Prime 223061 := luc 223061 2 [2, 2, 5, 19, 587] ⟨p2, p2, p5, p19, p587, trivial⟩ (by decide +kernel)
theorem p225611 : Nat.Prime 225611 := luc 225611 2 [2, 5, 7, 11, 293] ⟨p2, p5, p7, p11, p293, trivial⟩ (by decide +kernel)
theorem p232013 : Nat.Prime 232013 := luc 232013 2 [2, 2, 11, 5273] ⟨p2, p2, p11, p5273, trivial⟩ (by decide +kernel)
theorem p237547 : Nat.Prime 237547 := luc 237547 3 [2, 3, 3, 3, 53, 83] ⟨p2, p3, p3, p3, p53, p83, trivial⟩ (by decide +kernel)
theorem p241069 : Nat.Prime 241069 := luc 241069 2 [2, 2, 3, 20089] ⟨p2, p2, p3, p20089, trivial⟩ (by decide +kernel)
theorem p242729 : Nat.Prime 242729 := luc 242729 3 [2, 2, 2, 30341] ⟨p2, p2, p2, p30341, trivial⟩ (by decide +kernel)
theorem p245039 : Nat.Prime 245039 := luc 245039 7 [2, 17, 7207] ⟨p2, p17, p7207, trivial⟩ (by decide +kernel)
theorem p249517 : Nat.Prime 249517 := luc 249517 2 [2, 2, 3, 3, 29, 239] ⟨p2, p2, p3, p3, p29, p239, trivial⟩ (by decide +kernel)
theorem p251081 : Nat.Prime 251081 := luc 251081 7 [2, 2, 2, 5, 6277] ⟨p2, p2, p2, p5, p6277, trivial⟩ (by decide +kernel)
theorem p257921 : Nat.Prime 257921 := luc 257921 6 [2, 2, 2, 2, 2, 2, 2, 5, 13, 31] ⟨p2, p2, p2, p2, p2, p2, p2, p5, p13, p31, trivial⟩ (by decide +kernel)
theorem p262723 : Nat.Prime 262723 := luc 262723 2 [2, 3, 43787] ⟨p2, p3, p43787, trivial⟩ (by decide +kernel)
theorem p267133 : Nat.Prime 267133 := luc 267133 5 [2, 2, 3, 113, 197] ⟨p2, p2, p3, p113, p197, trivial⟩ (by decide +kernel)
theorem p267401 : Nat.Prime 267401 := luc 267401 3 [2, 2, 2, 5, 5, 7, 191] ⟨p2, p2, p2, p5, p5, p7, p191, trivial⟩ (by decide +kernel)
theorem p271571 : Nat.Prime 271571 := luc 271571 2 [2, 5, 13, 2089] ⟨p2, p5, p13, p2089, trivial⟩ (by decide +kernel)
theorem p271657 : Nat.Prime 271657 := luc 271657 5 [2, 2, 2, 3, 3, 7, 7, 7, 11] ⟨p2, p2, p2, p3, p3, p7, p7, p7, p11, trivial⟩ (by decide +kernel)
theorem p272771 : Nat.Prime 272771 := luc 272771 2 [2, 5, 27277] ⟨p2, p5, p27277, trivial⟩ (by decide +kernel)
theorem p275201 : Nat.Prime 275201 := luc 275201 6 [2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 43] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p5, p5, p43, trivial⟩ (by decide +kernel)
theorem p275911 : Nat.Prime 275911 := luc 275911 23 [2, 3, 5, 17, 541] ⟨p2, p3, p5, p17, p541, trivial⟩ (by decide +kernel)
theorem p277411 : Nat.Prime 277411 := luc 277411 3 [2, 3, 5, 7, 1321] ⟨p2, p3, p5, p7, p1321, trivial⟩ (by decide +kernel)
theorem p277747 : Nat.Prime 277747 := luc 277747 28 [2, 3, 7, 17, 389] ⟨p2, p3, p7, p17, p389, trivial⟩ (by decide +kernel)
theorem p286469 : Nat.Prime 286469 := luc 286469 2 [2, 2, 7, 13, 787] ⟨p2, p2, p7, p13, p787, trivial⟩ (by decide +kernel)
theorem p288551 : Nat.Prime 288551 := luc 288551 14 [2, 5, 5, 29, 199] ⟨p2, p5, p5, p29, p199, trivial⟩ (by decide +kernel)
theorem p295033 : Nat.Prime 295033 := luc 295033 10 [2, 2, 2, 3, 19, 647] ⟨p2, p2, p2, p3, p19, p647, trivial⟩ (by decide +kernel)
theorem p296477 : Nat.Prime 296477 := luc 296477 2 [2, 2, 19, 47, 83] ⟨p2, p2, p19, p47, p83, trivial⟩ (by decide +kernel)
theorem p297019 : Nat.Prime 297019 := luc 297019 2 [2, 3, 3, 29, 569] ⟨p2, p3, p3, p29, p569, trivial⟩ (by decide +kernel)
theorem p298679 : Nat.Prime 298679 := luc 298679 17 [2, 23, 43, 151] ⟨p2, p23, p43, p151, trivial⟩ (by decide +kernel)
theorem p301153 : Nat.Prime 301153 := luc 301153 5 [2, 2, 2, 2, 2, 3, 3137] ⟨p2, p2, p2, p2, p2, p3, p3137, trivial⟩ (by decide +kernel)
theorem p301681 : Nat.Prime 301681 := luc 301681 11 [2, 2, 2, 2, 3, 3, 5, 419] ⟨p2, p2, p2, p2, p3, p3, p5, p419, trivial⟩ (by decide +kernel)
theorem p306139 : Nat.Prime 306139 := luc 306139 11 [2, 3, 7, 37, 197] ⟨p2, p3, p7, p37, p197, trivial⟩ (by decide +kernel)
theorem p309671 : Nat.Prime 309671 := luc 309671 13 [2, 5, 173, 179] ⟨p2, p5, p173, p179, trivial⟩ (by decide +kernel)
theorem p312857 : Nat.Prime 312857 := luc 312857 3 [2, 2, 2, 39107] ⟨p2, p2, p2, p39107, trivial⟩ (by decide +kernel)
theorem p313853 : Nat.Prime 313853 := luc 313853 2 [2, 2, 7, 11, 1019] ⟨p2, p2, p7, p11, p1019, trivial⟩ (by decide +kernel)
theorem p328721 : Nat.Prime 328721 := luc 328721 6 [2, 2, 2, 2, 5, 7, 587] ⟨p2, p2, p2, p2, p5, p7, p587, trivial⟩ (by decide +kernel)
theorem p335527 : Nat.Prime 335527 := luc 335527 5 [2, 3, 55921] ⟨p2, p3, p55921, trivial⟩ (by decide +kernel)
theorem p335689 : Nat.Prime 335689 := luc 335689 11 [2, 2, 2, 3, 71, 197] ⟨p2, p2, p2, p3, p71, p197, trivial⟩ (by decide +kernel)
theorem p336527 : Nat.Prime 336527 := luc 336527 5 [2, 168263] ⟨p2, p168263, trivial⟩ (by decide +kernel)
theorem p338461 : Nat.Prime 338461 := luc 338461 2 [2, 2, 3, 5, 5641] ⟨p2, p2, p3, p5, p5641, trivial⟩ (by decide +kernel)
theorem p344753 : Nat.Prime 344753 := luc 344753 3 [2, 2, 2, 2, 29, 743] ⟨p2, p2, p2, p2, p29, p743, trivial⟩ (by decide +kernel)
theorem p349829 : Nat.Prime 349829 := luc 349829 2 [2, 2, 19, 4603] ⟨p2, p2, p19, p4603, trivial⟩ (by decide +kernel)
theorem p364031 : Nat.Prime 364031 := luc 364031 13 [2, 5, 59, 617] ⟨p2, p5, p59, p617, trivial⟩ (by decide +kernel)
theorem p364853 : Nat.Prime 364853 := luc 364853 2 [2, 2, 53, 1721] ⟨p2, p2, p53, p1721, trivial⟩ (by decide +kernel)
theorem p372473 : Nat.Prime 372473 := luc 372473 3 [2, 2, 2, 46559] ⟨p2, p2, p2, p46559, trivial⟩ (by decide +kernel)
theorem p373717 : Nat.Prime 373717 := luc 373717 5 [2, 2, 3, 3, 7, 1483] ⟨p2, p2, p3, p3, p7, p1483, trivial⟩ (by decide +kernel)
theorem p374741 : Nat.Prime 374741 := luc 374741 2 [2, 2, 5, 41, 457] ⟨p2, p2, p5, p41, p457, trivial⟩ (by decide +kernel)
theorem p379087 : Nat.Prime 379087 := luc 379087 5 [2, 3, 23, 41, 67] ⟨p2, p3, p23, p41, p67, trivial⟩ (by decide +kernel)
theorem p379931 : Nat.Prime 379931 := luc 379931 2 [2, 5, 37993] ⟨p2, p5, p37993, trivial⟩ (by decide +kernel)
theorem p387071 : Nat.Prime 387071 := luc 387071 22 [2, 5, 38707] ⟨p2, p5, p38707, trivial⟩ (by decide +kernel)
theorem p401827 : Nat.Prime 401827 := luc 401827 2 [2, 3, 193, 347] ⟨p2, p3, p193, p347, trivial⟩ (by decide +kernel)
theorem p415861 : Nat.Prime 415861 := luc 415861 2 [2, 2, 3, 5, 29, 239] ⟨p2, p2, p3, p5, p29, p239, trivial⟩ (by decide +kernel)
theorem p416851 : Nat.Prime 416851 := luc 416851 3 [2, 3, 5, 5, 7, 397] ⟨p2, p3, p5, p5, p7, p397, trivial⟩ (by decide +kernel)
theorem p420103 : Nat.Prime 420103 := luc 420103 3 [2, 3, 3, 23339] ⟨p2, p3, p3, p23339, trivial⟩ (by decide +kernel)
theorem p433787 : Nat.Prime 433787 := luc 433787 2 [2, 89, 2437] ⟨p2, p89, p2437, trivial⟩ (by decide +kernel)
theorem p437201 : Nat.Prime 437201 := luc 437201 6 [2, 2, 2, 2, 5, 5, 1093] ⟨p2, p2, p2, p2, p5, p5, p1093, trivial⟩ (by decide +kernel)
theorem p439429 : Nat.Prime 439429 := luc 439429 2 [2, 2, 3, 11, 3329] ⟨p2, p2, p3, p11, p3329, trivial⟩ (by decide +kernel)
theorem p440227 : Nat.Prime 440227 := luc 440227 2 [2, 3, 3, 37, 661] ⟨p2, p3, p3, p37, p661, trivial⟩ (by decide +kernel)
theorem p453269 : Nat.Prime 453269 := luc 453269 2 [2, 2, 47, 2411] ⟨p2, p2, p47, p2411, trivial⟩ (by decide +kernel)
theorem p453907 : Nat.Prime 453907 := luc 453907 2 [2, 3, 3, 151, 167] ⟨p2, p3, p3, p151, p167, trivial⟩ (by decide +kernel)
theorem p454231 : Nat.Prime 454231 := luc 454231 3 [2, 3, 3, 5, 7, 7, 103] ⟨p2, p3, p3, p5, p7, p7, p103, trivial⟩ (by decide +kernel)
theorem p461233 : Nat.Prime 461233 := luc 461233 7 [2, 2, 2, 2, 3, 3, 3203] ⟨p2, p2, p2, p2, p3, p3, p3203, trivial⟩ (by decide +kernel)
theorem p462373 : Nat.Prime 462373 := luc 462373 2 [2, 2, 3, 53, 727] ⟨p2, p2, p3, p53, p727, trivial⟩ (by decide +kernel)
theorem p476143 : Nat.Prime 476143 := luc 476143 5 [2, 3, 79357] ⟨p2, p3, p79357, trivial⟩ (by decide +kernel)
theorem p499397 : Nat.Prime 499397 := luc 499397 2 [2, 2, 19, 6571] ⟨p2, p2, p19, p6571, trivial⟩ (by decide +kernel)
theorem p525893 : Nat.Prime 525893 := luc 525893 2 [2, 2, 73, 1801] ⟨p2, p2, p73, p1801, trivial⟩ (by decide +kernel)
theorem p531637 : Nat.Prime 531637 := luc 531637 5 [2, 2, 3, 7, 6329] ⟨p2, p2, p3, p7, p6329, trivial⟩ (by decide +kernel)
theorem p532751 : Nat.Prime 532751 := luc 532751 13 [2, 5, 5, 5, 2131] ⟨p2, p5, p5, p5, p2131, trivial⟩ (by decide +kernel)
theorem p543859 : Nat.Prime 543859 := luc 543859 7 [2, 3, 7, 23, 563] ⟨p2, p3, p7, p23, p563, trivial⟩ (by decide +kernel)
theorem p548201 : Nat.Prime 548201 := luc 548201 3 [2, 2, 2, 5, 5, 2741] ⟨p2, p2, p2, p5, p5, p2741, trivial⟩ (by decide +kernel)
theorem p548687 : Nat.Prime 548687 := luc 548687 5 [2, 251, 1093] ⟨p2, p251, p1093, trivial⟩ (by decide +kernel)
theorem p553549 : Nat.Prime 553549 := luc 553549 2 [2, 2, 3, 163, 283] ⟨p2, p2, p3, p163, p283, trivial⟩ (by decide +kernel)
theorem p570491 : Nat.Prime 570491 := luc 570491 6 [2, 5, 89, 641] ⟨p2, p5, p89, p641, trivial⟩ (by decide +kernel)
theorem p572179 : Nat.Prime 572179 := luc 572179 2 [2, 3, 47, 2029] ⟨p2, p3, p47, p2029, trivial⟩ (by decide +kernel)
theorem p572939 : Nat.Prime 572939 := luc 572939 2 [2, 286469] ⟨p2, p286469, trivial⟩ (by decide +kernel)
theorem p576341 : Nat.Prime 576341 := luc 576341 2 [2, 2, 5, 28817] ⟨p2, p2, p5, p28817, trivial⟩ (by decide +kernel)
theorem p598007 : Nat.Prime 598007 := luc 598007 5 [2, 19, 15737] ⟨p2, p19, p15737, trivial⟩ (by decide +kernel)
theorem p613903 : Nat.Prime 613903 := luc 613903 3 [2, 3, 102317] ⟨p2, p3, p102317, trivial⟩ (by decide +kernel)
theorem p619589 : Nat.Prime 619589 := luc 619589 2 [2, 2, 154897] ⟨p2, p2, p154897, trivial⟩ (by decide +kernel)
theorem p627961 : Nat.Prime 627961 := luc 627961 7 [2, 2, 2, 3, 5, 5233] ⟨p2, p2, p2, p3, p5, p5233, trivial⟩ (by decide +kernel)
theorem p634597 : Nat.Prime 634597 := luc 634597 5 [2, 2, 3, 52883] ⟨p2, p2, p3, p52883, trivial⟩ (by decide +kernel)
theorem p640973 : Nat.Prime 640973 := luc 640973 2 [2, 2, 160243] ⟨p2, p2, p160243, trivial⟩ (by decide +kernel)
theorem p667487 : Nat.Prime 667487 := luc 667487 5 [2, 83, 4021] ⟨p2, p83, p4021, trivial⟩ (by decide +kernel)
theorem p671921 : Nat.Prime 671921 := luc 671921 6 [2, 2, 2, 2, 5, 37, 227] ⟨p2, p2, p2, p2, p5, p37, p227, trivial⟩ (by decide +kernel)
theorem p685393 : Nat.Prime 685393 := luc 685393 13 [2, 2, 2, 2, 3, 109, 131] ⟨p2, p2, p2, p2, p3, p109, p131, trivial⟩ (by decide +kernel)
theorem p688147 : Nat.Prime 688147 := luc 688147 2 [2, 3, 114691] ⟨p2, p3, p114691, trivial⟩ (by decide +kernel)
theorem p692281 : Nat.Prime 692281 := luc 692281 11 [2, 2, 2, 3, 3, 3, 5, 641] ⟨p2, p2, p2, p3, p3, p3, p5, p641, trivial⟩ (by decide +kernel)
theorem p697757 : Nat.Prime 697757 := luc 697757 2 [2, 2, 19, 9181] ⟨p2, p2, p19, p9181, trivial⟩ (by decide +kernel)
theorem p705017 : Nat.Prime 705017 := luc 705017 3 [2, 2, 2, 13, 6779] ⟨p2, p2, p2, p13, p6779, trivial⟩ (by decide +kernel)
theorem p709351 : Nat.Prime 709351 := luc 709351 3 [2, 3, 5, 5, 4729] ⟨p2, p3, p5, p5, p4729, trivial⟩ (by decide +kernel)
theorem p718723 : Nat.Prime 718723 := luc 718723 3 [2, 3, 3, 39929] ⟨p2, p3, p3, p39929, trivial⟩ (by decide +kernel)
theorem p734189 : Nat.Prime 734189 := luc 734189 2 [2, 2, 7, 13, 2017] ⟨p2, p2, p7, p13, p2017, trivial⟩ (by decide +kernel)
theorem p759313 : Nat.Prime 759313 := luc 759313 5 [2, 2, 2, 2, 3, 3, 5273] ⟨p2, p2, p2, p2, p3, p3, p5273, trivial⟩ (by decide +kernel)
theorem p773023 : Nat.Prime 773023 := luc 773023 3 [2, 3, 128837] ⟨p2, p3, p128837, trivial⟩ (by decide +kernel)
theorem p774143 : Nat.Prime 774143 := luc 774143 5 [2, 387071] ⟨p2, p387071, trivial⟩ (by decide +kernel)
theorem p780931 : Nat.Prime 780931 := luc 780931 2 [2, 3, 3, 5, 8677] ⟨p2, p3, p3, p5, p8677, trivial⟩ (by decide +kernel)
theorem p792709 : Nat.Prime 792709 := luc 792709 2 [2, 2, 3, 7, 9437] ⟨p2, p2, p3, p7, p9437, trivial⟩ (by decide +kernel)
theorem p793633 : Nat.Prime 793633 := luc 793633 5 [2, 2, 2, 2, 2, 3, 7, 1181] ⟨p2, p2, p2, p2, p2, p3, p7, p1181, trivial⟩ (by decide +kernel)
theorem p829733 : Nat.Prime 829733 := luc 829733 2 [2, 2, 207433] ⟨p2, p2, p207433, trivial⟩ (by decide +kernel)
theorem p858269 : Nat.Prime 858269 := luc 858269 2 [2, 2, 19, 23, 491] ⟨p2, p2, p19, p23, p491, trivial⟩ (by decide +kernel)
theorem p874403 : Nat.Prime 874403 := luc 874403 2 [2, 437201] ⟨p2, p437201, trivial⟩ (by decide +kernel)
theorem p882367 : Nat.Prime 882367 := luc 882367 6 [2, 3, 199, 739] ⟨p2, p3, p199, p739, trivial⟩ (by decide +kernel)
theorem p888781 : Nat.Prime 888781 := luc 888781 2 [2, 2, 3, 5, 14813] ⟨p2, p2, p3, p5, p14813, trivial⟩ (by decide +kernel)
theorem p898153 : Nat.Prime 898153 := luc 898153 5 [2, 2, 2, 3, 37423] ⟨p2, p2, p2, p3, p37423, trivial⟩ (by decide +kernel)
theorem p902357 : Nat.Prime 902357 := luc 902357 3 [2, 2, 7, 13, 37, 67] ⟨p2, p2, p7, p13, p37, p67, trivial⟩ (by decide +kernel)
theorem p909691 : Nat.Prime 909691 := luc 909691 10 [2, 3, 5, 30323] ⟨p2, p3, p5, p30323, trivial⟩ (by decide +kernel)
theorem p909859 : Nat.Prime 909859 := luc 909859 2 [2, 3, 151643] ⟨p2, p3, p151643, trivial⟩ (by decide +kernel)
theorem p928307 : Nat.Prime 928307 := luc 928307 2 [2, 59, 7867] ⟨p2, p59, p7867, trivial⟩ (by decide +kernel)
theorem p934319 : Nat.Prime 934319 := luc 934319 11 [2, 7, 11, 6067] ⟨p2, p7, p11, p6067, trivial⟩ (by decide +kernel)
theorem p948907 : Nat.Prime 948907 := luc 948907 5 [2, 3, 3, 7, 17, 443] ⟨p2, p3, p3, p7, p17, p443, trivial⟩ (by decide +kernel)
theorem p992591 : Nat.Prime 992591 := luc 992591 17 [2, 5, 99259] ⟨p2, p5, p99259, trivial⟩ (by decide +kernel)
theorem p996253 : Nat.Prime 996253 := luc 996253 2 [2, 2, 3, 61, 1361] ⟨p2, p2, p3, p61, p1361, trivial⟩ (by decide +kernel)
theorem p1003931 : Nat.Prime 1003931 := luc 1003931 2 [2, 5, 100393] ⟨p2, p5, p100393, trivial⟩ (by decide +kernel)
theorem p1005679 : Nat.Prime 1005679 := luc 1005679 6 [2, 3, 3, 55871] ⟨p2, p3, p3, p55871, trivial⟩ (by decide +kernel)
theorem p1025659 : Nat.Prime 1025659 := luc 1025659 10 [2, 3, 3, 19, 2999] ⟨p2, p3, p3, p19, p2999, trivial⟩ (by decide +kernel)
theorem p1061227 : Nat.Prime 1061227 := luc 1061227 3 [2, 3, 3, 19, 29, 107] ⟨p2, p3, p3, p19, p29, p107, trivial⟩ (by decide +kernel)
theorem p1076587 : Nat.Prime 1076587 := luc 1076587 2 [2, 3, 7, 25633] ⟨p2, p3, p7, p25633, trivial⟩ (by decide +kernel)
theorem p1093357 : Nat.Prime 1093357 := luc 1093357 5 [2, 2, 3, 3, 11, 11, 251] ⟨p2, p2, p3, p3, p11, p11, p251, trivial⟩ (by decide +kernel)
theorem p1096219 : Nat.Prime 1096219 := luc 1096219 2 [2, 3, 3, 60901] ⟨p2, p3, p3, p60901, trivial⟩ (by decide +kernel)
theorem p1099223 : Nat.Prime 1099223 := luc 1099223 5 [2, 71, 7741] ⟨p2, p71, p7741, trivial⟩ (by decide +kernel)
theorem p1113257 : Nat.Prime 1113257 := luc 1113257 3 [2, 2, 2, 37, 3761] ⟨p2, p2, p2, p37, p3761, trivial⟩ (by decide +kernel)
theorem p1135451 : Nat.Prime 1135451 := luc 1135451 2 [2, 5, 5, 22709] ⟨p2, p5, p5, p22709, trivial⟩ (by decide +kernel)
theorem p1150957 : Nat.Prime 1150957 := luc 1150957 2 [2, 2, 3, 3, 3, 10657] ⟨p2, p2, p3, p3, p3, p10657, trivial⟩ (by decide +kernel)
theorem p1179329 : Nat.Prime 1179329 := luc 1179329 3 [2, 2, 2, 2, 2, 2, 18427] ⟨p2, p2, p2, p2, p2, p2, p18427, trivial⟩ (by decide +kernel)
theorem p1198363 : Nat.Prime 1198363 := luc 1198363 2 [2, 3, 11, 67, 271] ⟨p2, p3, p11, p67, p271, trivial⟩ (by decide +kernel)
theorem p1206323 : Nat.Prime 1206323 := luc 1206323 2 [2, 13, 13, 43, 83] ⟨p2, p13, p13, p43, p83, trivial⟩ (by decide +kernel)
theorem p1288891 : Nat.Prime 1288891 := luc 1288891 3 [2, 3, 3, 5, 14321] ⟨p2, p3, p3, p5, p14321, trivial⟩ (by decide +kernel)
theorem p1333511 : Nat.Prime 1333511 := luc 1333511 14 [2, 5, 133351] ⟨p2, p5, p133351, trivial⟩ (by decide +kernel)
theorem p1353329 : Nat.Prime 1353329 := luc 1353329 3 [2, 2, 2, 2, 41, 2063] ⟨p2, p2, p2, p2, p41, p2063, trivial⟩ (by decide +kernel)
theorem p1357901 : Nat.Prime 1357901 := luc 1357901 2 [2, 2, 5, 5, 37, 367] ⟨p2, p2, p5, p5, p37, p367, trivial⟩ (by decide +kernel)
theorem p1363837 : Nat.Prime 1363837 := luc 1363837 5 [2, 2, 3, 89, 1277] ⟨p2, p2, p3, p89, p1277, trivial⟩ (by decide +kernel)
theorem p1367501 : Nat.Prime 1367501 := luc 1367501 2 [2, 2, 5, 5, 5, 5, 547] ⟨p2, p2, p5, p5, p5, p5, p547, trivial⟩ (by decide +kernel)
theorem p1402231 : Nat.Prime 1402231 := luc 1402231 6 [2, 3, 5, 43, 1087] ⟨p2, p3, p5, p43, p1087, trivial⟩ (by decide +kernel)
theorem p1407551 : Nat.Prime 1407551 := luc 1407551 26 [2, 5, 5, 28151] ⟨p2, p5, p5, p28151, trivial⟩ (by decide +kernel)
theorem p1416997 : Nat.Prime 1416997 := luc 1416997 2 [2, 2, 3, 3, 7, 5623] ⟨p2, p2, p3, p3, p7, p5623, trivial⟩ (by decide +kernel)
theorem p1437011 : Nat.Prime 1437011 := luc 1437011 2 [2, 5, 17, 79, 107] ⟨p2, p5, p17, p79, p107, trivial⟩ (by decide +kernel)
theorem p1450429 : Nat.Prime 1450429 := luc 1450429 6 [2, 2, 3, 7, 31, 557] ⟨p2, p2, p3, p7, p31, p557, trivial⟩ (by decide +kernel)
theorem p1502161 : Nat.Prime 1502161 := luc 1502161 26 [2, 2, 2, 2, 3, 5, 11, 569] ⟨p2, p2, p2, p2, p3, p5, p11, p569, trivial⟩ (by decide +kernel)
theorem p1507171 : Nat.Prime 1507171 := luc 1507171 2 [2, 3, 5, 7, 7177] ⟨p2, p3, p5, p7, p7177, trivial⟩ (by decide +kernel)
theorem p1557551 : Nat.Prime 1557551 := luc 1557551 7 [2, 5, 5, 31151] ⟨p2, p5, p5, p31151, trivial⟩ (by decide +kernel)
theorem p1596061 : Nat.Prime 1596061 := luc 1596061 10 [2, 2, 3, 3, 5, 8867] ⟨p2, p2, p3, p3, p5, p8867, trivial⟩ (by decide +kernel)
theorem p1613981 : Nat.Prime 1613981 := luc 1613981 2 [2, 2, 5, 17, 47, 101] ⟨p2, p2, p5, p17, p47, p101, trivial⟩ (by decide +kernel)
theorem p1629427 : Nat.Prime 1629427 := luc 1629427 3 [2, 3, 271571] ⟨p2, p3, p271571, trivial⟩ (by decide +kernel)
theorem p1633243 : Nat.Prime 1633243 := luc 1633243 2 [2, 3, 13, 20939] ⟨p2, p3, p13, p20939, trivial⟩ (by decide +kernel)
theorem p1636627 : Nat.Prime 1636627 := luc 1636627 2 [2, 3, 272771] ⟨p2, p3, p272771, trivial⟩ (by decide +kernel)
theorem p1662593 : Nat.Prime 1662593 := luc 1662593 3 [2, 2, 2, 2, 2, 2, 2, 31, 419] ⟨p2, p2, p2, p2, p2, p2, p2, p31, p419, trivial⟩ (by decide +kernel)
theorem p1845559 : Nat.Prime 1845559 := luc 1845559 3 [2, 3, 3, 3, 11, 13, 239] ⟨p2, p3, p3, p3, p11, p13, p239, trivial⟩ (by decide +kernel)
theorem p1849493 : Nat.Prime 1849493 := luc 1849493 2 [2, 2, 462373] ⟨p2, p2, p462373, trivial⟩ (by decide +kernel)
theorem p1883699 : Nat.Prime 1883699 := luc 1883699 2 [2, 19, 19, 2609] ⟨p2, p19, p19, p2609, trivial⟩ (by decide +kernel)
theorem p1884209 : Nat.Prime 1884209 := luc 1884209 3 [2, 2, 2, 2, 117763] ⟨p2, p2, p2, p2, p117763, trivial⟩ (by decide +kernel)
theorem p1988729 : Nat.Prime 1988729 := luc 1988729 3 [2, 2, 2, 7, 17, 2089] ⟨p2, p2, p2, p7, p17, p2089, trivial⟩ (by decide +kernel)
theorem p1994299 : Nat.Prime 1994299 := luc 1994299 3 [2, 3, 379, 877] ⟨p2, p3, p379, p877, trivial⟩ (by decide +kernel)
theorem p2024339 : Nat.Prime 2024339 := luc 2024339 2 [2, 67, 15107] ⟨p2, p67, p15107, trivial⟩ (by decide +kernel)
theorem p2027117 : Nat.Prime 2027117 := luc 2027117 2 [2, 2, 7, 13, 5569] ⟨p2, p2, p7, p13, p5569, trivial⟩ (by decide +kernel)
theorem p2094737 : Nat.Prime 2094737 := luc 2094737 3 [2, 2, 2, 2, 7, 59, 317] ⟨p2, p2, p2, p2, p7, p59, p317, trivial⟩ (by decide +kernel)
theorem p2115523 : Nat.Prime 2115523 := luc 2115523 2 [2, 3, 3, 117529] ⟨p2, p3, p3, p117529, trivial⟩ (by decide +kernel)
theorem p2122193 : Nat.Prime 2122193 := luc 2122193 3 [2, 2, 2, 2, 132637] ⟨p2, p2, p2, p2, p132637, trivial⟩ (by decide +kernel)
theorem p2154727 : Nat.Prime 2154727 := luc 2154727 3 [2, 3, 3, 7, 7, 7, 349] ⟨p2, p3, p3, p7, p7, p7, p349, trivial⟩ (by decide +kernel)
theorem p2184187 : Nat.Prime 2184187 := luc 2184187 2 [2, 3, 364031] ⟨p2, p3, p364031, trivial⟩ (by decide +kernel)
theorem p2222653 : Nat.Prime 2222653 := luc 2222653 5 [2, 2, 3, 185221] ⟨p2, p2, p3, p185221, trivial⟩ (by decide +kernel)
theorem p2226373 : Nat.Prime 2226373 := luc 2226373 2 [2, 2, 3, 185531] ⟨p2, p2, p3, p185531, trivial⟩ (by decide +kernel)
theorem p2237009 : Nat.Prime 2237009 := luc 2237009 3 [2, 2, 2, 2, 139813] ⟨p2, p2, p2, p2, p139813, trivial⟩ (by decide +kernel)
theorem p2243669 : Nat.Prime 2243669 := luc 2243669 2 [2, 2, 7, 227, 353] ⟨p2, p2, p7, p227, p353, trivial⟩ (by decide +kernel)
theorem p2275667 : Nat.Prime 2275667 := luc 2275667 2 [2, 23, 61, 811] ⟨p2, p23, p61, p811, trivial⟩ (by decide +kernel)
theorem p2396353 : Nat.Prime 2396353 := luc 2396353 5 [2, 2, 2, 2, 2, 2, 3, 7, 1783] ⟨p2, p2, p2, p2, p2, p2, p3, p7, p1783, trivial⟩ (by decide +kernel)
theorem p2525753 : Nat.Prime 2525753 := luc 2525753 3 [2, 2, 2, 239, 1321] ⟨p2, p2, p2, p239, p1321, trivial⟩ (by decide +kernel)
theorem p2678873 : Nat.Prime 2678873 := luc 2678873 3 [2, 2, 2, 7, 47837] ⟨p2, p2, p2, p7, p47837, trivial⟩ (by decide +kernel)
theorem p2857199 : Nat.Prime 2857199 := luc 2857199 7 [2, 23, 179, 347] ⟨p2, p23, p179, p347, trivial⟩ (by decide +kernel)
theorem p2890091 : Nat.Prime 2890091 := luc 2890091 6 [2, 5, 7, 19, 41, 53] ⟨p2, p5, p7, p19, p41, p53, trivial⟩ (by decide +kernel)
theorem p2914883 : Nat.Prime 2914883 := luc 2914883 2 [2, 23, 63367] ⟨p2, p23, p63367, trivial⟩ (by decide +kernel)
theorem p2936183 : Nat.Prime 2936183 := luc 2936183 5 [2, 181, 8111] ⟨p2, p181, p8111, trivial⟩ (by decide +kernel)
theorem p2950151 : Nat.Prime 2950151 := luc 2950151 7 [2, 5, 5, 7, 8429] ⟨p2, p5, p5, p7, p8429, trivial⟩ (by decide +kernel)
theorem p2951027 : Nat.Prime 2951027 := luc 2951027 2 [2, 13, 113501] ⟨p2, p13, p113501, trivial⟩ (by decide +kernel)
theorem p3002089 : Nat.Prime 3002089 := luc 3002089 11 [2, 2, 2, 3, 43, 2909] ⟨p2, p2, p2, p3, p43, p2909, trivial⟩ (by decide +kernel)
theorem p3027811 : Nat.Prime 3027811 := luc 3027811 2 [2, 3, 5, 100927] ⟨p2, p3, p5, p100927, trivial⟩ (by decide +kernel)
theorem p3056593 : Nat.Prime 3056593 := luc 3056593 5 [2, 2, 2, 2, 3, 7, 11, 827] ⟨p2, p2, p2, p2, p3, p7, p11, p827, trivial⟩ (by decide +kernel)
theorem p3092093 : Nat.Prime 3092093 := luc 3092093 2 [2, 2, 773023] ⟨p2, p2, p773023, trivial⟩ (by decide +kernel)
theorem p3169451 : Nat.Prime 3169451 := luc 3169451 2 [2, 5, 5, 63389] ⟨p2, p5, p5, p63389, trivial⟩ (by decide +kernel)
theorem p3254813 : Nat.Prime 3254813 := luc 3254813 3 [2, 2, 11, 73973] ⟨p2, p2, p11, p73973, trivial⟩ (by decide +kernel)
theorem p3257297 : Nat.Prime 3257297 := luc 3257297 5 [2, 2, 2, 2, 7, 127, 229] ⟨p2, p2, p2, p2, p7, p127, p229, trivial⟩ (by decide +kernel)
theorem p3346961 : Nat.Prime 3346961 := luc 3346961 3 [2, 2, 2, 2, 5, 17, 23, 107] ⟨p2, p2, p2, p2, p5, p17, p23, p107, trivial⟩ (by decide +kernel)
theorem p3381269 : Nat.Prime 3381269 := luc 3381269 2 [2, 2, 11, 76847] ⟨p2, p2, p11, p76847, trivial⟩ (by decide +kernel)
theorem p3584149 : Nat.Prime 3584149 := luc 3584149 2 [2, 2, 3, 298679] ⟨p2, p2, p3, p298679, trivial⟩ (by decide +kernel)
theorem p3592613 : Nat.Prime 3592613 := luc 3592613 2 [2, 2, 898153] ⟨p2, p2, p898153, trivial⟩ (by decide +kernel)
theorem p3617711 : Nat.Prime 3617711 := luc 3617711 11 [2, 5, 109, 3319] ⟨p2, p5, p109, p3319, trivial⟩ (by decide +kernel)
theorem p3747307 : Nat.Prime 3747307 := luc 3747307 2 [2, 3, 113, 5527] ⟨p2, p3, p113, p5527, trivial⟩ (by decide +kernel)
theorem p3751591 : Nat.Prime 3751591 := luc 3751591 14 [2, 3, 5, 125053] ⟨p2, p3, p5, p125053, trivial⟩ (by decide +kernel)
theorem p3832403 : Nat.Prime 3832403 := luc 3832403 2 [2, 7, 457, 599] ⟨p2, p7, p457, p599, trivial⟩ (by decide +kernel)
theorem p3882649 : Nat.Prime 3882649 := luc 3882649 23 [2, 2, 2, 3, 7, 11, 11, 191] ⟨p2, p2, p2, p3, p7, p11, p11, p191, trivial⟩ (by decide +kernel)
theorem p3947023 : Nat.Prime 3947023 := luc 3947023 5 [2, 3, 3, 3, 19, 3847] ⟨p2, p3, p3, p3, p19, p3847, trivial⟩ (by decide +kernel)
theorem p4015367 : Nat.Prime 4015367 := luc 4015367 5 [2, 17, 17, 6947] ⟨p2, p17, p17, p6947, trivial⟩ (by decide +kernel)
theorem p4048679 : Nat.Prime 4048679 := luc 4048679 13 [2, 2024339] ⟨p2, p2024339, trivial⟩ (by decide +kernel)
theorem p4153687 : Nat.Prime 4153687 := luc 4153687 5 [2, 3, 692281] ⟨p2, p3, p692281, trivial⟩ (by decide +kernel)
theorem p4237501 : Nat.Prime 4237501 := luc 4237501 2 [2, 2, 3, 5, 5, 5, 5, 5, 113] ⟨p2, p2, p3, p5, p5, p5, p5, p5, p113, trivial⟩ (by decide +kernel)
theorem p4305953 : Nat.Prime 4305953 := luc 4305953 3 [2, 2, 2, 2, 2, 7, 47, 409] ⟨p2, p2, p2, p2, p2, p7, p47, p409, trivial⟩ (by decide +kernel)
theorem p4332973 : Nat.Prime 4332973 := luc 4332973 5 [2, 2, 3, 7, 7, 7369] ⟨p2, p2, p3, p7, p7, p7369, trivial⟩ (by decide +kernel)
theorem p4339243 : Nat.Prime 4339243 := luc 4339243 2 [2, 3, 3, 241069] ⟨p2, p3, p3, p241069, trivial⟩ (by decide +kernel)
theorem p4364449 : Nat.Prime 4364449 := luc 4364449 7 [2, 2, 2, 2, 2, 3, 11, 4133] ⟨p2, p2, p2, p2, p2, p3, p11, p4133, trivial⟩ (by decide +kernel)
theorem p4416133 : Nat.Prime 4416133 := luc 4416133 2 [2, 2, 3, 7, 19, 2767] ⟨p2, p2, p3, p7, p19, p2767, trivial⟩ (by decide +kernel)
theorem p4440239 : Nat.Prime 4440239 := luc 4440239 11 [2, 11, 201829] ⟨p2, p11, p201829, trivial⟩ (by decide +kernel)
theorem p4459711 : Nat.Prime 4459711 := luc 4459711 3 [2, 3, 5, 61, 2437] ⟨p2, p3, p5, p61, p2437, trivial⟩ (by decide +kernel)
theorem p4579711 : Nat.Prime 4579711 := luc 4579711 3 [2, 3, 5, 152657] ⟨p2, p3, p5, p152657, trivial⟩ (by decide +kernel)
theorem p4656989 : Nat.Prime 4656989 := luc 4656989 2 [2, 2, 7, 59, 2819] ⟨p2, p2, p7, p59, p2819, trivial⟩ (by decide +kernel)
theorem p4690801 : Nat.Prime 4690801 := luc 4690801 7 [2, 2, 2, 2, 3, 3, 5, 5, 1303] ⟨p2, p2, p2, p2, p3, p3, p5, p5, p1303, trivial⟩ (by decide +kernel)
theorem p4727089 : Nat.Prime 4727089 := luc 4727089 14 [2, 2, 2, 2, 3, 3, 17, 1931] ⟨p2, p2, p2, p2, p3, p3, p17, p1931, trivial⟩ (by decide +kernel)
theorem p4784057 : Nat.Prime 4784057 := luc 4784057 3 [2, 2, 2, 598007] ⟨p2, p2, p2, p598007, trivial⟩ (by decide +kernel)
theorem p4854581 : Nat.Prime 4854581 := luc 4854581 2 [2, 2, 5, 242729] ⟨p2, p2, p5, p242729, trivial⟩ (by decide +kernel)
theorem p4904563 : Nat.Prime 4904563 := luc 4904563 2 [2, 3, 13, 227, 277] ⟨p2, p3, p13, p227, p277, trivial⟩ (by decide +kernel)
theorem p4990091 : Nat.Prime 4990091 := luc 4990091 2 [2, 5, 7, 71287] ⟨p2, p5, p7, p71287, trivial⟩ (by decide +kernel)
theorem p5305667 : Nat.Prime 5305667 := luc 5305667 2 [2, 17, 29, 5381] ⟨p2, p17, p29, p5381, trivial⟩ (by decide +kernel)
theorem p5317217 : Nat.Prime 5317217 := luc 5317217 3 [2, 2, 2, 2, 2, 89, 1867] ⟨p2, p2, p2, p2, p2, p89, p1867, trivial⟩ (by decide +kernel)
theorem p5332687 : Nat.Prime 5332687 := luc 5332687 3 [2, 3, 888781] ⟨p2, p3, p888781, trivial⟩ (by decide +kernel)
theorem p5357719 : Nat.Prime 5357719 := luc 5357719 3 [2, 3, 3, 3, 47, 2111] ⟨p2, p3, p3, p3, p47, p2111, trivial⟩ (by decide +kernel)
theorem p5483461 : Nat.Prime 5483461 := luc 5483461 2 [2, 2, 3, 5, 59, 1549] ⟨p2, p2, p3, p5, p59, p1549, trivial⟩ (by decide +kernel)
theorem p5512957 : Nat.Prime 5512957 := luc 5512957 5 [2, 2, 3, 433, 1061] ⟨p2, p2, p3, p433, p1061, trivial⟩ (by decide +kernel)
theorem p5533573 : Nat.Prime 5533573 := luc 5533573 2 [2, 2, 3, 11, 11, 37, 103] ⟨p2, p2, p3, p11, p11, p37, p103, trivial⟩ (by decide +kernel)
theorem p5790859 : Nat.Prime 5790859 := luc 5790859 3 [2, 3, 19, 79, 643] ⟨p2, p3, p19, p79, p643, trivial⟩ (by decide +kernel)
theorem p5796841 : Nat.Prime 5796841 := luc 5796841 11 [2, 2, 2, 3, 5, 7, 67, 103] ⟨p2, p2, p2, p3, p5, p7, p67, p103, trivial⟩ (by decide +kernel)
theorem p5900303 : Nat.Prime 5900303 := luc 5900303 5 [2, 2950151] ⟨p2, p2950151, trivial⟩ (by decide +kernel)
theorem p5967547 : Nat.Prime 5967547 := luc 5967547 2 [2, 3, 13, 76507] ⟨p2, p3, p13, p76507, trivial⟩ (by decide +kernel)
theorem p6292063 : Nat.Prime 6292063 := luc 6292063 6 [2, 3, 3, 7, 49937] ⟨p2, p3, p3, p7, p49937, trivial⟩ (by decide +kernel)
theorem p6369563 : Nat.Prime 6369563 := luc 6369563 2 [2, 1747, 1823] ⟨p2, p1747, p1823, trivial⟩ (by decide +kernel)
theorem p6517061 : Nat.Prime 6517061 := luc 6517061 2 [2, 2, 5, 11, 11, 2693] ⟨p2, p2, p5, p11, p11, p2693, trivial⟩ (by decide +kernel)
theorem p6592567 : Nat.Prime 6592567 := luc 6592567 5 [2, 3, 17, 64633] ⟨p2, p3, p17, p64633, trivial⟩ (by decide +kernel)
theorem p6721159 : Nat.Prime 6721159 := luc 6721159 3 [2, 3, 43, 109, 239] ⟨p2, p3, p43, p109, p239, trivial⟩ (by decide +kernel)
theorem p7036331 : Nat.Prime 7036331 := luc 7036331 2 [2, 5, 7, 100519] ⟨p2, p5, p7, p100519, trivial⟩ (by decide +kernel)
theorem p7151017 : Nat.Prime 7151017 := luc 7151017 5 [2, 2, 2, 3, 17, 17, 1031] ⟨p2, p2, p2, p3, p17, p17, p1031, trivial⟩ (by decide +kernel)
theorem p7474553 : Nat.Prime 7474553 := luc 7474553 3 [2, 2, 2, 934319] ⟨p2, p2, p2, p934319, trivial⟩ (by decide +kernel)
theorem p7733347 : Nat.Prime 7733347 := luc 7733347 2 [2, 3, 1288891] ⟨p2, p3, p1288891, trivial⟩ (by decide +kernel)
theorem p7745033 : Nat.Prime 7745033 := luc 7745033 3 [2, 2, 2, 743, 1303] ⟨p2, p2, p2, p743, p1303, trivial⟩ (by decide +kernel)
theorem p8063053 : Nat.Prime 8063053 := luc 8063053 2 [2, 2, 3, 671921] ⟨p2, p2, p3, p671921, trivial⟩ (by decide +kernel)
theorem p8176159 : Nat.Prime 8176159 := luc 8176159 3 [2, 3, 3, 454231] ⟨p2, p3, p3, p454231, trivial⟩ (by decide +kernel)
theorem p8209709 : Nat.Prime 8209709 := luc 8209709 2 [2, 2, 13, 17, 37, 251] ⟨p2, p2, p13, p17, p37, p251, trivial⟩ (by decide +kernel)
theorem p8297591 : Nat.Prime 8297591 := luc 8297591 7 [2, 5, 7, 113, 1049] ⟨p2, p5, p7, p113, p1049, trivial⟩ (by decide +kernel)
theorem p8369303 : Nat.Prime 8369303 := luc 8369303 5 [2, 239, 17509] ⟨p2, p239, p17509, trivial⟩ (by decide +kernel)
theorem p8526403 : Nat.Prime 8526403 := luc 8526403 2 [2, 3, 3, 19, 107, 233] ⟨p2, p3, p3, p19, p107, p233, trivial⟩ (by decide +kernel)
theorem p9140477 : Nat.Prime 9140477 := luc 9140477 3 [2, 2, 23, 73, 1361] ⟨p2, p2, p23, p73, p1361, trivial⟩ (by decide +kernel)
theorem p9313979 : Nat.Prime 9313979 := luc 9313979 2 [2, 4656989] ⟨p2, p4656989, trivial⟩ (by decide +kernel)
theorem p9688139 : Nat.Prime 9688139 := luc 9688139 2 [2, 19, 109, 2339] ⟨p2, p19, p109, p2339, trivial⟩ (by decide +kernel)
theorem p9832741 : Nat.Prime 9832741 := luc 9832741 11 [2, 2, 3, 5, 29, 5651] ⟨p2, p2, p3, p5, p29, p5651, trivial⟩ (by decide +kernel)
theorem p9910567 : Nat.Prime 9910567 := luc 9910567 5 [2, 3, 3, 3, 223, 823] ⟨p2, p3, p3, p3, p223, p823, trivial⟩ (by decide +kernel)
theorem p10024717 : Nat.Prime 10024717 := luc 10024717 5 [2, 2, 3, 13, 179, 359] ⟨p2, p2, p3, p13, p179, p359, trivial⟩ (by decide +kernel)
theorem p10260781 : Nat.Prime 10260781 := luc 10260781 17 [2, 2, 3, 5, 29, 5897] ⟨p2, p2, p3, p5, p29, p5897, trivial⟩ (by decide +kernel)
theorem p10512049 : Nat.Prime 10512049 := luc 10512049 17 [2, 2, 2, 2, 3, 219001] ⟨p2, p2, p2, p2, p3, p219001, trivial⟩ (by decide +kernel)
theorem p11120411 : Nat.Prime 11120411 := luc 11120411 6 [2, 5, 7, 158863] ⟨p2, p5, p7, p158863, trivial⟩ (by decide +kernel)
theorem p11349539 : Nat.Prime 11349539 := luc 11349539 2 [2, 41, 61, 2269] ⟨p2, p41, p61, p2269, trivial⟩ (by decide +kernel)
theorem p11971679 : Nat.Prime 11971679 := luc 11971679 11 [2, 701, 8539] ⟨p2, p701, p8539, trivial⟩ (by decide +kernel)
theorem p12059711 : Nat.Prime 12059711 := luc 12059711 33 [2, 5, 13, 92767] ⟨p2, p5, p13, p92767, trivial⟩ (by decide +kernel)
theorem p12491399 : Nat.Prime 12491399 := luc 12491399 7 [2, 19, 328721] ⟨p2, p19, p328721, trivial⟩ (by decide +kernel)
theorem p12546361 : Nat.Prime 12546361 := luc 12546361 19 [2, 2, 2, 3, 3, 3, 5, 11617] ⟨p2, p2, p2, p3, p3, p3, p5, p11617, trivial⟩ (by decide +kernel)
theorem p12656899 : Nat.Prime 12656899 := luc 12656899 3 [2, 3, 3, 3, 3, 3, 3, 8681] ⟨p2, p3, p3, p3, p3, p3, p3, p8681, trivial⟩ (by decide +kernel)
theorem p12815137 : Nat.Prime 12815137 := luc 12815137 5 [2, 2, 2, 2, 2, 3, 3, 44497] ⟨p2, p2, p2, p2, p2, p3, p3, p44497, trivial⟩ (by decide +kernel)
theorem p12838127 : Nat.Prime 12838127 := luc 12838127 5 [2, 7, 29, 103, 307] ⟨p2, p7, p29, p103, p307, trivial⟩ (by decide +kernel)
theorem p13010941 : Nat.Prime 13010941 := luc 13010941 2 [2, 2, 3, 3, 5, 41, 41, 43] ⟨p2, p2, p3, p3, p5, p41, p41, p43, trivial⟩ (by decide +kernel)
theorem p13190677 : Nat.Prime 13190677 := luc 13190677 5 [2, 2, 3, 1099223] ⟨p2, p2, p3, p1099223, trivial⟩ (by decide +kernel)
theorem p13400173 : Nat.Prime 13400173 := luc 13400173 2 [2, 2, 3, 3, 73, 5099] ⟨p2, p2, p3, p3, p73, p5099, trivial⟩ (by decide +kernel)
theorem p13749061 : Nat.Prime 13749061 := luc 13749061 17 [2, 2, 3, 5, 13, 17627] ⟨p2, p2, p3, p5, p13, p17627, trivial⟩ (by decide +kernel)
theorem p13809533 : Nat.Prime 13809533 := luc 13809533 2 [2, 2, 11, 313853] ⟨p2, p2, p11, p313853, trivial⟩ (by decide +kernel)
theorem p15179357 : Nat.Prime 15179357 := luc 15179357 2 [2, 2, 23, 139, 1187] ⟨p2, p2, p23, p139, p1187, trivial⟩ (by decide +kernel)
theorem p15940049 : Nat.Prime 15940049 := luc 15940049 3 [2, 2, 2, 2, 996253] ⟨p2, p2, p2, p2, p996253, trivial⟩ (by decide +kernel)
theorem p16147163 : Nat.Prime 16147163 := luc 16147163 2 [2, 73, 110597] ⟨p2, p73, p110597, trivial⟩ (by decide +kernel)
theorem p16236131 : Nat.Prime 16236131 := luc 16236131 2 [2, 5, 347, 4679] ⟨p2, p5, p347, p4679, trivial⟩ (by decide +kernel)
theorem p16315771 : Nat.Prime 16315771 := luc 16315771 2 [2, 3, 5, 543859] ⟨p2, p3, p5, p543859, trivial⟩ (by decide +kernel)
theorem p16332431 : Nat.Prime 16332431 := luc 16332431 11 [2, 5, 1633243] ⟨p2, p5, p1633243, trivial⟩ (by decide +kernel)
theorem p16419643 : Nat.Prime 16419643 := luc 16419643 3 [2, 3, 103, 163, 163] ⟨p2, p3, p103, p163, p163, trivial⟩ (by decide +kernel)
theorem p16614749 : Nat.Prime 16614749 := luc 16614749 2 [2, 2, 4153687] ⟨p2, p2, p4153687, trivial⟩ (by decide +kernel)
theorem p16738607 : Nat.Prime 16738607 := luc 16738607 5 [2, 8369303] ⟨p2, p8369303, trivial⟩ (by decide +kernel)
theorem p16921601 : Nat.Prime 16921601 := luc 16921601 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 661] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p5, p5, p661, trivial⟩ (by decide +kernel)
theorem p17241773 : Nat.Prime 17241773 := luc 17241773 2 [2, 2, 61, 70663] ⟨p2, p2, p61, p70663, trivial⟩ (by decide +kernel)
theorem p17459927 : Nat.Prime 17459927 := luc 17459927 5 [2, 11, 793633] ⟨p2, p11, p793633, trivial⟩ (by decide +kernel)
theorem p18046817 : Nat.Prime 18046817 := luc 18046817 3 [2, 2, 2, 2, 2, 29, 19447] ⟨p2, p2, p2, p2, p2, p29, p19447, trivial⟩ (by decide +kernel)
theorem p19323097 : Nat.Prime 19323097 := luc 19323097 10 [2, 2, 2, 3, 13, 61933] ⟨p2, p2, p2, p3, p13, p61933, trivial⟩ (by decide +kernel)
theorem p19349959 : Nat.Prime 19349959 := luc 19349959 3 [2, 3, 613, 5261] ⟨p2, p3, p613, p5261, trivial⟩ (by decide +kernel)
theorem p19759009 : Nat.Prime 19759009 := luc 19759009 17 [2, 2, 2, 2, 2, 3, 205823] ⟨p2, p2, p2, p2, p2, p3, p205823, trivial⟩ (by decide +kernel)
theorem p19824911 : Nat.Prime 19824911 := luc 19824911 13 [2, 5, 7, 7, 40459] ⟨p2, p5, p7, p7, p40459, trivial⟩ (by decide +kernel)
theorem p20514271 : Nat.Prime 20514271 := luc 20514271 6 [2, 3, 5, 7, 97687] ⟨p2, p3, p5, p7, p97687, trivial⟩ (by decide +kernel)
theorem p20575757 : Nat.Prime 20575757 := luc 20575757 2 [2, 2, 137, 37547] ⟨p2, p2, p137, p37547, trivial⟩ (by decide +kernel)
theorem p21289439 : Nat.Prime 21289439 := luc 21289439 13 [2, 383, 27793] ⟨p2, p383, p27793, trivial⟩ (by decide +kernel)
theorem p23584753 : Nat.Prime 23584753 := luc 23584753 10 [2, 2, 2, 2, 3, 3, 23, 7121] ⟨p2, p2, p2, p2, p3, p3, p23, p7121, trivial⟩ (by decide +kernel)
theorem p23648731 : Nat.Prime 23648731 := luc 23648731 7 [2, 3, 5, 7, 19, 5927] ⟨p2, p3, p5, p7, p19, p5927, trivial⟩ (by decide +kernel)
theorem p24344227 : Nat.Prime 24344227 := luc 24344227 2 [2, 3, 3, 3, 3, 3, 3, 59, 283] ⟨p2, p3, p3, p3, p3, p3, p3, p59, p283, trivial⟩ (by decide +kernel)
theorem p24750389 : Nat.Prime 24750389 := luc 24750389 2 [2, 2, 13, 13, 19, 41, 47] ⟨p2, p2, p13, p13, p19, p41, p47, trivial⟩ (by decide +kernel)
theorem p24899599 : Nat.Prime 24899599 := luc 24899599 3 [2, 3, 3, 151, 9161] ⟨p2, p3, p3, p151, p9161, trivial⟩ (by decide +kernel)
theorem p25151761 : Nat.Prime 25151761 := luc 25151761 11 [2, 2, 2, 2, 3, 3, 5, 181, 193] ⟨p2, p2, p2, p2, p3, p3, p5, p181, p193, trivial⟩ (by decide +kernel)
theorem p25306867 : Nat.Prime 25306867 := luc 25306867 2 [2, 3, 3, 13, 83, 1303] ⟨p2, p3, p3, p13, p83, p1303, trivial⟩ (by decide +kernel)
theorem p25683941 : Nat.Prime 25683941 := luc 25683941 3 [2, 2, 5, 17, 75541] ⟨p2, p2, p5, p17, p75541, trivial⟩ (by decide +kernel)
theorem p25913231 : Nat.Prime 25913231 := luc 25913231 7 [2, 5, 7, 41, 9029] ⟨p2, p5, p7, p41, p9029, trivial⟩ (by decide +kernel)
theorem p26205059 : Nat.Prime 26205059 := luc 26205059 2 [2, 11, 17, 70067] ⟨p2, p11, p17, p70067, trivial⟩ (by decide +kernel)
theorem p26223643 : Nat.Prime 26223643 := luc 26223643 2 [2, 3, 3, 3, 181, 2683] ⟨p2, p3, p3, p3, p181, p2683, trivial⟩ (by decide +kernel)
theorem p26378927 : Nat.Prime 26378927 := luc 26378927 5 [2, 7, 1884209] ⟨p2, p7, p1884209, trivial⟩ (by decide +kernel)
theorem p26418247 : Nat.Prime 26418247 := luc 26418247 3 [2, 3, 19, 29, 61, 131] ⟨p2, p3, p19, p29, p61, p131, trivial⟩ (by decide +kernel)
theorem p26695913 : Nat.Prime 26695913 := luc 26695913 3 [2, 2, 2, 19, 175631] ⟨p2, p2, p2, p19, p175631, trivial⟩ (by decide +kernel)
theorem p26736581 : Nat.Prime 26736581 := luc 26736581 3 [2, 2, 5, 13, 17, 23, 263] ⟨p2, p2, p5, p13, p17, p23, p263, trivial⟩ (by decide +kernel)
theorem p26976601 : Nat.Prime 26976601 := luc 26976601 13 [2, 2, 2, 3, 3, 5, 5, 7, 2141] ⟨p2, p2, p2, p3, p3, p5, p5, p7, p2141, trivial⟩ (by decide +kernel)
theorem p27393293 : Nat.Prime 27393293 := luc 27393293 2 [2, 2, 47, 145709] ⟨p2, p2, p47, p145709, trivial⟩ (by decide +kernel)
theorem p28367189 : Nat.Prime 28367189 := luc 28367189 2 [2, 2, 23, 503, 613] ⟨p2, p2, p23, p503, p613, trivial⟩ (by decide +kernel)
theorem p28601399 : Nat.Prime 28601399 := luc 28601399 7 [2, 7, 7, 7, 173, 241] ⟨p2, p7, p7, p7, p173, p241, trivial⟩ (by decide +kernel)
theorem p28784549 : Nat.Prime 28784549 := luc 28784549 2 [2, 2, 13, 553549] ⟨p2, p2, p13, p553549, trivial⟩ (by decide +kernel)
theorem p30322729 : Nat.Prime 30322729 := luc 30322729 7 [2, 2, 2, 3, 3, 3, 79, 1777] ⟨p2, p2, p2, p3, p3, p3, p79, p1777, trivial⟩ (by decide +kernel)
theorem p30990227 : Nat.Prime 30990227 := luc 30990227 2 [2, 109, 142157] ⟨p2, p109, p142157, trivial⟩ (by decide +kernel)
theorem p31880099 : Nat.Prime 31880099 := luc 31880099 2 [2, 15940049] ⟨p2, p15940049, trivial⟩ (by decide +kernel)
theorem p32949479 : Nat.Prime 32949479 := luc 32949479 17 [2, 23, 79, 9067] ⟨p2, p23, p79, p9067, trivial⟩ (by decide +kernel)
theorem p32977781 : Nat.Prime 32977781 := luc 32977781 2 [2, 2, 5, 11, 149899] ⟨p2, p2, p5, p11, p149899, trivial⟩ (by decide +kernel)
theorem p33749041 : Nat.Prime 33749041 := luc 33749041 31 [2, 2, 2, 2, 3, 5, 13, 29, 373] ⟨p2, p2, p2, p2, p3, p5, p13, p29, p373, trivial⟩ (by decide +kernel)
theorem p35352193 : Nat.Prime 35352193 := luc 35352193 5 [2, 2, 2, 2, 2, 2, 2, 3, 43, 2141] ⟨p2, p2, p2, p2, p2, p2, p2, p3, p43, p2141, trivial⟩ (by decide +kernel)
theorem p35924531 : Nat.Prime 35924531 := luc 35924531 2 [2, 5, 397, 9049] ⟨p2, p5, p397, p9049, trivial⟩ (by decide +kernel)
theorem p36427291 : Nat.Prime 36427291 := luc 36427291 2 [2, 3, 5, 491, 2473] ⟨p2, p3, p5, p491, p2473, trivial⟩ (by decide +kernel)
theorem p36504973 : Nat.Prime 36504973 := luc 36504973 5 [2, 2, 3, 3, 3, 7, 109, 443] ⟨p2, p2, p3, p3, p3, p7, p109, p443, trivial⟩ (by decide +kernel)
theorem p36841949 : Nat.Prime 36841949 := luc 36841949 2 [2, 2, 11, 13, 29, 2221] ⟨p2, p2, p11, p13, p29, p2221, trivial⟩ (by decide +kernel)
theorem p36915773 : Nat.Prime 36915773 := luc 36915773 2 [2, 2, 17, 53, 10243] ⟨p2, p2, p17, p53, p10243, trivial⟩ (by decide +kernel)
theorem p39343043 : Nat.Prime 39343043 := luc 39343043 2 [2, 47, 571, 733] ⟨p2, p47, p571, p733, trivial⟩ (by decide +kernel)
theorem p40163533 : Nat.Prime 40163533 := luc 40163533 5 [2, 2, 3, 3346961] ⟨p2, p2, p3, p3346961, trivial⟩ (by decide +kernel)
theorem p40631137 : Nat.Prime 40631137 := luc 40631137 10 [2, 2, 2, 2, 2, 3, 7, 13, 4651] ⟨p2, p2, p2, p2, p2, p3, p7, p13, p4651, trivial⟩ (by decide +kernel)
theorem p40694363 : Nat.Prime 40694363 := luc 40694363 2 [2, 17, 587, 2039] ⟨p2, p17, p587, p2039, trivial⟩ (by decide +kernel)
theorem p41728079 : Nat.Prime 41728079 := luc 41728079 7 [2, 7, 41, 139, 523] ⟨p2, p7, p41, p139, p523, trivial⟩ (by decide +kernel)
theorem p42269023 : Nat.Prime 42269023 := luc 42269023 3 [2, 3, 3, 37, 63467] ⟨p2, p3, p3, p37, p63467, trivial⟩ (by decide +kernel)
theorem p42463237 : Nat.Prime 42463237 := luc 42463237 2 [2, 2, 3, 241, 14683] ⟨p2, p2, p3, p241, p14683, trivial⟩ (by decide +kernel)
theorem p43044721 : Nat.Prime 43044721 := luc 43044721 17 [2, 2, 2, 2, 3, 5, 43, 43, 97] ⟨p2, p2, p2, p2, p3, p5, p43, p43, p97, trivial⟩ (by decide +kernel)
theorem p44161331 : Nat.Prime 44161331 := luc 44161331 2 [2, 5, 4416133] ⟨p2, p5, p4416133, trivial⟩ (by decide +kernel)
theorem p44219309 : Nat.Prime 44219309 := luc 44219309 2 [2, 2, 7, 19, 43, 1933] ⟨p2, p2, p7, p19, p43, p1933, trivial⟩ (by decide +kernel)
theorem p45348229 : Nat.Prime 45348229 := luc 45348229 2 [2, 2, 3, 3, 3, 29, 14479] ⟨p2, p2, p3, p3, p3, p29, p14479, trivial⟩ (by decide +kernel)
theorem p49500779 : Nat.Prime 49500779 := luc 49500779 2 [2, 24750389] ⟨p2, p24750389, trivial⟩ (by decide +kernel)
theorem p50066711 : Nat.Prime 50066711 := luc 50066711 7 [2, 5, 19, 101, 2609] ⟨p2, p5, p19, p101, p2609, trivial⟩ (by decide +kernel)
theorem p51653333 : Nat.Prime 51653333 := luc 51653333 2 [2, 2, 37, 421, 829] ⟨p2, p2, p37, p421, p829, trivial⟩ (by decide +kernel)
theorem p53605999 : Nat.Prime 53605999 := luc 53605999 3 [2, 3, 3, 17, 167, 1049] ⟨p2, p3, p3, p17, p167, p1049, trivial⟩ (by decide +kernel)
theorem p53801381 : Nat.Prime 53801381 := luc 53801381 2 [2, 2, 5, 29, 92761] ⟨p2, p2, p5, p29, p92761, trivial⟩ (by decide +kernel)
theorem p56725069 : Nat.Prime 56725069 := luc 56725069 2 [2, 2, 3, 4727089] ⟨p2, p2, p3, p4727089, trivial⟩ (by decide +kernel)
theorem p57202799 : Nat.Prime 57202799 := luc 57202799 11 [2, 28601399] ⟨p2, p28601399, trivial⟩ (by decide +kernel)
theorem p61081633 : Nat.Prime 61081633 := luc 61081633 11 [2, 2, 2, 2, 2, 3, 3, 131, 1619] ⟨p2, p2, p2, p2, p2, p3, p3, p131, p1619, trivial⟩ (by decide +kernel)
theorem p61425671 : Nat.Prime 61425671 := luc 61425671 13 [2, 5, 19, 113, 2861] ⟨p2, p5, p19, p113, p2861, trivial⟩ (by decide +kernel)
theorem p63534857 : Nat.Prime 63534857 := luc 63534857 6 [2, 2, 2, 7, 11, 103141] ⟨p2, p2, p2, p7, p11, p103141, trivial⟩ (by decide +kernel)
theorem p63750131 : Nat.Prime 63750131 := luc 63750131 6 [2, 5, 19, 335527] ⟨p2, p5, p19, p335527, trivial⟩ (by decide +kernel)
theorem p64317697 : Nat.Prime 64317697 := luc 64317697 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 83, 1009] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p3, p83, p1009, trivial⟩ (by decide +kernel)
theorem p65511007 : Nat.Prime 65511007 := luc 65511007 3 [2, 3, 11, 992591] ⟨p2, p3, p11, p992591, trivial⟩ (by decide +kernel)
theorem p65957627 : Nat.Prime 65957627 := luc 65957627 2 [2, 7, 7, 19, 35423] ⟨p2, p7, p7, p19, p35423, trivial⟩ (by decide +kernel)
theorem p67824109 : Nat.Prime 67824109 := luc 67824109 6 [2, 2, 3, 3, 3, 11, 37, 1543] ⟨p2, p2, p3, p3, p3, p11, p37, p1543, trivial⟩ (by decide +kernel)
theorem p68563961 : Nat.Prime 68563961 := luc 68563961 3 [2, 2, 2, 5, 37, 46327] ⟨p2, p2, p2, p5, p37, p46327, trivial⟩ (by decide +kernel)
theorem p69187409 : Nat.Prime 69187409 := luc 69187409 3 [2, 2, 2, 2, 541, 7993] ⟨p2, p2, p2, p2, p541, p7993, trivial⟩ (by decide +kernel)
theorem p70107353 : Nat.Prime 70107353 := luc 70107353 3 [2, 2, 2, 7, 751, 1667] ⟨p2, p2, p2, p7, p751, p1667, trivial⟩ (by decide +kernel)
theorem p70304669 : Nat.Prime 70304669 := luc 70304669 2 [2, 2, 7, 41, 47, 1303] ⟨p2, p2, p7, p41, p47, p1303, trivial⟩ (by decide +kernel)
theorem p70640569 : Nat.Prime 70640569 := luc 70640569 7 [2, 2, 2, 3, 3, 31, 31649] ⟨p2, p2, p2, p3, p3, p31, p31649, trivial⟩ (by decide +kernel)
theorem p72358267 : Nat.Prime 72358267 := luc 72358267 2 [2, 3, 12059711] ⟨p2, p3, p12059711, trivial⟩ (by decide +kernel)
theorem p72926257 : Nat.Prime 72926257 := luc 72926257 5 [2, 2, 2, 2, 3, 13, 19, 6151] ⟨p2, p2, p2, p2, p3, p13, p19, p6151, trivial⟩ (by decide +kernel)
theorem p74798527 : Nat.Prime 74798527 := luc 74798527 3 [2, 3, 11, 47, 24113] ⟨p2, p3, p11, p47, p24113, trivial⟩ (by decide +kernel)
theorem p75162583 : Nat.Prime 75162583 := luc 75162583 5 [2, 3, 3, 11, 139, 2731] ⟨p2, p3, p3, p11, p139, p2731, trivial⟩ (by decide +kernel)
theorem p76636013 : Nat.Prime 76636013 := luc 76636013 2 [2, 2, 991, 19333] ⟨p2, p2, p991, p19333, trivial⟩ (by decide +kernel)
theorem p77395853 : Nat.Prime 77395853 := luc 77395853 2 [2, 2, 773, 25031] ⟨p2, p2, p773, p25031, trivial⟩ (by decide +kernel)
theorem p79269733 : Nat.Prime 79269733 := luc 79269733 2 [2, 2, 3, 3, 3, 193, 3803] ⟨p2, p2, p3, p3, p3, p193, p3803, trivial⟩ (by decide +kernel)
theorem p80630531 : Nat.Prime 80630531 := luc 80630531 2 [2, 5, 8063053] ⟨p2, p5, p8063053, trivial⟩ (by decide +kernel)
theorem p81643781 : Nat.Prime 81643781 := luc 81643781 2 [2, 2, 5, 83, 137, 359] ⟨p2, p2, p5, p83, p137, p359, trivial⟩ (by decide +kernel)
theorem p84078259 : Nat.Prime 84078259 := luc 84078259 2 [2, 3, 11, 101, 12613] ⟨p2, p3, p11, p101, p12613, trivial⟩ (by decide +kernel)
theorem p89373841 : Nat.Prime 89373841 := luc 89373841 13 [2, 2, 2, 2, 3, 5, 307, 1213] ⟨p2, p2, p2, p2, p3, p5, p307, p1213, trivial⟩ (by decide +kernel)
theorem p90785633 : Nat.Prime 90785633 := luc 90785633 5 [2, 2, 2, 2, 2, 7, 7, 57899] ⟨p2, p2, p2, p2, p2, p7, p7, p57899, trivial⟩ (by decide +kernel)
theorem p94339013 : Nat.Prime 94339013 := luc 94339013 2 [2, 2, 23584753] ⟨p2, p2, p23584753, trivial⟩ (by decide +kernel)
theorem p100835167 : Nat.Prime 100835167 := luc 100835167 6 [2, 3, 19, 193, 4583] ⟨p2, p3, p19, p193, p4583, trivial⟩ (by decide +kernel)
theorem p100898783 : Nat.Prime 100898783 := luc 100898783 5 [2, 503, 100297] ⟨p2, p503, p100297, trivial⟩ (by decide +kernel)
theorem p108430463 : Nat.Prime 108430463 := luc 108430463 5 [2, 7, 7745033] ⟨p2, p7, p7745033, trivial⟩ (by decide +kernel)
theorem p110702723 : Nat.Prime 110702723 := luc 110702723 2 [2, 13, 229, 18593] ⟨p2, p13, p229, p18593, trivial⟩ (by decide +kernel)
theorem p111767749 : Nat.Prime 111767749 := luc 111767749 2 [2, 2, 3, 9313979] ⟨p2, p2, p3, p9313979, trivial⟩ (by decide +kernel)
theorem p117353573 : Nat.Prime 117353573 := luc 117353573 2 [2, 2, 7, 167, 25097] ⟨p2, p2, p7, p167, p25097, trivial⟩ (by decide +kernel)
theorem p119241559 : Nat.Prime 119241559 := luc 119241559 3 [2, 3, 3, 3, 3, 3, 73, 3361] ⟨p2, p3, p3, p3, p3, p3, p73, p3361, trivial⟩ (by decide +kernel)
theorem p123733553 : Nat.Prime 123733553 := luc 123733553 3 [2, 2, 2, 2, 7733347] ⟨p2, p2, p2, p2, p7733347, trivial⟩ (by decide +kernel)
theorem p129889049 : Nat.Prime 129889049 := luc 129889049 3 [2, 2, 2, 16236131] ⟨p2, p2, p2, p16236131, trivial⟩ (by decide +kernel)
theorem p129900107 : Nat.Prime 129900107 := luc 129900107 2 [2, 7, 29, 31, 10321] ⟨p2, p7, p29, p31, p10321, trivial⟩ (by decide +kernel)
theorem p131470991 : Nat.Prime 131470991 := luc 131470991 7 [2, 5, 7, 23, 37, 2207] ⟨p2, p5, p7, p23, p37, p2207, trivial⟩ (by decide +kernel)
theorem p133064513 : Nat.Prime 133064513 := luc 133064513 3 [2, 2, 2, 2, 2, 2, 7, 297019] ⟨p2, p2, p2, p2, p2, p2, p7, p297019, trivial⟩ (by decide +kernel)
theorem p133733711 : Nat.Prime 133733711 := luc 133733711 11 [2, 5, 11, 229, 5309] ⟨p2, p5, p11, p229, p5309, trivial⟩ (by decide +kernel)
theorem p141395117 : Nat.Prime 141395117 := luc 141395117 2 [2, 2, 3001, 11779] ⟨p2, p2, p3001, p11779, trivial⟩ (by decide +kernel)
theorem p151545181 : Nat.Prime 151545181 := luc 151545181 6 [2, 2, 3, 5, 2525753] ⟨p2, p2, p3, p5, p2525753, trivial⟩ (by decide +kernel)
theorem p153272027 : Nat.Prime 153272027 := luc 153272027 2 [2, 76636013] ⟨p2, p76636013, trivial⟩ (by decide +kernel)
theorem p154330339 : Nat.Prime 154330339 := luc 154330339 2 [2, 3, 31, 829733] ⟨p2, p3, p31, p829733, trivial⟩ (by decide +kernel)
theorem p159355459 : Nat.Prime 159355459 := luc 159355459 2 [2, 3, 3, 3, 2951027] ⟨p2, p3, p3, p3, p2951027, trivial⟩ (by decide +kernel)
theorem p161261063 : Nat.Prime 161261063 := luc 161261063 5 [2, 80630531] ⟨p2, p80630531, trivial⟩ (by decide +kernel)
theorem p161861429 : Nat.Prime 161861429 := luc 161861429 2 [2, 2, 223, 181459] ⟨p2, p2, p223, p181459, trivial⟩ (by decide +kernel)
theorem p165257693 : Nat.Prime 165257693 := luc 165257693 2 [2, 2, 73, 89, 6359] ⟨p2, p2, p73, p89, p6359, trivial⟩ (by decide +kernel)
theorem p165960811 : Nat.Prime 165960811 := luc 165960811 7 [2, 3, 3, 5, 103, 17903] ⟨p2, p3, p3, p5, p103, p17903, trivial⟩ (by decide +kernel)
theorem p169071493 : Nat.Prime 169071493 := luc 169071493 2 [2, 2, 3, 149, 94559] ⟨p2, p2, p3, p149, p94559, trivial⟩ (by decide +kernel)
theorem p169195493 : Nat.Prime 169195493 := luc 169195493 2 [2, 2, 17, 683, 3643] ⟨p2, p2, p17, p683, p3643, trivial⟩ (by decide +kernel)
theorem p170668271 : Nat.Prime 170668271 := luc 170668271 7 [2, 5, 17, 1003931] ⟨p2, p5, p17, p1003931, trivial⟩ (by decide +kernel)
theorem p180799049 : Nat.Prime 180799049 := luc 180799049 3 [2, 2, 2, 317, 71293] ⟨p2, p2, p2, p317, p71293, trivial⟩ (by decide +kernel)
theorem p182619163 : Nat.Prime 182619163 := luc 182619163 2 [2, 3, 3, 11, 389, 2371] ⟨p2, p3, p3, p11, p389, p2371, trivial⟩ (by decide +kernel)
theorem p189505621 : Nat.Prime 189505621 := luc 189505621 2 [2, 2, 3, 3, 5, 19, 55411] ⟨p2, p2, p3, p3, p5, p19, p55411, trivial⟩ (by decide +kernel)
theorem p197402939 : Nat.Prime 197402939 := luc 197402939 2 [2, 43, 43, 53381] ⟨p2, p43, p43, p53381, trivial⟩ (by decide +kernel)
theorem p200803997 : Nat.Prime 200803997 := luc 200803997 2 [2, 2, 1373, 36563] ⟨p2, p2, p1373, p36563, trivial⟩ (by decide +kernel)
theorem p208896047 : Nat.Prime 208896047 := luc 208896047 5 [2, 1061, 98443] ⟨p2, p1061, p98443, trivial⟩ (by decide +kernel)
theorem p214215451 : Nat.Prime 214215451 := luc 214215451 7 [2, 3, 5, 5, 643, 2221] ⟨p2, p3, p5, p5, p643, p2221, trivial⟩ (by decide +kernel)
theorem p217367197 : Nat.Prime 217367197 := luc 217367197 5 [2, 2, 3, 659, 27487] ⟨p2, p2, p3, p659, p27487, trivial⟩ (by decide +kernel)
theorem p227356501 : Nat.Prime 227356501 := luc 227356501 14 [2, 2, 3, 5, 5, 5, 7, 59, 367] ⟨p2, p2, p3, p5, p5, p5, p7, p59, p367, trivial⟩ (by decide +kernel)
theorem p228200473 : Nat.Prime 228200473 := luc 228200473 13 [2, 2, 2, 3, 3, 3169451] ⟨p2, p2, p2, p3, p3, p3169451, trivial⟩ (by decide +kernel)
theorem p230891597 : Nat.Prime 230891597 := luc 230891597 2 [2, 2, 13, 31, 43, 3331] ⟨p2, p2, p13, p31, p43, p3331, trivial⟩ (by decide +kernel)
theorem p242353637 : Nat.Prime 242353637 := luc 242353637 5 [2, 2, 7, 1409, 6143] ⟨p2, p2, p7, p1409, p6143, trivial⟩ (by decide +kernel)
theorem p247325209 : Nat.Prime 247325209 := luc 247325209 14 [2, 2, 2, 3, 13, 792709] ⟨p2, p2, p2, p3, p13, p792709, trivial⟩ (by decide +kernel)
theorem p251781877 : Nat.Prime 251781877 := luc 251781877 5 [2, 2, 3, 3, 31, 225611] ⟨p2, p2, p3, p3, p31, p225611, trivial⟩ (by decide +kernel)
theorem p257106611 : Nat.Prime 257106611 := luc 257106611 10 [2, 5, 83, 101, 3067] ⟨p2, p5, p83, p101, p3067, trivial⟩ (by decide +kernel)
theorem p268404233 : Nat.Prime 268404233 := luc 268404233 3 [2, 2, 2, 1889, 17761] ⟨p2, p2, p2, p1889, p17761, trivial⟩ (by decide +kernel)
theorem p275494073 : Nat.Prime 275494073 := luc 275494073 5 [2, 2, 2, 7, 7, 19, 47, 787] ⟨p2, p2, p2, p7, p7, p19, p47, p787, trivial⟩ (by decide +kernel)
theorem p288060599 : Nat.Prime 288060599 := luc 288060599 7 [2, 7, 20575757] ⟨p2, p7, p20575757, trivial⟩ (by decide +kernel)
theorem p292289947 : Nat.Prime 292289947 := luc 292289947 2 [2, 3, 13, 3747307] ⟨p2, p3, p13, p3747307, trivial⟩ (by decide +kernel)
theorem p322522127 : Nat.Prime 322522127 := luc 322522127 5 [2, 161261063] ⟨p2, p161261063, trivial⟩ (by decide +kernel)
theorem p330515387 : Nat.Prime 330515387 := luc 330515387 2 [2, 165257693] ⟨p2, p165257693, trivial⟩ (by decide +kernel)
theorem p331228171 : Nat.Prime 331228171 := luc 331228171 2 [2, 3, 3, 3, 5, 7, 13, 13, 17, 61] ⟨p2, p3, p3, p3, p5, p7, p13, p13, p17, p61, trivial⟩ (by decide +kernel)
theorem p333730979 : Nat.Prime 333730979 := luc 333730979 7 [2, 7, 17, 1402231] ⟨p2, p7, p17, p1402231, trivial⟩ (by decide +kernel)
theorem p337490411 : Nat.Prime 337490411 := luc 337490411 2 [2, 5, 33749041] ⟨p2, p5, p33749041, trivial⟩ (by decide +kernel)
theorem p366870827 : Nat.Prime 366870827 := luc 366870827 2 [2, 7, 26205059] ⟨p2, p7, p26205059, trivial⟩ (by decide +kernel)
theorem p369819179 : Nat.Prime 369819179 := luc 369819179 2 [2, 43, 107, 40189] ⟨p2, p43, p107, p40189, trivial⟩ (by decide +kernel)
theorem p387531913 : Nat.Prime 387531913 := luc 387531913 5 [2, 2, 2, 3, 16147163] ⟨p2, p2, p2, p3, p16147163, trivial⟩ (by decide +kernel)
theorem p391981459 : Nat.Prime 391981459 := luc 391981459 3 [2, 3, 11, 29, 204797] ⟨p2, p3, p11, p29, p204797, trivial⟩ (by decide +kernel)
theorem p398753977 : Nat.Prime 398753977 := luc 398753977 5 [2, 2, 2, 3, 16614749] ⟨p2, p2, p2, p3, p16614749, trivial⟩ (by decide +kernel)
theorem p405291221 : Nat.Prime 405291221 := luc 405291221 2 [2, 2, 5, 17, 97, 12289] ⟨p2, p2, p5, p17, p97, p12289, trivial⟩ (by decide +kernel)
theorem p413652431 : Nat.Prime 413652431 := luc 413652431 11 [2, 5, 1307, 31649] ⟨p2, p5, p1307, p31649, trivial⟩ (by decide +kernel)
theorem p457027243 : Nat.Prime 457027243 := luc 457027243 2 [2, 3, 7, 2089, 5209] ⟨p2, p3, p7, p2089, p5209, trivial⟩ (by decide +kernel)
theorem p463284517 : Nat.Prime 463284517 := luc 463284517 6 [2, 2, 3, 89, 433787] ⟨p2, p2, p3, p89, p433787, trivial⟩ (by decide +kernel)
theorem p468068017 : Nat.Prime 468068017 := luc 468068017 5 [2, 2, 2, 2, 3, 13, 53, 14153] ⟨p2, p2, p2, p2, p3, p13, p53, p14153, trivial⟩ (by decide +kernel)
theorem p496052987 : Nat.Prime 496052987 := luc 496052987 2 [2, 11, 13, 83, 20897] ⟨p2, p11, p13, p83, p20897, trivial⟩ (by decide +kernel)
theorem p510609403 : Nat.Prime 510609403 := luc 510609403 3 [2, 3, 3, 28367189] ⟨p2, p3, p3, p28367189, trivial⟩ (by decide +kernel)
theorem p511264903 : Nat.Prime 511264903 := luc 511264903 6 [2, 3, 17, 1279, 3919] ⟨p2, p3, p17, p1279, p3919, trivial⟩ (by decide +kernel)
theorem p513840559 : Nat.Prime 513840559 := luc 513840559 6 [2, 3, 7, 7, 11, 59, 2693] ⟨p2, p3, p7, p7, p11, p59, p2693, trivial⟩ (by decide +kernel)
theorem p529630061 : Nat.Prime 529630061 := luc 529630061 2 [2, 2, 5, 53, 61, 8191] ⟨p2, p2, p5, p53, p61, p8191, trivial⟩ (by decide +kernel)
theorem p542827877 : Nat.Prime 542827877 := luc 542827877 2 [2, 2, 23, 5900303] ⟨p2, p2, p23, p5900303, trivial⟩ (by decide +kernel)
theorem p576121199 : Nat.Prime 576121199 := luc 576121199 11 [2, 288060599] ⟨p2, p288060599, trivial⟩ (by decide +kernel)
theorem p626306663 : Nat.Prime 626306663 := luc 626306663 5 [2, 401, 780931] ⟨p2, p401, p780931, trivial⟩ (by decide +kernel)
theorem p629789819 : Nat.Prime 629789819 := luc 629789819 7 [2, 7, 23, 139, 14071] ⟨p2, p7, p23, p139, p14071, trivial⟩ (by decide +kernel)
theorem p658319261 : Nat.Prime 658319261 := luc 658319261 2 [2, 2, 5, 1783, 18461] ⟨p2, p2, p5, p1783, p18461, trivial⟩ (by decide +kernel)
theorem p659954929 : Nat.Prime 659954929 := luc 659954929 11 [2, 2, 2, 2, 3, 13749061] ⟨p2, p2, p2, p2, p3, p13749061, trivial⟩ (by decide +kernel)
theorem p661682191 : Nat.Prime 661682191 := luc 661682191 6 [2, 3, 5, 13, 41, 41381] ⟨p2, p3, p5, p13, p41, p41381, trivial⟩ (by decide +kernel)
theorem p664357157 : Nat.Prime 664357157 := luc 664357157 2 [2, 2, 31, 5357719] ⟨p2, p2, p31, p5357719, trivial⟩ (by decide +kernel)
theorem p709062517 : Nat.Prime 709062517 := luc 709062517 6 [2, 2, 3, 3, 71, 277411] ⟨p2, p2, p3, p3, p71, p277411, trivial⟩ (by decide +kernel)
theorem p752837773 : Nat.Prime 752837773 := luc 752837773 5 [2, 2, 3, 2843, 22067] ⟨p2, p2, p3, p2843, p22067, trivial⟩ (by decide +kernel)
theorem p862088651 : Nat.Prime 862088651 := luc 862088651 2 [2, 5, 5, 17241773] ⟨p2, p5, p5, p17241773, trivial⟩ (by decide +kernel)
theorem p883300283 : Nat.Prime 883300283 := luc 883300283 2 [2, 13759, 32099] ⟨p2, p13759, p32099, trivial⟩ (by decide +kernel)
theorem p928750237 : Nat.Prime 928750237 := luc 928750237 5 [2, 2, 3, 77395853] ⟨p2, p2, p3, p77395853, trivial⟩ (by decide +kernel)
theorem p951808411 : Nat.Prime 951808411 := luc 951808411 2 [2, 3, 3, 5, 7, 17, 181, 491] ⟨p2, p3, p3, p5, p7, p17, p181, p491, trivial⟩ (by decide +kernel)
theorem p973769081 : Nat.Prime 973769081 := luc 973769081 3 [2, 2, 2, 5, 24344227] ⟨p2, p2, p2, p5, p24344227, trivial⟩ (by decide +kernel)
theorem p1011435487 : Nat.Prime 1011435487 := luc 1011435487 5 [2, 3, 103, 1636627] ⟨p2, p3, p103, p1636627, trivial⟩ (by decide +kernel)
theorem p1030751731 : Nat.Prime 1030751731 := luc 1030751731 2 [2, 3, 3, 3, 3, 5, 71, 17923] ⟨p2, p3, p3, p3, p3, p5, p71, p17923, trivial⟩ (by decide +kernel)
theorem p1055529107 : Nat.Prime 1055529107 := luc 1055529107 2 [2, 31, 107, 107, 1487] ⟨p2, p31, p107, p107, p1487, trivial⟩ (by decide +kernel)
theorem p1093212193 : Nat.Prime 1093212193 := luc 1093212193 5 [2, 2, 2, 2, 2, 3, 41, 277747] ⟨p2, p2, p2, p2, p2, p3, p41, p277747, trivial⟩ (by decide +kernel)
theorem p1174575361 : Nat.Prime 1174575361 := luc 1174575361 13 [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 37, 1181] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p3, p5, p7, p37, p1181, trivial⟩ (by decide +kernel)
theorem p1186500281 : Nat.Prime 1186500281 := luc 1186500281 3 [2, 2, 2, 5, 7, 4237501] ⟨p2, p2, p2, p5, p7, p4237501, trivial⟩ (by decide +kernel)
theorem p1200562723 : Nat.Prime 1200562723 := luc 1200562723 2 [2, 3, 3, 3, 3, 401, 18481] ⟨p2, p3, p3, p3, p3, p401, p18481, trivial⟩ (by decide +kernel)
theorem p1222688287 : Nat.Prime 1222688287 := luc 1222688287 3 [2, 3, 3, 307, 221261] ⟨p2, p3, p3, p307, p221261, trivial⟩ (by decide +kernel)
theorem p1289468951 : Nat.Prime 1289468951 := luc 1289468951 11 [2, 5, 5, 7, 11, 43, 7789] ⟨p2, p5, p5, p7, p11, p43, p7789, trivial⟩ (by decide +kernel)
theorem p1359729979 : Nat.Prime 1359729979 := luc 1359729979 2 [2, 3, 5531, 40973] ⟨p2, p3, p5531, p40973, trivial⟩ (by decide +kernel)
theorem p1367749711 : Nat.Prime 1367749711 := luc 1367749711 3 [2, 3, 3, 5, 241, 63059] ⟨p2, p3, p3, p5, p241, p63059, trivial⟩ (by decide +kernel)
theorem p1524836569 : Nat.Prime 1524836569 := luc 1524836569 31 [2, 2, 2, 3, 63534857] ⟨p2, p2, p2, p3, p63534857, trivial⟩ (by decide +kernel)
theorem p1542639667 : Nat.Prime 1542639667 := luc 1542639667 5 [2, 3, 257106611] ⟨p2, p3, p257106611, trivial⟩ (by decide +kernel)
theorem p1589676757 : Nat.Prime 1589676757 := luc 1589676757 2 [2, 2, 3, 83, 1596061] ⟨p2, p2, p3, p83, p1596061, trivial⟩ (by decide +kernel)
theorem p1608729139 : Nat.Prime 1608729139 := luc 1608729139 2 [2, 3, 3, 89373841] ⟨p2, p3, p3, p89373841, trivial⟩ (by decide +kernel)
theorem p1632803119 : Nat.Prime 1632803119 := luc 1632803119 15 [2, 3, 37, 53, 73, 1901] ⟨p2, p3, p37, p53, p73, p1901, trivial⟩ (by decide +kernel)
theorem p1776336977 : Nat.Prime 1776336977 := luc 1776336977 3 [2, 2, 2, 2, 53, 2094737] ⟨p2, p2, p2, p2, p53, p2094737, trivial⟩ (by decide +kernel)
theorem p1801270613 : Nat.Prime 1801270613 := luc 1801270613 2 [2, 2, 67, 6721159] ⟨p2, p2, p67, p6721159, trivial⟩ (by decide +kernel)
theorem p1995241111 : Nat.Prime 1995241111 := luc 1995241111 6 [2, 3, 5, 19, 73, 47951] ⟨p2, p3, p5, p19, p73, p47951, trivial⟩ (by decide +kernel)
theorem p2122616399 : Nat.Prime 2122616399 := luc 2122616399 7 [2, 7, 7, 7, 53, 79, 739] ⟨p2, p7, p7, p7, p53, p79, p739, trivial⟩ (by decide +kernel)
theorem p2190822241 : Nat.Prime 2190822241 := luc 2190822241 7 [2, 2, 2, 2, 2, 3, 5, 827, 5519] ⟨p2, p2, p2, p2, p2, p3, p5, p827, p5519, trivial⟩ (by decide +kernel)
theorem p2198938789 : Nat.Prime 2198938789 := luc 2198938789 2 [2, 2, 3, 3, 61081633] ⟨p2, p2, p3, p3, p61081633, trivial⟩ (by decide +kernel)
theorem p2243414083 : Nat.Prime 2243414083 := luc 2243414083 5 [2, 3, 7, 13, 577, 7121] ⟨p2, p3, p7, p13, p577, p7121, trivial⟩ (by decide +kernel)
theorem p2286256103 : Nat.Prime 2286256103 := luc 2286256103 5 [2, 13, 379, 232013] ⟨p2, p13, p379, p232013, trivial⟩ (by decide +kernel)
theorem p2336234423 : Nat.Prime 2336234423 := luc 2336234423 5 [2, 137, 8526403] ⟨p2, p137, p8526403, trivial⟩ (by decide +kernel)
theorem p2457347293 : Nat.Prime 2457347293 := luc 2457347293 2 [2, 2, 3, 3, 19, 3592613] ⟨p2, p2, p3, p3, p19, p3592613, trivial⟩ (by decide +kernel)
theorem p2639819717 : Nat.Prime 2639819717 := luc 2639819717 2 [2, 2, 659954929] ⟨p2, p2, p659954929, trivial⟩ (by decide +kernel)
theorem p2653160803 : Nat.Prime 2653160803 := luc 2653160803 2 [2, 3, 43, 71, 144839] ⟨p2, p3, p43, p71, p144839, trivial⟩ (by decide +kernel)
theorem p2789120431 : Nat.Prime 2789120431 := luc 2789120431 6 [2, 3, 3, 5, 30990227] ⟨p2, p3, p3, p5, p30990227, trivial⟩ (by decide +kernel)
theorem p2978476069 : Nat.Prime 2978476069 := luc 2978476069 2 [2, 2, 3, 7523, 32993] ⟨p2, p2, p3, p7523, p32993, trivial⟩ (by decide +kernel)
theorem p3011351093 : Nat.Prime 3011351093 := luc 3011351093 2 [2, 2, 752837773] ⟨p2, p2, p752837773, trivial⟩ (by decide +kernel)
theorem p3416449979 : Nat.Prime 3416449979 := luc 3416449979 2 [2, 16963, 100703] ⟨p2, p16963, p100703, trivial⟩ (by decide +kernel)
theorem p3590458489 : Nat.Prime 3590458489 := luc 3590458489 13 [2, 2, 2, 3, 3, 3, 3, 83, 241, 277] ⟨p2, p2, p2, p3, p3, p3, p3, p83, p241, p277, trivial⟩ (by decide +kernel)
theorem p3658193053 : Nat.Prime 3658193053 := luc 3658193053 6 [2, 2, 3, 29, 10512049] ⟨p2, p2, p3, p29, p10512049, trivial⟩ (by decide +kernel)
theorem p3683482087 : Nat.Prime 3683482087 := luc 3683482087 3 [2, 3, 53, 103, 112459] ⟨p2, p3, p53, p103, p112459, trivial⟩ (by decide +kernel)
theorem p3875319131 : Nat.Prime 3875319131 := luc 3875319131 2 [2, 5, 387531913] ⟨p2, p5, p387531913, trivial⟩ (by decide +kernel)
theorem p3945333251 : Nat.Prime 3945333251 := luc 3945333251 2 [2, 5, 5, 5, 53, 167, 1783] ⟨p2, p5, p5, p5, p53, p167, p1783, trivial⟩ (by decide +kernel)
theorem p4071463607 : Nat.Prime 4071463607 := luc 4071463607 5 [2, 7, 7, 79, 525893] ⟨p2, p7, p7, p79, p525893, trivial⟩ (by decide +kernel)
theorem p4180718431 : Nat.Prime 4180718431 := luc 4180718431 3 [2, 3, 3, 5, 7, 37, 43, 43, 97] ⟨p2, p3, p3, p5, p7, p37, p43, p43, p97, trivial⟩ (by decide +kernel)
theorem p4277743237 : Nat.Prime 4277743237 := luc 4277743237 2 [2, 2, 3, 3, 13, 9140477] ⟨p2, p2, p3, p3, p13, p9140477, trivial⟩ (by decide +kernel)
theorem p4483620839 : Nat.Prime 4483620839 := luc 4483620839 11 [2, 67, 1889, 17713] ⟨p2, p67, p1889, p17713, trivial⟩ (by decide +kernel)
theorem p4502028931 : Nat.Prime 4502028931 := luc 4502028931 3 [2, 3, 5, 7, 211, 101603] ⟨p2, p3, p5, p7, p211, p101603, trivial⟩ (by decide +kernel)
theorem p4627215419 : Nat.Prime 4627215419 := luc 4627215419 2 [2, 7, 330515387] ⟨p2, p7, p330515387, trivial⟩ (by decide +kernel)
theorem p4849647251 : Nat.Prime 4849647251 := luc 4849647251 7 [2, 5, 5, 5, 7, 587, 4721] ⟨p2, p5, p5, p5, p7, p587, p4721, trivial⟩ (by decide +kernel)
theorem p4895258827 : Nat.Prime 4895258827 := luc 4895258827 5 [2, 3, 83, 761, 12917] ⟨p2, p3, p83, p761, p12917, trivial⟩ (by decide +kernel)
theorem p4944709691 : Nat.Prime 4944709691 := luc 4944709691 6 [2, 5, 233, 2122193] ⟨p2, p5, p233, p2122193, trivial⟩ (by decide +kernel)
theorem p4961111357 : Nat.Prime 4961111357 := luc 4961111357 2 [2, 2, 19, 41, 433, 3677] ⟨p2, p2, p19, p41, p433, p3677, trivial⟩ (by decide +kernel)
theorem p5567588951 : Nat.Prime 5567588951 := luc 5567588951 11 [2, 5, 5, 7, 11, 61, 151, 157] ⟨p2, p5, p5, p7, p11, p61, p151, p157, trivial⟩ (by decide +kernel)
theorem p5572501423 : Nat.Prime 5572501423 := luc 5572501423 3 [2, 3, 928750237] ⟨p2, p3, p928750237, trivial⟩ (by decide +kernel)
theorem p5602441751 : Nat.Prime 5602441751 := luc 5602441751 7 [2, 5, 5, 5, 2311, 9697] ⟨p2, p5, p5, p5, p2311, p9697, trivial⟩ (by decide +kernel)
theorem p5790657881 : Nat.Prime 5790657881 := luc 5790657881 3 [2, 2, 2, 5, 7, 113, 397, 461] ⟨p2, p2, p2, p5, p7, p113, p397, p461, trivial⟩ (by decide +kernel)
theorem p5803534147 : Nat.Prime 5803534147 := luc 5803534147 3 [2, 3, 22721, 42571] ⟨p2, p3, p22721, p42571, trivial⟩ (by decide +kernel)
theorem p6095940469 : Nat.Prime 6095940469 := luc 6095940469 2 [2, 2, 3, 19, 26736581] ⟨p2, p2, p3, p19, p26736581, trivial⟩ (by decide +kernel)
theorem p6130629943 : Nat.Prime 6130629943 := luc 6130629943 5 [2, 3, 1123, 909859] ⟨p2, p3, p1123, p909859, trivial⟩ (by decide +kernel)
theorem p6131370551 : Nat.Prime 6131370551 := luc 6131370551 11 [2, 5, 5, 809, 151579] ⟨p2, p5, p5, p809, p151579, trivial⟩ (by decide +kernel)
theorem p6250853993 : Nat.Prime 6250853993 := luc 6250853993 3 [2, 2, 2, 173, 281, 16073] ⟨p2, p2, p2, p173, p281, p16073, trivial⟩ (by decide +kernel)
theorem p6792408937 : Nat.Prime 6792408937 := luc 6792408937 5 [2, 2, 2, 3, 3, 94339013] ⟨p2, p2, p2, p3, p3, p94339013, trivial⟩ (by decide +kernel)
theorem p6884924477 : Nat.Prime 6884924477 := luc 6884924477 2 [2, 2, 3137, 548687] ⟨p2, p2, p3137, p548687, trivial⟩ (by decide +kernel)
theorem p6967962691 : Nat.Prime 6967962691 := luc 6967962691 7 [2, 3, 5, 13, 31, 576341] ⟨p2, p3, p5, p13, p31, p576341, trivial⟩ (by decide +kernel)
theorem p7241005883 : Nat.Prime 7241005883 := luc 7241005883 2 [2, 11, 29, 11349539] ⟨p2, p11, p29, p11349539, trivial⟩ (by decide +kernel)
theorem p7279541651 : Nat.Prime 7279541651 := luc 7279541651 7 [2, 5, 5, 947, 153739] ⟨p2, p5, p5, p947, p153739, trivial⟩ (by decide +kernel)
theorem p7478951041 : Nat.Prime 7478951041 := luc 7478951041 19 [2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 11, 41, 2879] ⟨p2, p2, p2, p2, p2, p2, p2, p3, p3, p5, p11, p41, p2879, trivial⟩ (by decide +kernel)
theorem p7640286127 : Nat.Prime 7640286127 := luc 7640286127 5 [2, 3, 11, 53, 2184187] ⟨p2, p3, p11, p53, p2184187, trivial⟩ (by decide +kernel)
theorem p8864744489 : Nat.Prime 8864744489 := luc 8864744489 3 [2, 2, 2, 73, 15179357] ⟨p2, p2, p2, p73, p15179357, trivial⟩ (by decide +kernel)
theorem p9199201337 : Nat.Prime 9199201337 := luc 9199201337 3 [2, 2, 2, 13, 13, 47, 71, 2039] ⟨p2, p2, p2, p13, p13, p47, p71, p2039, trivial⟩ (by decide +kernel)
theorem p9309399863 : Nat.Prime 9309399863 := luc 9309399863 5 [2, 7, 53, 12546361] ⟨p2, p7, p53, p12546361, trivial⟩ (by decide +kernel)
theorem p9335652881 : Nat.Prime 9335652881 := luc 9335652881 3 [2, 2, 2, 2, 5, 373, 312857] ⟨p2, p2, p2, p2, p5, p373, p312857, trivial⟩ (by decide +kernel)
theorem p9463372271 : Nat.Prime 9463372271 := luc 9463372271 11 [2, 5, 11, 137, 627961] ⟨p2, p5, p11, p137, p627961, trivial⟩ (by decide +kernel)
theorem p9529668961 : Nat.Prime 9529668961 := luc 9529668961 22 [2, 2, 2, 2, 2, 3, 5, 7, 7, 419, 967] ⟨p2, p2, p2, p2, p2, p3, p5, p7, p7, p419, p967, trivial⟩ (by decide +kernel)
theorem p9587548469 : Nat.Prime 9587548469 := luc 9587548469 2 [2, 2, 1471, 1629427] ⟨p2, p2, p1471, p1629427, trivial⟩ (by decide +kernel)
theorem p9829828199 : Nat.Prime 9829828199 := luc 9829828199 7 [2, 479, 10260781] ⟨p2, p479, p10260781, trivial⟩ (by decide +kernel)
theorem p10891543231 : Nat.Prime 10891543231 := luc 10891543231 15 [2, 3, 3, 3, 5, 727, 55487] ⟨p2, p3, p3, p3, p5, p727, p55487, trivial⟩ (by decide +kernel)
theorem p11135177903 : Nat.Prime 11135177903 := luc 11135177903 5 [2, 5567588951] ⟨p2, p5567588951, trivial⟩ (by decide +kernel)
theorem p11421700933 : Nat.Prime 11421700933 := luc 11421700933 2 [2, 2, 3, 951808411] ⟨p2, p2, p3, p951808411, trivial⟩ (by decide +kernel)
theorem p11494933069 : Nat.Prime 11494933069 := luc 11494933069 2 [2, 2, 3, 47, 127, 160481] ⟨p2, p2, p3, p47, p127, p160481, trivial⟩ (by decide +kernel)
theorem p12048239821 : Nat.Prime 12048239821 := luc 12048239821 2 [2, 2, 3, 5, 200803997] ⟨p2, p2, p3, p5, p200803997, trivial⟩ (by decide +kernel)
theorem p12069556123 : Nat.Prime 12069556123 := luc 12069556123 2 [2, 3, 13, 53, 1217, 2399] ⟨p2, p3, p13, p53, p1217, p2399, trivial⟩ (by decide +kernel)
theorem p13767965677 : Nat.Prime 13767965677 := luc 13767965677 2 [2, 2, 3, 3, 5827, 65633] ⟨p2, p2, p3, p3, p5827, p65633, trivial⟩ (by decide +kernel)
theorem p14280269743 : Nat.Prime 14280269743 := luc 14280269743 3 [2, 3, 3, 41, 19349959] ⟨p2, p3, p3, p41, p19349959, trivial⟩ (by decide +kernel)
theorem p14406752677 : Nat.Prime 14406752677 := luc 14406752677 2 [2, 2, 3, 1200562723] ⟨p2, p2, p3, p1200562723, trivial⟩ (by decide +kernel)
theorem p15114955657 : Nat.Prime 15114955657 := luc 15114955657 11 [2, 2, 2, 3, 629789819] ⟨p2, p2, p2, p3, p629789819, trivial⟩ (by decide +kernel)
theorem p15145097131 : Nat.Prime 15145097131 := luc 15145097131 2 [2, 3, 3, 5, 8923, 18859] ⟨p2, p3, p3, p5, p8923, p18859, trivial⟩ (by decide +kernel)
theorem p15305436199 : Nat.Prime 15305436199 := luc 15305436199 3 [2, 3, 3, 13, 29, 239, 9437] ⟨p2, p3, p3, p13, p29, p239, p9437, trivial⟩ (by decide +kernel)
theorem p16611534661 : Nat.Prime 16611534661 := luc 16611534661 6 [2, 2, 3, 5, 7, 29, 1363837] ⟨p2, p2, p3, p5, p7, p29, p1363837, trivial⟩ (by decide +kernel)
theorem p16952816927 : Nat.Prime 16952816927 := luc 16952816927 5 [2, 29, 292289947] ⟨p2, p29, p292289947, trivial⟩ (by decide +kernel)
theorem p17013708457 : Nat.Prime 17013708457 := luc 17013708457 10 [2, 2, 2, 3, 10301, 68819] ⟨p2, p2, p2, p3, p10301, p68819, trivial⟩ (by decide +kernel)
theorem p17405132567 : Nat.Prime 17405132567 := luc 17405132567 5 [2, 67, 129889049] ⟨p2, p67, p129889049, trivial⟩ (by decide +kernel)
theorem p17779555133 : Nat.Prime 17779555133 := luc 17779555133 2 [2, 2, 29, 153272027] ⟨p2, p2, p29, p153272027, trivial⟩ (by decide +kernel)
theorem p17866704887 : Nat.Prime 17866704887 := luc 17866704887 5 [2, 73, 2309, 52999] ⟨p2, p73, p2309, p52999, trivial⟩ (by decide +kernel)
theorem p21298681741 : Nat.Prime 21298681741 := luc 21298681741 11 [2, 2, 3, 5, 7, 43, 1179329] ⟨p2, p2, p3, p5, p7, p43, p1179329, trivial⟩ (by decide +kernel)
theorem p21581303479 : Nat.Prime 21581303479 := luc 21581303479 3 [2, 3, 7, 513840559] ⟨p2, p3, p7, p513840559, trivial⟩ (by decide +kernel)
theorem p21677409239 : Nat.Prime 21677409239 := luc 21677409239 13 [2, 4523, 2396353] ⟨p2, p4523, p2396353, trivial⟩ (by decide +kernel)
theorem p21832164797 : Nat.Prime 21832164797 := luc 21832164797 3 [2, 2, 13, 17, 37, 667487] ⟨p2, p2, p13, p17, p37, p667487, trivial⟩ (by decide +kernel)
theorem p23070564641 : Nat.Prime 23070564641 := luc 23070564641 3 [2, 2, 2, 2, 2, 5, 607, 237547] ⟨p2, p2, p2, p2, p2, p5, p607, p237547, trivial⟩ (by decide +kernel)
theorem p23071740581 : Nat.Prime 23071740581 := luc 23071740581 2 [2, 2, 5, 7, 41, 53, 181, 419] ⟨p2, p2, p5, p7, p41, p53, p181, p419, trivial⟩ (by decide +kernel)
theorem p23544754829 : Nat.Prime 23544754829 := luc 23544754829 2 [2, 2, 7, 521, 1613981] ⟨p2, p2, p7, p521, p1613981, trivial⟩ (by decide +kernel)
theorem p26015473087 : Nat.Prime 26015473087 := luc 26015473087 3 [2, 3, 43, 100835167] ⟨p2, p3, p43, p100835167, trivial⟩ (by decide +kernel)
theorem p27524897467 : Nat.Prime 27524897467 := luc 27524897467 2 [2, 3, 11, 19, 1579, 13901] ⟨p2, p3, p11, p19, p1579, p13901, trivial⟩ (by decide +kernel)
theorem p27881416249 : Nat.Prime 27881416249 := luc 27881416249 13 [2, 2, 2, 3, 7, 165960811] ⟨p2, p2, p2, p3, p7, p165960811, trivial⟩ (by decide +kernel)
theorem p29012722279 : Nat.Prime 29012722279 := luc 29012722279 3 [2, 3, 61, 79269733] ⟨p2, p3, p61, p79269733, trivial⟩ (by decide +kernel)
theorem p31721166709 : Nat.Prime 31721166709 := luc 31721166709 13 [2, 2, 3, 7, 11, 547, 62761] ⟨p2, p2, p3, p7, p11, p547, p62761, trivial⟩ (by decide +kernel)
theorem p32176161293 : Nat.Prime 32176161293 := luc 32176161293 2 [2, 2, 11, 16421, 44533] ⟨p2, p2, p11, p16421, p44533, trivial⟩ (by decide +kernel)
theorem p33731603117 : Nat.Prime 33731603117 := luc 33731603117 2 [2, 2, 17, 496052987] ⟨p2, p2, p17, p496052987, trivial⟩ (by decide +kernel)
theorem p35595008431 : Nat.Prime 35595008431 := luc 35595008431 3 [2, 3, 5, 1186500281] ⟨p2, p3, p5, p1186500281, trivial⟩ (by decide +kernel)
theorem p35741712829 : Nat.Prime 35741712829 := luc 35741712829 6 [2, 2, 3, 2978476069] ⟨p2, p2, p3, p2978476069, trivial⟩ (by decide +kernel)
theorem p36315297743 : Nat.Prime 36315297743 := luc 36315297743 5 [2, 107, 137, 1103, 1123] ⟨p2, p107, p137, p1103, p1123, trivial⟩ (by decide +kernel)
theorem p38865212453 : Nat.Prime 38865212453 := luc 38865212453 2 [2, 2, 11, 883300283] ⟨p2, p2, p11, p883300283, trivial⟩ (by decide +kernel)
theorem p39127337443 : Nat.Prime 39127337443 := luc 39127337443 2 [2, 3, 3, 3, 2957, 245039] ⟨p2, p3, p3, p3, p2957, p245039, trivial⟩ (by decide +kernel)
theorem p42753716009 : Nat.Prime 42753716009 := luc 42753716009 3 [2, 2, 2, 2389, 2237009] ⟨p2, p2, p2, p2389, p2237009, trivial⟩ (by decide +kernel)
theorem p43071588187 : Nat.Prime 43071588187 := luc 43071588187 2 [2, 3, 11, 19, 37, 928307] ⟨p2, p3, p11, p19, p37, p928307, trivial⟩ (by decide +kernel)
theorem p45735471863 : Nat.Prime 45735471863 := luc 45735471863 5 [2, 19, 31, 31, 47, 26647] ⟨p2, p19, p31, p31, p47, p26647, trivial⟩ (by decide +kernel)
theorem p46054875103 : Nat.Prime 46054875103 := luc 46054875103 3 [2, 3, 23, 333730979] ⟨p2, p3, p23, p333730979, trivial⟩ (by decide +kernel)
theorem p47089509659 : Nat.Prime 47089509659 := luc 47089509659 2 [2, 23544754829] ⟨p2, p23544754829, trivial⟩ (by decide +kernel)
theorem p49657125389 : Nat.Prime 49657125389 := luc 49657125389 2 [2, 2, 13, 107, 431, 20707] ⟨p2, p2, p13, p107, p431, p20707, trivial⟩ (by decide +kernel)
theorem p53841937993 : Nat.Prime 53841937993 := luc 53841937993 5 [2, 2, 2, 3, 2243414083] ⟨p2, p2, p2, p3, p2243414083, trivial⟩ (by decide +kernel)
theorem p60670549367 : Nat.Prime 60670549367 := luc 60670549367 5 [2, 7, 3169, 1367501] ⟨p2, p7, p3169, p1367501, trivial⟩ (by decide +kernel)
theorem p63589664767 : Nat.Prime 63589664767 := luc 63589664767 5 [2, 3, 397, 26695913] ⟨p2, p3, p397, p26695913, trivial⟩ (by decide +kernel)
theorem p64584203659 : Nat.Prime 64584203659 := luc 64584203659 3 [2, 3, 13, 151, 5483461] ⟨p2, p3, p13, p151, p5483461, trivial⟩ (by decide +kernel)
theorem p69785228983 : Nat.Prime 69785228983 := luc 69785228983 6 [2, 3, 7, 47, 35352193] ⟨p2, p3, p7, p47, p35352193, trivial⟩ (by decide +kernel)
theorem p71890421509 : Nat.Prime 71890421509 := luc 71890421509 2 [2, 2, 3, 3, 3, 3, 3, 17, 29, 71, 2113] ⟨p2, p2, p3, p3, p3, p3, p3, p17, p29, p71, p2113, trivial⟩ (by decide +kernel)
theorem p72630595487 : Nat.Prime 72630595487 := luc 72630595487 5 [2, 36315297743] ⟨p2, p36315297743, trivial⟩ (by decide +kernel)
theorem p73822026851 : Nat.Prime 73822026851 := luc 73822026851 2 [2, 5, 5, 11, 13, 613, 16843] ⟨p2, p5, p5, p11, p13, p613, p16843, trivial⟩ (by decide +kernel)
theorem p78884116049 : Nat.Prime 78884116049 := luc 78884116049 3 [2, 2, 2, 2, 23, 23, 71, 131267] ⟨p2, p2, p2, p2, p23, p23, p71, p131267, trivial⟩ (by decide +kernel)
theorem p82319111689 : Nat.Prime 82319111689 := luc 82319111689 7 [2, 2, 2, 3, 11, 79, 3947023] ⟨p2, p2, p2, p3, p11, p79, p3947023, trivial⟩ (by decide +kernel)
theorem p88940861921 : Nat.Prime 88940861921 := luc 88940861921 6 [2, 2, 2, 2, 2, 5, 443, 1021, 1229] ⟨p2, p2, p2, p2, p2, p5, p443, p1021, p1229, trivial⟩ (by decide +kernel)
theorem p88977850249 : Nat.Prime 88977850249 := luc 88977850249 11 [2, 2, 2, 3, 7, 529630061] ⟨p2, p2, p2, p3, p7, p529630061, trivial⟩ (by decide +kernel)
theorem p89809481381 : Nat.Prime 89809481381 := luc 89809481381 14 [2, 2, 5, 23, 61, 181, 17683] ⟨p2, p2, p5, p23, p61, p181, p17683, trivial⟩ (by decide +kernel)
theorem p96756003233 : Nat.Prime 96756003233 := luc 96756003233 5 [2, 2, 2, 2, 2, 7, 2917, 148079] ⟨p2, p2, p2, p2, p2, p7, p2917, p148079, trivial⟩ (by decide +kernel)
theorem p99276789457 : Nat.Prime 99276789457 := luc 99276789457 5 [2, 2, 2, 2, 3, 3, 3, 3, 13, 13, 453269] ⟨p2, p2, p2, p2, p3, p3, p3, p3, p13, p13, p453269, trivial⟩ (by decide +kernel)
theorem p99337997593 : Nat.Prime 99337997593 := luc 99337997593 10 [2, 2, 2, 3, 3, 3, 3, 3, 1019, 50147] ⟨p2, p2, p2, p3, p3, p3, p3, p3, p1019, p50147, trivial⟩ (by decide +kernel)
theorem p100843951519 : Nat.Prime 100843951519 := luc 100843951519 6 [2, 3, 3, 5602441751] ⟨p2, p3, p3, p5602441751, trivial⟩ (by decide +kernel)
theorem p111638031917 : Nat.Prime 111638031917 := luc 111638031917 2 [2, 2, 31, 1277, 705017] ⟨p2, p2, p31, p1277, p705017, trivial⟩ (by decide +kernel)
theorem p129397311977 : Nat.Prime 129397311977 := luc 129397311977 3 [2, 2, 2, 37, 271, 881, 1831] ⟨p2, p2, p2, p37, p271, p881, p1831, trivial⟩ (by decide +kernel)
theorem p137177623811 : Nat.Prime 137177623811 := luc 137177623811 2 [2, 5, 29, 2887, 163847] ⟨p2, p5, p29, p2887, p163847, trivial⟩ (by decide +kernel)
theorem p143334637487 : Nat.Prime 143334637487 := luc 143334637487 5 [2, 47, 1524836569] ⟨p2, p47, p1524836569, trivial⟩ (by decide +kernel)
theorem p152658032507 : Nat.Prime 152658032507 := luc 152658032507 2 [2, 7, 1733, 6292063] ⟨p2, p7, p1733, p6292063, trivial⟩ (by decide +kernel)
theorem p157940201197 : Nat.Prime 157940201197 := luc 157940201197 2 [2, 2, 3, 3, 71, 1021, 60521] ⟨p2, p2, p3, p3, p71, p1021, p60521, trivial⟩ (by decide +kernel)
theorem p167540201729 : Nat.Prime 167540201729 := luc 167540201729 3 [2, 2, 2, 2, 2, 2, 2, 2, 17, 2437, 15797] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p17, p2437, p15797, trivial⟩ (by decide +kernel)
theorem p172310479477 : Nat.Prime 172310479477 := luc 172310479477 2 [2, 2, 3, 19, 2029, 372473] ⟨p2, p2, p3, p19, p2029, p372473, trivial⟩ (by decide +kernel)
theorem p177881723843 : Nat.Prime 177881723843 := luc 177881723843 2 [2, 88940861921] ⟨p2, p88940861921, trivial⟩ (by decide +kernel)
theorem p179691646643 : Nat.Prime 179691646643 := luc 179691646643 2 [2, 2237, 40163533] ⟨p2, p2237, p40163533, trivial⟩ (by decide +kernel)
theorem p182638874681 : Nat.Prime 182638874681 := luc 182638874681 3 [2, 2, 2, 5, 997, 4579711] ⟨p2, p2, p2, p5, p997, p4579711, trivial⟩ (by decide +kernel)
theorem p196568256163 : Nat.Prime 196568256163 := luc 196568256163 2 [2, 3, 21737, 1507171] ⟨p2, p3, p21737, p1507171, trivial⟩ (by decide +kernel)
theorem p212753867737 : Nat.Prime 212753867737 := luc 212753867737 5 [2, 2, 2, 3, 8864744489] ⟨p2, p2, p2, p3, p8864744489, trivial⟩ (by decide +kernel)
theorem p216930084467 : Nat.Prime 216930084467 := luc 216930084467 2 [2, 1499, 72358267] ⟨p2, p1499, p72358267, trivial⟩ (by decide +kernel)
theorem p217532003659 : Nat.Prime 217532003659 := luc 217532003659 11 [2, 3, 43, 13463, 62627] ⟨p2, p3, p43, p13463, p62627, trivial⟩ (by decide +kernel)
theorem p218288899709 : Nat.Prime 218288899709 := luc 218288899709 2 [2, 2, 11, 4961111357] ⟨p2, p2, p11, p4961111357, trivial⟩ (by decide +kernel)
theorem p223035140351 : Nat.Prime 223035140351 := luc 223035140351 7 [2, 5, 5, 11, 2179, 186103] ⟨p2, p5, p5, p11, p2179, p186103, trivial⟩ (by decide +kernel)
theorem p228494509073 : Nat.Prime 228494509073 := luc 228494509073 3 [2, 2, 2, 2, 101, 141395117] ⟨p2, p2, p2, p2, p101, p141395117, trivial⟩ (by decide +kernel)
theorem p248601292781 : Nat.Prime 248601292781 := luc 248601292781 10 [2, 2, 5, 23, 6217, 86929] ⟨p2, p2, p5, p23, p6217, p86929, trivial⟩ (by decide +kernel)
theorem p251070770521 : Nat.Prime 251070770521 := luc 251070770521 11 [2, 2, 2, 3, 3, 5, 19, 1069, 34337] ⟨p2, p2, p2, p3, p3, p5, p19, p1069, p34337, trivial⟩ (by decide +kernel)
theorem p252177885821 : Nat.Prime 252177885821 := luc 252177885821 3 [2, 2, 5, 7, 1801270613] ⟨p2, p2, p5, p7, p1801270613, trivial⟩ (by decide +kernel)
theorem p274355247623 : Nat.Prime 274355247623 := luc 274355247623 5 [2, 137177623811] ⟨p2, p137177623811, trivial⟩ (by decide +kernel)
theorem p293965747667 : Nat.Prime 293965747667 := luc 293965747667 2 [2, 139, 16519, 64013] ⟨p2, p139, p16519, p64013, trivial⟩ (by decide +kernel)
theorem p348152667349 : Nat.Prime 348152667349 := luc 348152667349 10 [2, 2, 3, 29012722279] ⟨p2, p2, p3, p29012722279, trivial⟩ (by decide +kernel)
theorem p363968450441 : Nat.Prime 363968450441 := luc 363968450441 6 [2, 2, 2, 5, 7, 7, 1831, 101419] ⟨p2, p2, p2, p5, p7, p7, p1831, p101419, trivial⟩ (by decide +kernel)
theorem p381892090687 : Nat.Prime 381892090687 := luc 381892090687 3 [2, 3, 587, 108430463] ⟨p2, p3, p587, p108430463, trivial⟩ (by decide +kernel)
theorem p413098163147 : Nat.Prime 413098163147 := luc 413098163147 2 [2, 23, 11827, 759313] ⟨p2, p23, p11827, p759313, trivial⟩ (by decide +kernel)
theorem p467677471927 : Nat.Prime 467677471927 := luc 467677471927 3 [2, 3, 7, 11135177903] ⟨p2, p3, p7, p11135177903, trivial⟩ (by decide +kernel)
theorem p470122958527 : Nat.Prime 470122958527 := luc 470122958527 5 [2, 3, 13, 13, 17, 971, 28087] ⟨p2, p3, p13, p13, p17, p971, p28087, trivial⟩ (by decide +kernel)
theorem p479377423451 : Nat.Prime 479377423451 := luc 479377423451 10 [2, 5, 5, 9587548469] ⟨p2, p5, p5, p9587548469, trivial⟩ (by decide +kernel)
theorem p522044137487 : Nat.Prime 522044137487 := luc 522044137487 5 [2, 476143, 548201] ⟨p2, p476143, p548201, trivial⟩ (by decide +kernel)
theorem p532614898969 : Nat.Prime 532614898969 := luc 532614898969 7 [2, 2, 2, 3, 67, 331228171] ⟨p2, p2, p2, p3, p67, p331228171, trivial⟩ (by decide +kernel)
theorem p543918066011 : Nat.Prime 543918066011 := luc 543918066011 2 [2, 5, 11, 4944709691] ⟨p2, p5, p11, p4944709691, trivial⟩ (by decide +kernel)
theorem p583444184347 : Nat.Prime 583444184347 := luc 583444184347 2 [2, 3, 3, 17, 2113, 902357] ⟨p2, p3, p3, p17, p2113, p902357, trivial⟩ (by decide +kernel)
theorem p608441832953 : Nat.Prime 608441832953 := luc 608441832953 3 [2, 2, 2, 17, 53, 97, 199, 4373] ⟨p2, p2, p2, p17, p53, p97, p199, p4373, trivial⟩ (by decide +kernel)
theorem p656970828623 : Nat.Prime 656970828623 := luc 656970828623 5 [2, 2939, 111767749] ⟨p2, p2939, p111767749, trivial⟩ (by decide +kernel)
theorem p660518404121 : Nat.Prime 660518404121 := luc 660518404121 15 [2, 2, 2, 5, 37, 103, 4332973] ⟨p2, p2, p2, p5, p37, p103, p4332973, trivial⟩ (by decide +kernel)
theorem p689241917909 : Nat.Prime 689241917909 := luc 689241917909 2 [2, 2, 172310479477] ⟨p2, p2, p172310479477, trivial⟩ (by decide +kernel)
theorem p734195953333 : Nat.Prime 734195953333 := luc 734195953333 2 [2, 2, 3, 3, 3, 3, 3, 3, 251781877] ⟨p2, p2, p3, p3, p3, p3, p3, p3, p251781877, trivial⟩ (by decide +kernel)
theorem p865559860439 : Nat.Prime 865559860439 := luc 865559860439 7 [2, 7, 13, 191, 24899599] ⟨p2, p7, p13, p191, p24899599, trivial⟩ (by decide +kernel)
theorem p870530122051 : Nat.Prime 870530122051 := luc 870530122051 2 [2, 3, 5, 5, 5803534147] ⟨p2, p3, p5, p5, p5803534147, trivial⟩ (by decide +kernel)
theorem p906810297629 : Nat.Prime 906810297629 := luc 906810297629 2 [2, 2, 127, 409, 4364449] ⟨p2, p2, p127, p409, p4364449, trivial⟩ (by decide +kernel)
theorem p918507853069 : Nat.Prime 918507853069 := luc 918507853069 2 [2, 2, 3, 13, 61, 2129, 45337] ⟨p2, p2, p3, p13, p61, p2129, p45337, trivial⟩ (by decide +kernel)
theorem p964314642451 : Nat.Prime 964314642451 := luc 964314642451 2 [2, 3, 5, 5, 29, 31, 7151017] ⟨p2, p3, p5, p5, p29, p31, p7151017, trivial⟩ (by decide +kernel)
theorem p1223123434681 : Nat.Prime 1223123434681 := luc 1223123434681 13 [2, 2, 2, 3, 5, 7, 773, 1883699] ⟨p2, p2, p2, p3, p5, p7, p773, p1883699, trivial⟩ (by decide +kernel)
theorem p1234416928127 : Nat.Prime 1234416928127 := luc 1234416928127 5 [2, 17, 49451, 734189] ⟨p2, p17, p49451, p734189, trivial⟩ (by decide +kernel)
theorem p1307350718767 : Nat.Prime 1307350718767 := luc 1307350718767 3 [2, 3, 3, 72630595487] ⟨p2, p3, p3, p72630595487, trivial⟩ (by decide +kernel)
theorem p1403311203487 : Nat.Prime 1403311203487 := luc 1403311203487 3 [2, 3, 3, 3, 19, 1367749711] ⟨p2, p3, p3, p3, p19, p1367749711, trivial⟩ (by decide +kernel)
theorem p1537708398931 : Nat.Prime 1537708398931 := luc 1537708398931 2 [2, 3, 3, 5, 11, 23, 23, 2936183] ⟨p2, p3, p3, p5, p11, p23, p23, p2936183, trivial⟩ (by decide +kernel)
theorem p1691322388057 : Nat.Prime 1691322388057 := luc 1691322388057 5 [2, 2, 2, 3, 3, 3, 7, 43, 853, 30497] ⟨p2, p2, p2, p3, p3, p3, p7, p43, p853, p30497, trivial⟩ (by decide +kernel)
theorem p1831401765821 : Nat.Prime 1831401765821 := luc 1831401765821 2 [2, 2, 5, 11, 43, 5623, 34429] ⟨p2, p2, p5, p11, p43, p5623, p34429, trivial⟩ (by decide +kernel)
theorem p1893790378481 : Nat.Prime 1893790378481 := luc 1893790378481 6 [2, 2, 2, 2, 5, 7, 11, 13, 23648731] ⟨p2, p2, p2, p2, p5, p7, p11, p13, p23648731, trivial⟩ (by decide +kernel)
theorem p1984684233227 : Nat.Prime 1984684233227 := luc 1984684233227 2 [2, 20047, 49500779] ⟨p2, p20047, p49500779, trivial⟩ (by decide +kernel)
theorem p2222276736349 : Nat.Prime 2222276736349 := luc 2222276736349 2 [2, 2, 3, 3, 19, 89, 36504973] ⟨p2, p2, p3, p3, p19, p89, p36504973, trivial⟩ (by decide +kernel)
theorem p2322646982609 : Nat.Prime 2322646982609 := luc 2322646982609 3 [2, 2, 2, 2, 19, 7640286127] ⟨p2, p2, p2, p2, p19, p7640286127, trivial⟩ (by decide +kernel)
theorem p2490344133803 : Nat.Prime 2490344133803 := luc 2490344133803 2 [2, 7, 177881723843] ⟨p2, p7, p177881723843, trivial⟩ (by decide +kernel)
theorem p2672015810687 : Nat.Prime 2672015810687 := luc 2672015810687 5 [2, 101, 317, 41728079] ⟨p2, p101, p317, p41728079, trivial⟩ (by decide +kernel)
theorem p2676421684213 : Nat.Prime 2676421684213 := luc 2676421684213 2 [2, 2, 3, 223035140351] ⟨p2, p2, p3, p223035140351, trivial⟩ (by decide +kernel)
theorem p2873578545403 : Nat.Prime 2873578545403 := luc 2873578545403 2 [2, 3, 8443, 56725069] ⟨p2, p3, p8443, p56725069, trivial⟩ (by decide +kernel)
theorem p2925124579283 : Nat.Prime 2925124579283 := luc 2925124579283 2 [2, 23, 63589664767] ⟨p2, p23, p63589664767, trivial⟩ (by decide +kernel)
theorem p2977728268061 : Nat.Prime 2977728268061 := luc 2977728268061 2 [2, 2, 5, 7, 13, 37, 44219309] ⟨p2, p2, p5, p7, p13, p37, p44219309, trivial⟩ (by decide +kernel)
theorem p3065384888441 : Nat.Prime 3065384888441 := luc 3065384888441 3 [2, 2, 2, 5, 7, 19, 79, 1201, 6073] ⟨p2, p2, p2, p5, p7, p19, p79, p1201, p6073, trivial⟩ (by decide +kernel)
theorem p3563477549911 : Nat.Prime 3563477549911 := luc 3563477549911 3 [2, 3, 3, 5, 53, 1999, 373717] ⟨p2, p3, p3, p5, p53, p1999, p373717, trivial⟩ (by decide +kernel)
theorem p3769265688197 : Nat.Prime 3769265688197 := luc 3769265688197 2 [2, 2, 53, 17779555133] ⟨p2, p2, p53, p17779555133, trivial⟩ (by decide +kernel)
theorem p3965174114977 : Nat.Prime 3965174114977 := luc 3965174114977 5 [2, 2, 2, 2, 2, 3, 3, 13767965677] ⟨p2, p2, p2, p2, p2, p3, p3, p13767965677, trivial⟩ (by decide +kernel)
theorem p4140131570293 : Nat.Prime 4140131570293 := luc 4140131570293 2 [2, 2, 3, 419, 2659, 309671] ⟨p2, p2, p3, p419, p2659, p309671, trivial⟩ (by decide +kernel)
theorem p4190075115701 : Nat.Prime 4190075115701 := luc 4190075115701 2 [2, 2, 5, 5, 59, 523, 1357901] ⟨p2, p2, p5, p5, p59, p523, p1357901, trivial⟩ (by decide +kernel)
theorem p4405175719999 : Nat.Prime 4405175719999 := luc 4405175719999 13 [2, 3, 734195953333] ⟨p2, p3, p734195953333, trivial⟩ (by decide +kernel)
theorem p4446525549691 : Nat.Prime 4446525549691 := luc 4446525549691 3 [2, 3, 3, 3, 5, 7, 19, 19, 6517061] ⟨p2, p3, p3, p3, p5, p7, p19, p19, p6517061, trivial⟩ (by decide +kernel)
theorem p4722521630179 : Nat.Prime 4722521630179 := luc 4722521630179 3 [2, 3, 11, 83, 862088651] ⟨p2, p3, p11, p83, p862088651, trivial⟩ (by decide +kernel)
theorem p4732250537299 : Nat.Prime 4732250537299 := luc 4732250537299 2 [2, 3, 73, 251, 43044721] ⟨p2, p3, p73, p251, p43044721, trivial⟩ (by decide +kernel)
theorem p5232964967579 : Nat.Prime 5232964967579 := luc 5232964967579 2 [2, 2551, 21521, 47659] ⟨p2, p2551, p21521, p47659, trivial⟩ (by decide +kernel)
theorem p5986781893837 : Nat.Prime 5986781893837 := luc 5986781893837 2 [2, 2, 3, 3, 233, 449, 1069, 1487] ⟨p2, p2, p3, p3, p233, p449, p1069, p1487, trivial⟩ (by decide +kernel)
theorem p6071377584361 : Nat.Prime 6071377584361 := luc 6071377584361 7 [2, 2, 2, 3, 5, 11, 2269, 2027117] ⟨p2, p2, p2, p3, p5, p11, p2269, p2027117, trivial⟩ (by decide +kernel)
theorem p6708103517371 : Nat.Prime 6708103517371 := luc 6708103517371 2 [2, 3, 5, 77369, 2890091] ⟨p2, p3, p5, p77369, p2890091, trivial⟩ (by decide +kernel)
theorem p7299740091169 : Nat.Prime 7299740091169 := luc 7299740091169 19 [2, 2, 2, 2, 2, 3, 3, 7, 41, 101, 874403] ⟨p2, p2, p2, p2, p2, p3, p3, p7, p41, p101, p874403, trivial⟩ (by decide +kernel)
theorem p7307266202629 : Nat.Prime 7307266202629 := luc 7307266202629 2 [2, 2, 3, 7, 2141, 40631137] ⟨p2, p2, p3, p7, p2141, p40631137, trivial⟩ (by decide +kernel)
theorem p7370028426311 : Nat.Prime 7370028426311 := luc 7370028426311 17 [2, 5, 11, 10163, 6592567] ⟨p2, p5, p11, p10163, p6592567, trivial⟩ (by decide +kernel)
theorem p8046179836999 : Nat.Prime 8046179836999 := luc 8046179836999 3 [2, 3, 17, 78884116049] ⟨p2, p3, p17, p78884116049, trivial⟩ (by decide +kernel)
theorem p8265703139321 : Nat.Prime 8265703139321 := luc 8265703139321 3 [2, 2, 2, 5, 11, 199, 227, 415861] ⟨p2, p2, p2, p5, p11, p199, p227, p415861, trivial⟩ (by decide +kernel)
theorem p8314001188859 : Nat.Prime 8314001188859 := luc 8314001188859 2 [2, 37, 25303, 4440239] ⟨p2, p37, p25303, p4440239, trivial⟩ (by decide +kernel)
theorem p8615524724491 : Nat.Prime 8615524724491 := luc 8615524724491 3 [2, 3, 5, 19, 15114955657] ⟨p2, p3, p5, p19, p15114955657, trivial⟩ (by decide +kernel)
theorem p9094459714003 : Nat.Prime 9094459714003 := luc 9094459714003 3 [2, 3, 3, 13, 38865212453] ⟨p2, p3, p3, p13, p38865212453, trivial⟩ (by decide +kernel)
theorem p9313539365147 : Nat.Prime 9313539365147 := luc 9313539365147 2 [2, 179, 26015473087] ⟨p2, p179, p26015473087, trivial⟩ (by decide +kernel)
theorem p9869112329767 : Nat.Prime 9869112329767 := luc 9869112329767 3 [2, 3, 17, 96756003233] ⟨p2, p3, p17, p96756003233, trivial⟩ (by decide +kernel)
theorem p11236488830767 : Nat.Prime 11236488830767 := luc 11236488830767 5 [2, 3, 3, 23, 37, 53, 1831, 7559] ⟨p2, p3, p3, p23, p37, p53, p1831, p7559, trivial⟩ (by decide +kernel)
theorem p11494314181613 : Nat.Prime 11494314181613 := luc 11494314181613 2 [2, 2, 2873578545403] ⟨p2, p2, p2873578545403, trivial⟩ (by decide +kernel)
theorem p12145122764639 : Nat.Prime 12145122764639 := luc 12145122764639 7 [2, 31, 31, 2843, 2222653] ⟨p2, p31, p31, p2843, p2222653, trivial⟩ (by decide +kernel)
theorem p12531927219697 : Nat.Prime 12531927219697 := luc 12531927219697 5 [2, 2, 2, 2, 3, 3, 41, 2122616399] ⟨p2, p2, p2, p2, p3, p3, p41, p2122616399, trivial⟩ (by decide +kernel)
theorem p12959414900183 : Nat.Prime 12959414900183 := luc 12959414900183 5 [2, 827, 37501, 208933] ⟨p2, p827, p37501, p208933, trivial⟩ (by decide +kernel)
theorem p13210368082421 : Nat.Prime 13210368082421 := luc 13210368082421 2 [2, 2, 5, 660518404121] ⟨p2, p2, p5, p660518404121, trivial⟩ (by decide +kernel)
theorem p14802290435203 : Nat.Prime 14802290435203 := luc 14802290435203 13 [2, 3, 572939, 4305953] ⟨p2, p3, p572939, p4305953, trivial⟩ (by decide +kernel)
theorem p16558449022099 : Nat.Prime 16558449022099 := luc 16558449022099 2 [2, 3, 3, 29, 31721166709] ⟨p2, p3, p3, p29, p31721166709, trivial⟩ (by decide +kernel)
theorem p19827742583653 : Nat.Prime 19827742583653 := luc 19827742583653 2 [2, 2, 3, 157, 76163, 138181] ⟨p2, p2, p3, p157, p76163, p138181, trivial⟩ (by decide +kernel)
theorem p24290245529279 : Nat.Prime 24290245529279 := luc 24290245529279 7 [2, 12145122764639] ⟨p2, p12145122764639, trivial⟩ (by decide +kernel)
theorem p25948550667463 : Nat.Prime 25948550667463 := luc 25948550667463 3 [2, 3, 401, 1949, 5533573] ⟨p2, p3, p401, p1949, p5533573, trivial⟩ (by decide +kernel)
theorem p27389136210101 : Nat.Prime 27389136210101 := luc 27389136210101 2 [2, 2, 5, 5, 7, 39127337443] ⟨p2, p2, p5, p5, p7, p39127337443, trivial⟩ (by decide +kernel)
theorem p29068270429543 : Nat.Prime 29068270429543 := luc 29068270429543 3 [2, 3, 293, 1193, 1399, 9907] ⟨p2, p3, p293, p1193, p1399, p9907, trivial⟩ (by decide +kernel)
theorem p32266299849827 : Nat.Prime 32266299849827 := luc 32266299849827 2 [2, 7, 52189, 44161331] ⟨p2, p7, p52189, p44161331, trivial⟩ (by decide +kernel)
theorem p39860964380431 : Nat.Prime 39860964380431 := luc 39860964380431 3 [2, 3, 3, 3, 5, 59, 211, 751, 15791] ⟨p2, p3, p3, p3, p5, p59, p211, p751, p15791, trivial⟩ (by decide +kernel)
theorem p40674069199403 : Nat.Prime 40674069199403 := luc 40674069199403 2 [2, 569, 35741712829] ⟨p2, p569, p35741712829, trivial⟩ (by decide +kernel)
theorem p42001001824627 : Nat.Prime 42001001824627 := luc 42001001824627 2 [2, 3, 3, 13, 179, 223, 821, 5477] ⟨p2, p3, p3, p13, p179, p223, p821, p5477, trivial⟩ (by decide +kernel)
theorem p42464139967663 : Nat.Prime 42464139967663 := luc 42464139967663 3 [2, 3, 7, 383, 2639819717] ⟨p2, p3, p7, p383, p2639819717, trivial⟩ (by decide +kernel)
theorem p46010377575247 : Nat.Prime 46010377575247 := luc 46010377575247 23 [2, 3, 7, 7, 29, 197, 27393293] ⟨p2, p3, p7, p7, p29, p197, p27393293, trivial⟩ (by decide +kernel)
theorem p46731657193813 : Nat.Prime 46731657193813 := luc 46731657193813 2 [2, 2, 3, 3, 2539, 511264903] ⟨p2, p2, p3, p3, p2539, p511264903, trivial⟩ (by decide +kernel)
theorem p48580491058559 : Nat.Prime 48580491058559 := luc 48580491058559 11 [2, 24290245529279] ⟨p2, p24290245529279, trivial⟩ (by decide +kernel)
theorem p51768621525583 : Nat.Prime 51768621525583 := luc 51768621525583 5 [2, 3, 3, 13, 41, 6287, 858269] ⟨p2, p3, p3, p13, p41, p6287, p858269, trivial⟩ (by decide +kernel)
theorem p58927361462803 : Nat.Prime 58927361462803 := luc 58927361462803 5 [2, 3, 3, 7, 467677471927] ⟨p2, p3, p3, p7, p467677471927, trivial⟩ (by decide +kernel)
theorem p61689097630423 : Nat.Prime 61689097630423 := luc 61689097630423 5 [2, 3, 3, 29, 152657, 774143] ⟨p2, p3, p3, p29, p152657, p774143, trivial⟩ (by decide +kernel)
theorem p62458256988601 : Nat.Prime 62458256988601 := luc 62458256988601 14 [2, 2, 2, 3, 5, 5, 11, 9463372271] ⟨p2, p2, p2, p3, p5, p5, p11, p9463372271, trivial⟩ (by decide +kernel)
theorem p68857464499181 : Nat.Prime 68857464499181 := luc 68857464499181 3 [2, 2, 5, 7, 293, 499, 1693, 1987] ⟨p2, p2, p5, p7, p293, p499, p1693, p1987, trivial⟩ (by decide +kernel)
theorem p69784552050253 : Nat.Prime 69784552050253 := luc 69784552050253 5 [2, 2, 3, 13, 107, 4180718431] ⟨p2, p2, p3, p13, p107, p4180718431, trivial⟩ (by decide +kernel)
theorem p71383470008183 : Nat.Prime 71383470008183 := luc 71383470008183 5 [2, 41, 870530122051] ⟨p2, p41, p870530122051, trivial⟩ (by decide +kernel)
theorem p83340048013133 : Nat.Prime 83340048013133 := luc 83340048013133 2 [2, 2, 1229, 16952816927] ⟨p2, p2, p1229, p16952816927, trivial⟩ (by decide +kernel)
theorem p91155602496001 : Nat.Prime 91155602496001 := luc 91155602496001 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 5, 7, 67824109] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p5, p5, p5, p7, p67824109, trivial⟩ (by decide +kernel)
theorem p96818575432049 : Nat.Prime 96818575432049 := luc 96818575432049 3 [2, 2, 2, 2, 113, 10093, 5305667] ⟨p2, p2, p2, p2, p113, p10093, p5305667, trivial⟩ (by decide +kernel)
theorem p103156910603207 : Nat.Prime 103156910603207 := luc 103156910603207 5 [2, 416851, 123733553] ⟨p2, p416851, p123733553, trivial⟩ (by decide +kernel)
theorem p103917831872891 : Nat.Prime 103917831872891 := luc 103917831872891 2 [2, 5, 7, 1113257, 1333511] ⟨p2, p5, p7, p1113257, p1333511, trivial⟩ (by decide +kernel)
theorem p107398138656829 : Nat.Prime 107398138656829 := luc 107398138656829 2 [2, 2, 3, 41, 218288899709] ⟨p2, p2, p3, p41, p218288899709, trivial⟩ (by decide +kernel)
theorem p110791662136193 : Nat.Prime 110791662136193 := luc 110791662136193 3 [2, 2, 2, 2, 2, 2, 2, 865559860439] ⟨p2, p2, p2, p2, p2, p2, p2, p865559860439, trivial⟩ (by decide +kernel)
theorem p117913071441941 : Nat.Prime 117913071441941 := luc 117913071441941 2 [2, 2, 5, 10861, 542827877] ⟨p2, p2, p5, p10861, p542827877, trivial⟩ (by decide +kernel)
theorem p124198805553113 : Nat.Prime 124198805553113 := luc 124198805553113 3 [2, 2, 2, 41, 1531, 247325209] ⟨p2, p2, p2, p41, p1531, p247325209, trivial⟩ (by decide +kernel)
theorem p140006820313121 : Nat.Prime 140006820313121 := luc 140006820313121 3 [2, 2, 2, 2, 2, 5, 19, 46054875103] ⟨p2, p2, p2, p2, p2, p5, p19, p46054875103, trivial⟩ (by decide +kernel)
theorem p147218912432827 : Nat.Prime 147218912432827 := luc 147218912432827 5 [2, 3, 13, 19, 99337997593] ⟨p2, p3, p13, p19, p99337997593, trivial⟩ (by decide +kernel)
theorem p163767847804087 : Nat.Prime 163767847804087 := luc 163767847804087 3 [2, 3, 89, 8419, 36427291] ⟨p2, p3, p89, p8419, p36427291, trivial⟩ (by decide +kernel)
theorem p164559779644607 : Nat.Prime 164559779644607 := luc 164559779644607 5 [2, 17, 43, 2543, 5987, 7393] ⟨p2, p17, p43, p2543, p5987, p7393, trivial⟩ (by decide +kernel)
theorem p166680096026267 : Nat.Prime 166680096026267 := luc 166680096026267 2 [2, 83340048013133] ⟨p2, p83340048013133, trivial⟩ (by decide +kernel)
theorem p167745511996273 : Nat.Prime 167745511996273 := luc 167745511996273 17 [2, 2, 2, 2, 3, 3, 7, 162251, 1025659] ⟨p2, p2, p2, p2, p3, p3, p7, p162251, p1025659, trivial⟩ (by decide +kernel)
theorem p225878525866321 : Nat.Prime 225878525866321 := luc 225878525866321 14 [2, 2, 2, 2, 3, 5, 97, 181, 53605999] ⟨p2, p2, p2, p2, p3, p5, p97, p181, p53605999, trivial⟩ (by decide +kernel)
theorem p238637854706701 : Nat.Prime 238637854706701 := luc 238637854706701 2 [2, 2, 3, 5, 5, 17, 101, 463284517] ⟨p2, p2, p3, p5, p5, p17, p101, p463284517, trivial⟩ (by decide +kernel)
theorem p265005877672189 : Nat.Prime 265005877672189 := luc 265005877672189 2 [2, 2, 3, 3, 1321, 5572501423] ⟨p2, p2, p3, p3, p1321, p5572501423, trivial⟩ (by decide +kernel)
theorem p274229265997871 : Nat.Prime 274229265997871 := luc 274229265997871 7 [2, 5, 31, 61, 857, 16921601] ⟨p2, p5, p31, p61, p857, p16921601, trivial⟩ (by decide +kernel)
theorem p342779629923541 : Nat.Prime 342779629923541 := luc 342779629923541 2 [2, 2, 3, 3, 3, 5, 79, 59833, 134293] ⟨p2, p2, p3, p3, p3, p5, p79, p59833, p134293, trivial⟩ (by decide +kernel)
theorem p375385780082503 : Nat.Prime 375385780082503 := luc 375385780082503 3 [2, 3, 3, 7, 7, 7, 7, 7, 10457, 118661] ⟨p2, p3, p3, p7, p7, p7, p7, p7, p10457, p118661, trivial⟩ (by decide +kernel)
theorem p432612968879969 : Nat.Prime 432612968879969 := luc 432612968879969 3 [2, 2, 2, 2, 2, 103, 3613, 4519, 8039] ⟨p2, p2, p2, p2, p2, p103, p3613, p4519, p8039, trivial⟩ (by decide +kernel)
theorem p497245088642023 : Nat.Prime 497245088642023 := luc 497245088642023 5 [2, 3, 3, 7, 7, 83, 6792408937] ⟨p2, p3, p3, p7, p7, p83, p6792408937, trivial⟩ (by decide +kernel)
theorem p554172295141189 : Nat.Prime 554172295141189 := luc 554172295141189 2 [2, 2, 3, 3, 3, 3, 41, 421, 3023, 32779] ⟨p2, p2, p3, p3, p3, p3, p41, p421, p3023, p32779, trivial⟩ (by decide +kernel)
theorem p588875649731309 : Nat.Prime 588875649731309 := luc 588875649731309 2 [2, 2, 147218912432827] ⟨p2, p2, p147218912432827, trivial⟩ (by decide +kernel)
theorem p633568174088929 : Nat.Prime 633568174088929 := luc 633568174088929 17 [2, 2, 2, 2, 2, 3, 13, 131, 3875319131] ⟨p2, p2, p2, p2, p2, p3, p13, p131, p3875319131, trivial⟩ (by decide +kernel)
theorem p745192833318679 : Nat.Prime 745192833318679 := luc 745192833318679 3 [2, 3, 124198805553113] ⟨p2, p3, p124198805553113, trivial⟩ (by decide +kernel)
theorem p840040921878727 : Nat.Prime 840040921878727 := luc 840040921878727 3 [2, 3, 140006820313121] ⟨p2, p3, p140006820313121, trivial⟩ (by decide +kernel)
theorem p910535904358747 : Nat.Prime 910535904358747 := luc 910535904358747 2 [2, 3, 29, 5232964967579] ⟨p2, p3, p29, p5232964967579, trivial⟩ (by decide +kernel)
theorem p1021719003241301 : Nat.Prime 1021719003241301 := luc 1021719003241301 2 [2, 2, 5, 5, 7, 13, 11329, 9910567] ⟨p2, p2, p5, p5, p7, p13, p11329, p9910567, trivial⟩ (by decide +kernel)
theorem p1284351695479477 : Nat.Prime 1284351695479477 := luc 1284351695479477 6 [2, 2, 3, 3, 13, 379, 7241005883] ⟨p2, p2, p3, p3, p13, p379, p7241005883, trivial⟩ (by decide +kernel)
theorem p1329499945634317 : Nat.Prime 1329499945634317 := luc 1329499945634317 2 [2, 2, 3, 110791662136193] ⟨p2, p2, p3, p110791662136193, trivial⟩ (by decide +kernel)
theorem p1390470917280901 : Nat.Prime 1390470917280901 := luc 1390470917280901 2 [2, 2, 3, 5, 5, 7, 13, 79, 1291, 499397] ⟨p2, p2, p3, p5, p5, p7, p13, p79, p1291, p499397, trivial⟩ (by decide +kernel)
theorem p1977564837074821 : Nat.Prime 1977564837074821 := luc 1977564837074821 6 [2, 2, 3, 5, 7, 479, 9829828199] ⟨p2, p2, p3, p5, p7, p479, p9829828199, trivial⟩ (by decide +kernel)
theorem p2193834127982969 : Nat.Prime 2193834127982969 := luc 2193834127982969 3 [2, 2, 2, 274229265997871] ⟨p2, p2, p2, p274229265997871, trivial⟩ (by decide +kernel)
theorem p2251591524571847 : Nat.Prime 2251591524571847 := luc 2251591524571847 5 [2, 16419643, 68563961] ⟨p2, p16419643, p68563961, trivial⟩ (by decide +kernel)
theorem p2357094458512121 : Nat.Prime 2357094458512121 := luc 2357094458512121 6 [2, 2, 2, 5, 58927361462803] ⟨p2, p2, p2, p5, p58927361462803, trivial⟩ (by decide +kernel)
theorem p2564637639348847 : Nat.Prime 2564637639348847 := luc 2564637639348847 3 [2, 3, 47, 9094459714003] ⟨p2, p3, p47, p9094459714003, trivial⟩ (by decide +kernel)
theorem p2651488597361887 : Nat.Prime 2651488597361887 := luc 2651488597361887 3 [2, 3, 5881, 249517, 301153] ⟨p2, p3, p5881, p249517, p301153, trivial⟩ (by decide +kernel)
theorem p2841100725813683 : Nat.Prime 2841100725813683 := luc 2841100725813683 2 [2, 6217, 228494509073] ⟨p2, p6217, p228494509073, trivial⟩ (by decide +kernel)
theorem p3098194413825569 : Nat.Prime 3098194413825569 := luc 3098194413825569 3 [2, 2, 2, 2, 2, 96818575432049] ⟨p2, p2, p2, p2, p2, p96818575432049, trivial⟩ (by decide +kernel)
theorem p3136840143580331 : Nat.Prime 3136840143580331 := luc 3136840143580331 6 [2, 5, 11, 23, 29, 42753716009] ⟨p2, p5, p11, p23, p29, p42753716009, trivial⟩ (by decide +kernel)
theorem p3511619837775767 : Nat.Prime 3511619837775767 := luc 3511619837775767 5 [2, 149, 3257297, 3617711] ⟨p2, p149, p3257297, p3617711, trivial⟩ (by decide +kernel)
theorem p3884592391219097 : Nat.Prime 3884592391219097 := luc 3884592391219097 3 [2, 2, 2, 23, 23, 13267, 69187409] ⟨p2, p2, p2, p23, p23, p13267, p69187409, trivial⟩ (by decide +kernel)
theorem p4525018534130447 : Nat.Prime 4525018534130447 := luc 4525018534130447 5 [2, 11, 439429, 468068017] ⟨p2, p11, p439429, p468068017, trivial⟩ (by decide +kernel)
theorem p4757644340293241 : Nat.Prime 4757644340293241 := luc 4757644340293241 3 [2, 2, 2, 5, 11, 23, 470122958527] ⟨p2, p2, p2, p5, p11, p23, p470122958527, trivial⟩ (by decide +kernel)
theorem p7142280533769541 : Nat.Prime 7142280533769541 := luc 7142280533769541 6 [2, 2, 3, 5, 24317, 4895258827] ⟨p2, p2, p3, p5, p24317, p4895258827, trivial⟩ (by decide +kernel)
theorem p7716293551828559 : Nat.Prime 7716293551828559 := luc 7716293551828559 11 [2, 23, 167745511996273] ⟨p2, p23, p167745511996273, trivial⟩ (by decide +kernel)
theorem p11442440409276127 : Nat.Prime 11442440409276127 := luc 11442440409276127 6 [2, 3, 23, 29, 1433, 1995241111] ⟨p2, p3, p23, p29, p1433, p1995241111, trivial⟩ (by decide +kernel)
theorem p12275969561983139 : Nat.Prime 12275969561983139 := luc 12275969561983139 2 [2, 11, 43, 479, 7069, 3832403] ⟨p2, p11, p43, p479, p7069, p3832403, trivial⟩ (by decide +kernel)
theorem p13938499829956439 : Nat.Prime 13938499829956439 := luc 13938499829956439 22 [2, 11, 633568174088929] ⟨p2, p11, p633568174088929, trivial⟩ (by decide +kernel)
theorem p14375305949332819 : Nat.Prime 14375305949332819 := luc 14375305949332819 2 [2, 3, 7, 1061227, 322522127] ⟨p2, p3, p7, p1061227, p322522127, trivial⟩ (by decide +kernel)
theorem p15271193291985187 : Nat.Prime 15271193291985187 := luc 15271193291985187 3 [2, 3, 39409, 64584203659] ⟨p2, p3, p39409, p64584203659, trivial⟩ (by decide +kernel)
theorem p17046604354882099 : Nat.Prime 17046604354882099 := luc 17046604354882099 3 [2, 3, 2841100725813683] ⟨p2, p3, p2841100725813683, trivial⟩ (by decide +kernel)
theorem p18761912580255083 : Nat.Prime 18761912580255083 := luc 18761912580255083 2 [2, 7, 6299, 212753867737] ⟨p2, p7, p6299, p212753867737, trivial⟩ (by decide +kernel)
theorem p18853892213841889 : Nat.Prime 18853892213841889 := luc 18853892213841889 11 [2, 2, 2, 2, 2, 3, 7, 3381269, 8297591] ⟨p2, p2, p2, p2, p2, p3, p7, p3381269, p8297591, trivial⟩ (by decide +kernel)
theorem p19008144412098689 : Nat.Prime 19008144412098689 := luc 19008144412098689 3 [2, 2, 2, 2, 2, 2, 2, 7, 11, 11, 19, 37, 347, 718723] ⟨p2, p2, p2, p2, p2, p2, p2, p7, p11, p11, p19, p37, p347, p718723, trivial⟩ (by decide +kernel)
theorem p21716293007619293 : Nat.Prime 21716293007619293 := luc 21716293007619293 2 [2, 2, 5987, 906810297629] ⟨p2, p2, p5987, p906810297629, trivial⟩ (by decide +kernel)
theorem p26526151337318359 : Nat.Prime 26526151337318359 := luc 26526151337318359 17 [2, 3, 11, 31, 25391, 510609403] ⟨p2, p3, p11, p31, p25391, p510609403, trivial⟩ (by decide +kernel)
theorem p27504253644752551 : Nat.Prime 27504253644752551 := luc 27504253644752551 6 [2, 3, 5, 5, 12107, 15145097131] ⟨p2, p3, p5, p5, p12107, p15145097131, trivial⟩ (by decide +kernel)
theorem p29765908919852033 : Nat.Prime 29765908919852033 := luc 29765908919852033 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 29068270429543] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p29068270429543, trivial⟩ (by decide +kernel)
theorem p29942886808513079 : Nat.Prime 29942886808513079 := luc 29942886808513079 7 [2, 37, 41, 9869112329767] ⟨p2, p37, p41, p9869112329767, trivial⟩ (by decide +kernel)
theorem p38957990519816461 : Nat.Prime 38957990519816461 := luc 38957990519816461 2 [2, 2, 3, 3, 3, 3, 3, 3, 5, 2672015810687] ⟨p2, p2, p3, p3, p3, p3, p3, p3, p5, p2672015810687, trivial⟩ (by decide +kernel)
theorem p43787160549634031 : Nat.Prime 43787160549634031 := luc 43787160549634031 17 [2, 5, 41, 83, 107, 1223, 9832741] ⟨p2, p5, p41, p83, p107, p1223, p9832741, trivial⟩ (by decide +kernel)
theorem p46862844553776319 : Nat.Prime 46862844553776319 := luc 46862844553776319 3 [2, 3, 21289439, 366870827] ⟨p2, p3, p21289439, p366870827, trivial⟩ (by decide +kernel)
theorem p47720112199283813 : Nat.Prime 47720112199283813 := luc 47720112199283813 2 [2, 2, 2683, 4446525549691] ⟨p2, p2, p2683, p4446525549691, trivial⟩ (by decide +kernel)
theorem p48724518446288467 : Nat.Prime 48724518446288467 := luc 48724518446288467 2 [2, 3, 295033, 27524897467] ⟨p2, p3, p295033, p27524897467, trivial⟩ (by decide +kernel)
theorem p54537970236983641 : Nat.Prime 54537970236983641 := luc 54537970236983641 13 [2, 2, 2, 3, 3, 5, 11, 227, 60670549367] ⟨p2, p2, p2, p3, p3, p5, p11, p227, p60670549367, trivial⟩ (by decide +kernel)
theorem p66024773691345013 : Nat.Prime 66024773691345013 := luc 66024773691345013 5 [2, 2, 3, 1249, 4405175719999] ⟨p2, p2, p3, p1249, p4405175719999, trivial⟩ (by decide +kernel)
theorem p68334315091108411 : Nat.Prime 68334315091108411 := luc 68334315091108411 2 [2, 3, 5, 43, 347, 152658032507] ⟨p2, p3, p5, p43, p347, p152658032507, trivial⟩ (by decide +kernel)
theorem p94184340281802241 : Nat.Prime 94184340281802241 := luc 94184340281802241 23 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 137, 1733, 51653333] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p5, p137, p1733, p51653333, trivial⟩ (by decide +kernel)
theorem p98425756383500239 : Nat.Prime 98425756383500239 := luc 98425756383500239 13 [2, 3, 7, 11, 17, 12531927219697] ⟨p2, p3, p7, p11, p17, p12531927219697, trivial⟩ (by decide +kernel)
theorem p118952931857705189 : Nat.Prime 118952931857705189 := luc 118952931857705189 3 [2, 2, 17, 59, 1217, 7879, 3092093] ⟨p2, p2, p17, p59, p1217, p7879, p3092093, trivial⟩ (by decide +kernel)
theorem p130948313055121091 : Nat.Prime 130948313055121091 := luc 130948313055121091 2 [2, 5, 3433, 10667, 15361, 23279] ⟨p2, p5, p3433, p10667, p15361, p23279, trivial⟩ (by decide +kernel)
theorem p131839940900151937 : Nat.Prime 131839940900151937 := luc 131839940900151937 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 17, 4951, 1359729979] ⟨p2, p2, p2, p2, p2, p2, p2, p3, p3, p17, p4951, p1359729979, trivial⟩ (by decide +kernel)
theorem p139597728824533141 : Nat.Prime 139597728824533141 := luc 139597728824533141 2 [2, 2, 3, 3, 5, 7, 281, 373, 15649, 67547] ⟨p2, p2, p3, p3, p5, p7, p281, p373, p15649, p67547, trivial⟩ (by decide +kernel)
theorem p150353927835639181 : Nat.Prime 150353927835639181 := luc 150353927835639181 2 [2, 2, 3, 5, 14957, 167540201729] ⟨p2, p2, p3, p5, p14957, p167540201729, trivial⟩ (by decide +kernel)
theorem p170922065213640269 : Nat.Prime 170922065213640269 := luc 170922065213640269 2 [2, 2, 11, 3884592391219097] ⟨p2, p2, p11, p3884592391219097, trivial⟩ (by decide +kernel)
theorem p191719588482186251 : Nat.Prime 191719588482186251 := luc 191719588482186251 2 [2, 5, 5, 5, 5, 5501, 27881416249] ⟨p2, p5, p5, p5, p5, p5501, p27881416249, trivial⟩ (by decide +kernel)
theorem p201258648112929653 : Nat.Prime 201258648112929653 := luc 201258648112929653 2 [2, 2, 7, 103, 69784552050253] ⟨p2, p2, p7, p103, p69784552050253, trivial⟩ (by decide +kernel)
theorem p261896626110242183 : Nat.Prime 261896626110242183 := luc 261896626110242183 5 [2, 130948313055121091] ⟨p2, p130948313055121091, trivial⟩ (by decide +kernel)
theorem p303533421501552161 : Nat.Prime 303533421501552161 := luc 303533421501552161 3 [2, 2, 2, 2, 2, 5, 5449, 348152667349] ⟨p2, p2, p2, p2, p2, p5, p5449, p348152667349, trivial⟩ (by decide +kernel)
theorem p318313816047820309 : Nat.Prime 318313816047820309 := luc 318313816047820309 2 [2, 2, 3, 26526151337318359] ⟨p2, p2, p3, p26526151337318359, trivial⟩ (by decide +kernel)
theorem p320133596971177061 : Nat.Prime 320133596971177061 := luc 320133596971177061 2 [2, 2, 5, 37, 432612968879969] ⟨p2, p2, p5, p37, p432612968879969, trivial⟩ (by decide +kernel)
theorem p338333897955779963 : Nat.Prime 338333897955779963 := luc 338333897955779963 2 [2, 83, 89, 373, 5521, 11120411] ⟨p2, p83, p89, p373, p5521, p11120411, trivial⟩ (by decide +kernel)
theorem p425035105348381217 : Nat.Prime 425035105348381217 := luc 425035105348381217 3 [2, 2, 2, 2, 2, 13, 1021719003241301] ⟨p2, p2, p2, p2, p2, p13, p1021719003241301, trivial⟩ (by decide +kernel)
theorem p501745922680903127 : Nat.Prime 501745922680903127 := luc 501745922680903127 5 [2, 461233, 543918066011] ⟨p2, p461233, p543918066011, trivial⟩ (by decide +kernel)
theorem p524251109934702901 : Nat.Prime 524251109934702901 := luc 524251109934702901 10 [2, 2, 3, 3, 5, 5, 31, 229, 1097, 74798527] ⟨p2, p2, p3, p3, p5, p5, p31, p229, p1097, p74798527, trivial⟩ (by decide +kernel)
theorem p598854821996350217 : Nat.Prime 598854821996350217 := luc 598854821996350217 3 [2, 2, 2, 11, 7057, 964314642451] ⟨p2, p2, p2, p11, p7057, p964314642451, trivial⟩ (by decide +kernel)
theorem p637714052085855361 : Nat.Prime 637714052085855361 := luc 637714052085855361 19 [2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 11, 23, 11483, 16332431] ⟨p2, p2, p2, p2, p2, p2, p2, p3, p5, p7, p11, p23, p11483, p16332431, trivial⟩ (by decide +kernel)
theorem p696377107211394263 : Nat.Prime 696377107211394263 := luc 696377107211394263 5 [2, 4217, 6841, 12069556123] ⟨p2, p4217, p6841, p12069556123, trivial⟩ (by decide +kernel)
theorem p802721424961718663 : Nat.Prime 802721424961718663 := luc 802721424961718663 5 [2, 53, 149, 2203, 23070564641] ⟨p2, p53, p149, p2203, p23070564641, trivial⟩ (by decide +kernel)
theorem p818009158160600723 : Nat.Prime 818009158160600723 := luc 818009158160600723 2 [2, 19, 83, 1033, 251070770521] ⟨p2, p19, p83, p1033, p251070770521, trivial⟩ (by decide +kernel)
theorem p863694745139257709 : Nat.Prime 863694745139257709 := luc 863694745139257709 2 [2, 2, 52783, 96337, 42463237] ⟨p2, p2, p52783, p96337, p42463237, trivial⟩ (by decide +kernel)
theorem p948137356199457091 : Nat.Prime 948137356199457091 := luc 948137356199457091 3 [2, 3, 3, 3, 5, 3511619837775767] ⟨p2, p3, p3, p3, p5, p3511619837775767, trivial⟩ (by decide +kernel)
theorem p1093349041457734577 : Nat.Prime 1093349041457734577 := luc 1093349041457734577 3 [2, 2, 2, 2, 68334315091108411] ⟨p2, p2, p2, p2, p68334315091108411, trivial⟩ (by decide +kernel)
theorem p1138466174290484807 : Nat.Prime 1138466174290484807 := luc 1138466174290484807 5 [2, 13, 43787160549634031] ⟨p2, p13, p43787160549634031, trivial⟩ (by decide +kernel)
theorem p1392754214422788527 : Nat.Prime 1392754214422788527 := luc 1392754214422788527 5 [2, 696377107211394263] ⟨p2, p696377107211394263, trivial⟩ (by decide +kernel)
theorem p1392888392345734399 : Nat.Prime 1392888392345734399 := luc 1392888392345734399 3 [2, 3, 3, 2153, 440227, 81643781] ⟨p2, p3, p3, p2153, p440227, p81643781, trivial⟩ (by decide +kernel)
theorem p1665341046007872647 : Nat.Prime 1665341046007872647 := luc 1665341046007872647 5 [2, 7, 118952931857705189] ⟨p2, p7, p118952931857705189, trivial⟩ (by decide +kernel)
theorem p1920801581827062367 : Nat.Prime 1920801581827062367 := luc 1920801581827062367 3 [2, 3, 320133596971177061] ⟨p2, p3, p320133596971177061, trivial⟩ (by decide +kernel)
theorem p2167314383961131567 : Nat.Prime 2167314383961131567 := luc 2167314383961131567 5 [2, 7, 7, 773, 941, 34457, 882367] ⟨p2, p7, p7, p773, p941, p34457, p882367, trivial⟩ (by decide +kernel)
theorem p3051189607148111041 : Nat.Prime 3051189607148111041 := luc 3051189607148111041 33 [2, 2, 2, 2, 2, 2, 3, 5, 4784057, 664357157] ⟨p2, p2, p2, p2, p2, p2, p3, p5, p4784057, p664357157, trivial⟩ (by decide +kernel)
theorem p3221222928900608627 : Nat.Prime 3221222928900608627 := luc 3221222928900608627 2 [2, 97, 151, 21839, 23957, 210173] ⟨p2, p97, p151, p21839, p23957, p210173, trivial⟩ (by decide +kernel)
theorem p3274249981183723631 : Nat.Prime 3274249981183723631 := luc 3274249981183723631 11 [2, 5, 11, 29765908919852033] ⟨p2, p5, p11, p29765908919852033, trivial⟩ (by decide +kernel)
theorem p4007551090310715611 : Nat.Prime 4007551090310715611 := luc 4007551090310715611 6 [2, 5, 13, 31, 453907, 2190822241] ⟨p2, p5, p13, p31, p453907, p2190822241, trivial⟩ (by decide +kernel)
theorem p4433060484173791559 : Nat.Prime 4433060484173791559 := luc 4433060484173791559 11 [2, 11, 2243669, 89809481381] ⟨p2, p11, p2243669, p89809481381, trivial⟩ (by decide +kernel)
theorem p4947866626603200589 : Nat.Prime 4947866626603200589 := luc 4947866626603200589 2 [2, 2, 3, 3, 3, 3, 15271193291985187] ⟨p2, p2, p3, p3, p3, p3, p15271193291985187, trivial⟩ (by decide +kernel)
theorem p6426543895640673667 : Nat.Prime 6426543895640673667 := luc 6426543895640673667 2 [2, 3, 17, 71, 103, 8615524724491] ⟨p2, p3, p17, p71, p103, p8615524724491, trivial⟩ (by decide +kernel)
theorem p7038023020455030517 : Nat.Prime 7038023020455030517 := luc 7038023020455030517 2 [2, 2, 3, 3, 11, 83, 383, 2083, 268404233] ⟨p2, p2, p3, p3, p11, p83, p383, p2083, p268404233, trivial⟩ (by decide +kernel)
theorem p8120013550938719113 : Nat.Prime 8120013550938719113 := luc 8120013550938719113 5 [2, 2, 2, 3, 338333897955779963] ⟨p2, p2, p2, p3, p338333897955779963, trivial⟩ (by decide +kernel)
theorem p11192193945677398447 : Nat.Prime 11192193945677398447 := luc 11192193945677398447 3 [2, 3, 3, 3, 13, 43, 8176159, 45348229] ⟨p2, p3, p3, p3, p13, p43, p8176159, p45348229, trivial⟩ (by decide +kernel)
theorem p11516606624579684981 : Nat.Prime 11516606624579684981 := luc 11516606624579684981 3 [2, 2, 5, 11, 43, 32977781, 36915773] ⟨p2, p2, p5, p11, p43, p32977781, p36915773, trivial⟩ (by decide +kernel)
theorem p11673649961920341649 : Nat.Prime 11673649961920341649 := luc 11673649961920341649 13 [2, 2, 2, 2, 3, 3, 11, 1231, 5986781893837] ⟨p2, p2, p2, p2, p3, p3, p11, p1231, p5986781893837, trivial⟩ (by decide +kernel)
theorem p11930375106308402917 : Nat.Prime 11930375106308402917 := luc 11930375106308402917 5 [2, 2, 3, 94597, 267133, 39343043] ⟨p2, p2, p3, p94597, p267133, p39343043, trivial⟩ (by decide +kernel)
theorem p12134755614586512811 : Nat.Prime 12134755614586512811 := luc 12134755614586512811 2 [2, 3, 5, 7, 7, 41, 59, 191, 17866704887] ⟨p2, p3, p5, p7, p7, p41, p59, p191, p17866704887, trivial⟩ (by decide +kernel)
theorem p17616404873469852071 : Nat.Prime 17616404873469852071 := luc 17616404873469852071 17 [2, 5, 127, 192949, 71890421509] ⟨p2, p5, p127, p192949, p71890421509, trivial⟩ (by decide +kernel)
theorem p18161421696839514481 : Nat.Prime 18161421696839514481 := luc 18161421696839514481 7 [2, 2, 2, 2, 3, 5, 311, 587, 95527, 4339243] ⟨p2, p2, p2, p2, p3, p5, p311, p587, p95527, p4339243, trivial⟩ (by decide +kernel)
theorem p29766920704336938923 : Nat.Prime 29766920704336938923 := luc 29766920704336938923 2 [2, 373, 3079, 12959414900183] ⟨p2, p373, p3079, p12959414900183, trivial⟩ (by decide +kernel)
theorem p42146657505195862669 : Nat.Prime 42146657505195862669 := luc 42146657505195862669 2 [2, 2, 3, 7, 501745922680903127] ⟨p2, p2, p3, p7, p501745922680903127, trivial⟩ (by decide +kernel)
theorem p46312067398538825437 : Nat.Prime 46312067398538825437 := luc 46312067398538825437 5 [2, 2, 3, 7, 19, 73, 13809533, 28784549] ⟨p2, p2, p3, p7, p19, p73, p13809533, p28784549, trivial⟩ (by decide +kernel)
theorem p48870799327724218883 : Nat.Prime 48870799327724218883 := luc 48870799327724218883 2 [2, 41, 67, 3041, 2925124579283] ⟨p2, p41, p67, p3041, p2925124579283, trivial⟩ (by decide +kernel)
theorem p51227380781048161051 : Nat.Prime 51227380781048161051 := luc 51227380781048161051 10 [2, 3, 5, 5, 1301, 634597, 413652431] ⟨p2, p3, p5, p5, p1301, p634597, p413652431, trivial⟩ (by decide +kernel)
theorem p67153163674064390683 : Nat.Prime 67153163674064390683 := luc 67153163674064390683 3 [2, 3, 11192193945677398447] ⟨p2, p3, p11192193945677398447, trivial⟩ (by decide +kernel)
theorem p67585239299085716333 : Nat.Prime 67585239299085716333 := luc 67585239299085716333 2 [2, 2, 313, 6709, 8046179836999] ⟨p2, p2, p313, p6709, p8046179836999, trivial⟩ (by decide +kernel)
theorem p69129477526820486473 : Nat.Prime 69129477526820486473 := luc 69129477526820486473 5 [2, 2, 2, 3, 3, 288551, 709351, 4690801] ⟨p2, p2, p2, p3, p3, p288551, p709351, p4690801, trivial⟩ (by decide +kernel)
theorem p76410583305425796181 : Nat.Prime 76410583305425796181 := luc 76410583305425796181 2 [2, 2, 3, 5, 13, 17, 23, 29, 37, 58151, 4015367] ⟨p2, p2, p3, p5, p13, p17, p23, p29, p37, p58151, p4015367, trivial⟩ (by decide +kernel)
theorem p79941654289667176229 : Nat.Prime 79941654289667176229 := luc 79941654289667176229 2 [2, 2, 37, 643, 840040921878727] ⟨p2, p2, p37, p643, p840040921878727, trivial⟩ (by decide +kernel)
theorem p80398492399545315797 : Nat.Prime 80398492399545315797 := luc 80398492399545315797 2 [2, 2, 151, 19001, 43961, 159355459] ⟨p2, p2, p151, p19001, p43961, p159355459, trivial⟩ (by decide +kernel)
theorem p90446741333964659117 : Nat.Prime 90446741333964659117 := luc 90446741333964659117 2 [2, 2, 11, 19927, 103156910603207] ⟨p2, p2, p11, p19927, p103156910603207, trivial⟩ (by decide +kernel)
theorem p122663360253681420893 : Nat.Prime 122663360253681420893 := luc 122663360253681420893 2 [2, 2, 17, 31, 83, 127, 5669, 973769081] ⟨p2, p2, p17, p31, p83, p127, p5669, p973769081, trivial⟩ (by decide +kernel)
theorem p128149963500220663723 : Nat.Prime 128149963500220663723 := luc 128149963500220663723 2 [2, 3, 7, 3051189607148111041] ⟨p2, p3, p7, p3051189607148111041, trivial⟩ (by decide +kernel)
theorem p159375163505777531861 : Nat.Prime 159375163505777531861 := luc 159375163505777531861 2 [2, 2, 5, 53, 150353927835639181] ⟨p2, p2, p5, p53, p150353927835639181, trivial⟩ (by decide +kernel)
theorem p199998719643713137747 : Nat.Prime 199998719643713137747 := luc 199998719643713137747 3 [2, 3, 147571, 225878525866321] ⟨p2, p3, p147571, p225878525866321, trivial⟩ (by decide +kernel)
theorem p205009867812531795661 : Nat.Prime 205009867812531795661 := luc 205009867812531795661 2 [2, 2, 3, 3, 5, 43, 47, 61, 1450429, 6369563] ⟨p2, p2, p3, p3, p5, p43, p47, p61, p1450429, p6369563, trivial⟩ (by decide +kernel)
theorem p214985104896087020723 : Nat.Prime 214985104896087020723 := luc 214985104896087020723 2 [2, 73, 193, 22937, 33181, 10024717] ⟨p2, p73, p193, p22937, p33181, p10024717, trivial⟩ (by decide +kernel)
theorem p257253859962729509029 : Nat.Prime 257253859962729509029 := luc 257253859962729509029 2 [2, 2, 3, 72926257, 293965747667] ⟨p2, p2, p3, p72926257, p293965747667, trivial⟩ (by decide +kernel)
theorem p372106745984683330697 : Nat.Prime 372106745984683330697 := luc 372106745984683330697 3 [2, 2, 2, 83933, 554172295141189] ⟨p2, p2, p2, p83933, p554172295141189, trivial⟩ (by decide +kernel)
theorem p445224264387411711101 : Nat.Prime 445224264387411711101 := luc 445224264387411711101 2 [2, 2, 5, 5, 17, 261896626110242183] ⟨p2, p2, p5, p5, p17, p261896626110242183, trivial⟩ (by decide +kernel)
theorem p467322134510854882997 : Nat.Prime 467322134510854882997 := luc 467322134510854882997 2 [2, 2, 11, 1542639667, 6884924477] ⟨p2, p2, p11, p1542639667, p6884924477, trivial⟩ (by decide +kernel)
theorem p498895402998994768961 : Nat.Prime 498895402998994768961 := luc 498895402998994768961 3 [2, 2, 2, 2, 2, 2, 5, 127, 12275969561983139] ⟨p2, p2, p2, p2, p2, p2, p5, p127, p12275969561983139, trivial⟩ (by decide +kernel)
theorem p572188012923477680069 : Nat.Prime 572188012923477680069 := luc 572188012923477680069 2 [2, 2, 797, 3467, 51768621525583] ⟨p2, p2, p797, p3467, p51768621525583, trivial⟩ (by decide +kernel)
theorem p773978659861266500467 : Nat.Prime 773978659861266500467 := luc 773978659861266500467 2 [2, 3, 7, 7, 7013, 375385780082503] ⟨p2, p3, p7, p7, p7013, p375385780082503, trivial⟩ (by decide +kernel)
theorem p794882197353368648779 : Nat.Prime 794882197353368648779 := luc 794882197353368648779 2 [2, 3, 275201, 13400173, 35924531] ⟨p2, p3, p275201, p13400173, p35924531, trivial⟩ (by decide +kernel)
theorem p1024041745613758871071 : Nat.Prime 1024041745613758871071 := luc 1024041745613758871071 6 [2, 3, 3, 5, 19, 598854821996350217] ⟨p2, p3, p3, p5, p19, p598854821996350217, trivial⟩ (by decide +kernel)
theorem p1142673407488307207473 : Nat.Prime 1142673407488307207473 := luc 1142673407488307207473 5 [2, 2, 2, 2, 3, 3416449979, 6967962691] ⟨p2, p2, p2, p2, p3, p3416449979, p6967962691, trivial⟩ (by decide +kernel)
theorem p1183966231132009364341 : Nat.Prime 1183966231132009364341 := luc 1183966231132009364341 2 [2, 2, 3, 5, 7, 197402939, 14280269743] ⟨p2, p2, p3, p5, p7, p197402939, p14280269743, trivial⟩ (by decide +kernel)
theorem p1296054428613254024549 : Nat.Prime 1296054428613254024549 := luc 1296054428613254024549 2 [2, 2, 8317, 38957990519816461] ⟨p2, p2, p8317, p38957990519816461, trivial⟩ (by decide +kernel)
theorem p1656086177419392865033 : Nat.Prime 1656086177419392865033 := luc 1656086177419392865033 10 [2, 2, 2, 3, 3, 1171, 1951, 24841, 405291221] ⟨p2, p2, p2, p3, p3, p1171, p1951, p24841, p405291221, trivial⟩ (by decide +kernel)
theorem p1993482604664784670201 : Nat.Prime 1993482604664784670201 := luc 1993482604664784670201 11 [2, 2, 2, 3, 5, 5, 19, 677, 1039, 248601292781] ⟨p2, p2, p2, p3, p5, p5, p19, p677, p1039, p248601292781, trivial⟩ (by decide +kernel)
theorem p2528508666677045559713 : Nat.Prime 2528508666677045559713 := luc 2528508666677045559713 3 [2, 2, 2, 2, 2, 4423, 113111, 157940201197] ⟨p2, p2, p2, p2, p2, p4423, p113111, p157940201197, trivial⟩ (by decide +kernel)
theorem p2556186686705329322737 : Nat.Prime 2556186686705329322737 := luc 2556186686705329322737 5 [2, 2, 2, 2, 3, 7, 13, 52081, 11236488830767] ⟨p2, p2, p2, p2, p3, p7, p13, p52081, p11236488830767, trivial⟩ (by decide +kernel)
theorem p2994317722390718095061 : Nat.Prime 2994317722390718095061 := luc 2994317722390718095061 2 [2, 2, 5, 13, 11516606624579684981] ⟨p2, p2, p5, p13, p11516606624579684981, trivial⟩ (by decide +kernel)
theorem p3357808870863253377509 : Nat.Prime 3357808870863253377509 := luc 3357808870863253377509 2 [2, 2, 7, 7, 2861, 27527, 217532003659] ⟨p2, p2, p7, p7, p2861, p27527, p217532003659, trivial⟩ (by decide +kernel)
theorem p5062322908838575526857 : Nat.Prime 5062322908838575526857 := luc 5062322908838575526857 5 [2, 2, 2, 3, 7669, 27504253644752551] ⟨p2, p2, p2, p3, p7669, p27504253644752551, trivial⟩ (by decide +kernel)
theorem p5257992842565887651593 : Nat.Prime 5257992842565887651593 := luc 5257992842565887651593 5 [2, 2, 2, 3, 4591, 47720112199283813] ⟨p2, p2, p2, p3, p4591, p47720112199283813, trivial⟩ (by decide +kernel)
theorem p5988635444781436190123 : Nat.Prime 5988635444781436190123 := luc 5988635444781436190123 2 [2, 2994317722390718095061] ⟨p2, p2994317722390718095061, trivial⟩ (by decide +kernel)
theorem p6291013319216434812001 : Nat.Prime 6291013319216434812001 := luc 6291013319216434812001 21 [2, 2, 2, 2, 2, 3, 5, 5, 5, 524251109934702901] ⟨p2, p2, p2, p2, p2, p3, p5, p5, p5, p524251109934702901, trivial⟩ (by decide +kernel)
theorem p6781731466335933467579 : Nat.Prime 6781731466335933467579 := luc 6781731466335933467579 2 [2, 47, 733, 98425756383500239] ⟨p2, p47, p733, p98425756383500239, trivial⟩ (by decide +kernel)
theorem p7051763825605897420807 : Nat.Prime 7051763825605897420807 := luc 7051763825605897420807 3 [2, 3, 3, 3, 3, 7, 420103, 14802290435203] ⟨p2, p3, p3, p3, p3, p7, p420103, p14802290435203, trivial⟩ (by decide +kernel)
theorem p11630911130322155381711 : Nat.Prime 11630911130322155381711 := luc 11630911130322155381711 7 [2, 5, 7, 11, 13, 189505621, 6131370551] ⟨p2, p5, p7, p11, p13, p189505621, p6131370551, trivial⟩ (by decide +kernel)
theorem p14679800765228693168519 : Nat.Prime 14679800765228693168519 := luc 14679800765228693168519 7 [2, 15373, 30839, 948907, 16315771] ⟨p2, p15373, p30839, p948907, p16315771, trivial⟩ (by decide +kernel)
theorem p15267460307494538129197 : Nat.Prime 15267460307494538129197 := luc 15267460307494538129197 2 [2, 2, 3, 7, 41, 4433060484173791559] ⟨p2, p2, p3, p7, p41, p4433060484173791559, trivial⟩ (by decide +kernel)
theorem p16134011014411460557133 : Nat.Prime 16134011014411460557133 := luc 16134011014411460557133 2 [2, 2, 88937, 118757, 381892090687] ⟨p2, p2, p88937, p118757, p381892090687, trivial⟩ (by decide +kernel)
theorem p18108528223029948830957 : Nat.Prime 18108528223029948830957 := luc 18108528223029948830957 2 [2, 2, 31, 229, 637714052085855361] ⟨p2, p2, p31, p229, p637714052085855361, trivial⟩ (by decide +kernel)
theorem p20886969437326138086443 : Nat.Prime 20886969437326138086443 := luc 20886969437326138086443 2 [2, 149, 821, 7474553, 11421700933] ⟨p2, p149, p821, p7474553, p11421700933, trivial⟩ (by decide +kernel)
theorem p26573727512922113491909 : Nat.Prime 26573727512922113491909 := luc 26573727512922113491909 6 [2, 2, 3, 2081, 6287, 10267, 13757, 1198363] ⟨p2, p2, p3, p2081, p6287, p10267, p13757, p1198363, trivial⟩ (by decide +kernel)
theorem p30641371125984474858329 : Nat.Prime 30641371125984474858329 := luc 30641371125984474858329 3 [2, 2, 2, 37, 50461, 336527, 6095940469] ⟨p2, p2, p2, p37, p50461, p336527, p6095940469, trivial⟩ (by decide +kernel)
theorem p48638658104715896483561 : Nat.Prime 48638658104715896483561 := luc 48638658104715896483561 3 [2, 2, 2, 5, 7, 271, 35449, 257921, 70107353] ⟨p2, p2, p2, p5, p7, p271, p35449, p257921, p70107353, trivial⟩ (by decide +kernel)
theorem p49848062072883946926209 : Nat.Prime 49848062072883946926209 := luc 49848062072883946926209 12 [2, 2, 2, 2, 2, 2, 2, 7, 11, 9688139, 522044137487] ⟨p2, p2, p2, p2, p2, p2, p2, p7, p11, p9688139, p522044137487, trivial⟩ (by decide +kernel)
theorem p132944401900004247694469 : Nat.Prime 132944401900004247694469 := luc 132944401900004247694469 2 [2, 2, 193, 541, 318313816047820309] ⟨p2, p2, p193, p541, p318313816047820309, trivial⟩ (by decide +kernel)
theorem p462839238597037367279267 : Nat.Prime 462839238597037367279267 := luc 462839238597037367279267 2 [2, 13, 23, 773978659861266500467] ⟨p2, p13, p23, p773978659861266500467, trivial⟩ (by decide +kernel)
theorem p514757330598363268726481 : Nat.Prime 514757330598363268726481 := luc 514757330598363268726481 6 [2, 2, 2, 2, 5, 18287, 52453, 6708103517371] ⟨p2, p2, p2, p2, p5, p18287, p52453, p6708103517371, trivial⟩ (by decide +kernel)
theorem p554711295446472722506973 : Nat.Prime 554711295446472722506973 := luc 554711295446472722506973 2 [2, 2, 107, 1296054428613254024549] ⟨p2, p2, p107, p1296054428613254024549, trivial⟩ (by decide +kernel)
theorem p723747410664684828382111 : Nat.Prime 723747410664684828382111 := luc 723747410664684828382111 6 [2, 3, 5, 61, 29167, 296477, 45735471863] ⟨p2, p3, p5, p61, p29167, p296477, p45735471863, trivial⟩ (by decide +kernel)
theorem p730823041140096258680461 : Nat.Prime 730823041140096258680461 := luc 730823041140096258680461 6 [2, 2, 3, 5, 17, 17, 42146657505195862669] ⟨p2, p2, p3, p5, p17, p17, p42146657505195862669, trivial⟩ (by decide +kernel)
theorem p789684596501019888871957 : Nat.Prime 789684596501019888871957 := luc 789684596501019888871957 2 [2, 2, 3, 13, 31, 70304669, 2322646982609] ⟨p2, p2, p3, p13, p31, p70304669, p2322646982609, trivial⟩ (by decide +kernel)
theorem p793560745938169242609283 : Nat.Prime 793560745938169242609283 := luc 793560745938169242609283 3 [2, 3, 3, 7, 17, 41, 349829, 1005679, 25683941] ⟨p2, p3, p3, p7, p17, p41, p349829, p1005679, p25683941, trivial⟩ (by decide +kernel)
theorem p972848417818947399141647 : Nat.Prime 972848417818947399141647 := luc 972848417818947399141647 5 [2, 13, 41, 421, 719, 2393, 5521, 228200473] ⟨p2, p13, p41, p421, p719, p2393, p5521, p228200473, trivial⟩ (by decide +kernel)
theorem p1545094707143238348747283 : Nat.Prime 1545094707143238348747283 := luc 1545094707143238348747283 7 [2, 3, 3, 3, 443, 110702723, 583444184347] ⟨p2, p3, p3, p3, p443, p110702723, p583444184347, trivial⟩ (by decide +kernel)
theorem p2093618607061125770900779 : Nat.Prime 2093618607061125770900779 := luc 2093618607061125770900779 2 [2, 3, 7, 49848062072883946926209] ⟨p2, p3, p7, p49848062072883946926209, trivial⟩ (by decide +kernel)
theorem p4826137990472902993472507 : Nat.Prime 4826137990472902993472507 := luc 4826137990472902993472507 2 [2, 7, 11, 27527, 1138466174290484807] ⟨p2, p7, p11, p27527, p1138466174290484807, trivial⟩ (by decide +kernel)
theorem p4831498229158221935616769 : Nat.Prime 4831498229158221935616769 := luc 4831498229158221935616769 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 6291013319216434812001] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p3, p6291013319216434812001, trivial⟩ (by decide +kernel)
theorem p5868862735885807466320541 : Nat.Prime 5868862735885807466320541 := luc 5868862735885807466320541 3 [2, 2, 5, 7, 7, 5988635444781436190123] ⟨p2, p2, p5, p7, p7, p5988635444781436190123, trivial⟩ (by decide +kernel)
theorem p7194267345213826101214247 : Nat.Prime 7194267345213826101214247 := luc 7194267345213826101214247 5 [2, 23, 73, 433, 4947866626603200589] ⟨p2, p23, p73, p433, p4947866626603200589, trivial⟩ (by decide +kernel)
theorem p10034823009687806334014629 : Nat.Prime 10034823009687806334014629 := luc 10034823009687806334014629 10 [2, 2, 3, 4079, 205009867812531795661] ⟨p2, p2, p3, p4079, p205009867812531795661, trivial⟩ (by decide +kernel)
theorem p10351989295989457413744677 : Nat.Prime 10351989295989457413744677 := luc 10351989295989457413744677 2 [2, 2, 367, 7051763825605897420807] ⟨p2, p2, p367, p7051763825605897420807, trivial⟩ (by decide +kernel)
theorem p10945182349803224942350469 : Nat.Prime 10945182349803224942350469 := luc 10945182349803224942350469 2 [2, 2, 929, 14051, 28687, 7307266202629] ⟨p2, p2, p929, p14051, p28687, p7307266202629, trivial⟩ (by decide +kernel)
theorem p12030194730284370788790661 : Nat.Prime 12030194730284370788790661 := luc 12030194730284370788790661 2 [2, 2, 3, 5, 283, 2663, 12491399, 21298681741] ⟨p2, p2, p3, p5, p283, p2663, p12491399, p21298681741, trivial⟩ (by decide +kernel)
theorem p14812356831261671991583583 : Nat.Prime 14812356831261671991583583 := luc 14812356831261671991583583 5 [2, 7, 11, 19, 5062322908838575526857] ⟨p2, p7, p11, p19, p5062322908838575526857, trivial⟩ (by decide +kernel)
theorem p15380615976086037176917531 : Nat.Prime 15380615976086037176917531 := luc 15380615976086037176917531 2 [2, 3, 5, 23, 133733711, 166680096026267] ⟨p2, p3, p5, p23, p133733711, p166680096026267, trivial⟩ (by decide +kernel)
theorem p22989600115908391114411237 : Nat.Prime 22989600115908391114411237 := luc 22989600115908391114411237 5 [2, 2, 3, 13, 331, 445224264387411711101] ⟨p2, p2, p3, p13, p331, p445224264387411711101, trivial⟩ (by decide +kernel)
theorem p24993547557200798566560173 : Nat.Prime 24993547557200798566560173 := luc 24993547557200798566560173 2 [2, 2, 47, 132944401900004247694469] ⟨p2, p2, p47, p132944401900004247694469, trivial⟩ (by decide +kernel)
theorem p28266787297248878896097017 : Nat.Prime 28266787297248878896097017 := luc 28266787297248878896097017 5 [2, 2, 2, 3, 73, 16134011014411460557133] ⟨p2, p2, p2, p3, p73, p16134011014411460557133, trivial⟩ (by decide +kernel)
theorem p36375682296081042474124109 : Nat.Prime 36375682296081042474124109 := luc 36375682296081042474124109 2 [2, 2, 211, 1931, 661682191, 33731603117] ⟨p2, p2, p211, p1931, p661682191, p33731603117, trivial⟩ (by decide +kernel)
theorem p55004244935941137404915129 : Nat.Prime 55004244935941137404915129 := luc 55004244935941137404915129 3 [2, 2, 2, 44497, 105613, 301681, 4849647251] ⟨p2, p2, p2, p44497, p105613, p301681, p4849647251, trivial⟩ (by decide +kernel)
theorem p62983960923666870303598241 : Nat.Prime 62983960923666870303598241 := luc 62983960923666870303598241 3 [2, 2, 2, 2, 2, 5, 99276789457, 3965174114977] ⟨p2, p2, p2, p2, p2, p5, p99276789457, p3965174114977, trivial⟩ (by decide +kernel)
theorem p86556245882284746606697649 : Nat.Prime 86556245882284746606697649 := luc 86556245882284746606697649 3 [2, 2, 2, 2, 11, 2459, 199998719643713137747] ⟨p2, p2, p2, p2, p11, p2459, p199998719643713137747, trivial⟩ (by decide +kernel)
theorem p91955822746511696417792741 : Nat.Prime 91955822746511696417792741 := luc 91955822746511696417792741 2 [2, 2, 5, 6719, 7243, 143807, 656970828623] ⟨p2, p2, p5, p6719, p7243, p143807, p656970828623, trivial⟩ (by decide +kernel)
theorem p117118414467099463415133761 : Nat.Prime 117118414467099463415133761 := luc 117118414467099463415133761 6 [2, 2, 2, 2, 2, 2, 5, 13, 17, 1656086177419392865033] ⟨p2, p2, p2, p2, p2, p2, p5, p13, p17, p1656086177419392865033, trivial⟩ (by decide +kernel)
theorem p130882775506894521311584511 : Nat.Prime 130882775506894521311584511 := luc 130882775506894521311584511 7 [2, 5, 12781, 1024041745613758871071] ⟨p2, p5, p12781, p1024041745613758871071, trivial⟩ (by decide +kernel)
theorem p275336238673713127874084353 : Nat.Prime 275336238673713127874084353 := luc 275336238673713127874084353 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 7, 11, 79, 3274249981183723631] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p3, p3, p7, p11, p79, p3274249981183723631, trivial⟩ (by decide +kernel)
theorem p459376407706495183366505473 : Nat.Prime 459376407706495183366505473 := luc 459376407706495183366505473 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 11, 13, 2914883, 39860964380431] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p3, p3, p11, p13, p2914883, p39860964380431, trivial⟩ (by decide +kernel)
theorem p511496030935942821829564529 : Nat.Prime 511496030935942821829564529 := luc 511496030935942821829564529 3 [2, 2, 2, 2, 23, 31, 379087, 8209709, 14406752677] ⟨p2, p2, p2, p2, p23, p31, p379087, p8209709, p14406752677, trivial⟩ (by decide +kernel)
theorem p609239889943635956487878797 : Nat.Prime 609239889943635956487878797 := luc 609239889943635956487878797 6 [2, 2, 3, 26417, 110261, 4854581, 3590458489] ⟨p2, p2, p3, p26417, p110261, p4854581, p3590458489, trivial⟩ (by decide +kernel)
theorem p818641221687857134487543141 : Nat.Prime 818641221687857134487543141 := luc 818641221687857134487543141 10 [2, 2, 5, 7, 383, 15267460307494538129197] ⟨p2, p2, p5, p7, p383, p15267460307494538129197, trivial⟩ (by decide +kernel)
theorem p1032390385909176477060380273 : Nat.Prime 1032390385909176477060380273 := luc 1032390385909176477060380273 3 [2, 2, 2, 2, 7, 11, 17, 73, 87509, 7716293551828559] ⟨p2, p2, p2, p2, p7, p11, p17, p73, p87509, p7716293551828559, trivial⟩ (by decide +kernel)
theorem p1078038567214027107173726123 : Nat.Prime 1078038567214027107173726123 := luc 1078038567214027107173726123 2 [2, 7, 1502161, 4459711, 11494314181613] ⟨p2, p7, p1502161, p4459711, p11494314181613, trivial⟩ (by decide +kernel)
theorem p1615119945049437371042959007 : Nat.Prime 1615119945049437371042959007 := luc 1615119945049437371042959007 5 [2, 7, 13, 2490344133803, 3563477549911] ⟨p2, p7, p13, p2490344133803, p3563477549911, trivial⟩ (by decide +kernel)
theorem p1809733562998215665017098163 : Nat.Prime 1809733562998215665017098163 := luc 1809733562998215665017098163 2 [2, 3, 3751591, 80398492399545315797] ⟨p2, p3, p3751591, p80398492399545315797, trivial⟩ (by decide +kernel)
theorem p2379759559177378850301142589 : Nat.Prime 2379759559177378850301142589 := luc 2379759559177378850301142589 2 [2, 2, 11, 59, 61, 11494933069, 1307350718767] ⟨p2, p2, p11, p59, p61, p11494933069, p1307350718767, trivial⟩ (by decide +kernel)
theorem p2787727900901037812967825503 : Nat.Prime 2787727900901037812967825503 := luc 2787727900901037812967825503 5 [2, 338461, 4483620839, 918507853069] ⟨p2, p338461, p4483620839, p918507853069, trivial⟩ (by decide +kernel)
theorem p2859448980054130919375071363 : Nat.Prime 2859448980054130919375071363 := luc 2859448980054130919375071363 5 [2, 3, 19, 523, 21581303479, 2222276736349] ⟨p2, p3, p19, p523, p21581303479, p2222276736349, trivial⟩ (by decide +kernel)
theorem p3248948825848585776448368923 : Nat.Prime 3248948825848585776448368923 := luc 3248948825848585776448368923 2 [2, 3469, 23087, 13190677, 1537708398931] ⟨p2, p3469, p23087, p13190677, p1537708398931, trivial⟩ (by decide +kernel)
theorem p3937118629337855661490910467 : Nat.Prime 3937118629337855661490910467 := luc 3937118629337855661490910467 2 [2, 3, 19, 613903, 117353573, 479377423451] ⟨p2, p3, p19, p613903, p117353573, p479377423451, trivial⟩ (by decide +kernel)
theorem p4111430325270956290601484061 : Nat.Prime 4111430325270956290601484061 := luc 4111430325270956290601484061 10 [2, 2, 3, 5, 4990091, 154330339, 88977850249] ⟨p2, p2, p3, p5, p4990091, p154330339, p88977850249, trivial⟩ (by decide +kernel)
theorem p5706796823372582476230070921 : Nat.Prime 5706796823372582476230070921 := luc 5706796823372582476230070921 14 [2, 2, 2, 3, 5, 21677409239, 2193834127982969] ⟨p2, p2, p2, p3, p5, p21677409239, p2193834127982969, trivial⟩ (by decide +kernel)
theorem p5824367551179104035758670877 : Nat.Prime 5824367551179104035758670877 := luc 5824367551179104035758670877 2 [2, 2, 17, 641, 4007, 56629, 588875649731309] ⟨p2, p2, p17, p641, p4007, p56629, p588875649731309, trivial⟩ (by decide +kernel)
theorem p8000066281315453020378109733 : Nat.Prime 8000066281315453020378109733 := luc 8000066281315453020378109733 2 [2, 2, 13, 49657125389, 3098194413825569] ⟨p2, p2, p13, p49657125389, p3098194413825569, trivial⟩ (by decide +kernel)
theorem p10580752591002609487449742631 : Nat.Prime 10580752591002609487449742631 := luc 10580752591002609487449742631 11 [2, 5, 17, 6317, 685393, 14375305949332819] ⟨p2, p5, p17, p6317, p685393, p14375305949332819, trivial⟩ (by decide +kernel)
theorem p11032643754396479309560644089 : Nat.Prime 11032643754396479309560644089 := luc 11032643754396479309560644089 3 [2, 2, 2, 61, 61, 587, 4789, 131839940900151937] ⟨p2, p2, p2, p61, p61, p587, p4789, p131839940900151937, trivial⟩ (by decide +kernel)
theorem p19833589200024412209288386459 : Nat.Prime 19833589200024412209288386459 := luc 19833589200024412209288386459 2 [2, 2275667, 70640569, 61689097630423] ⟨p2, p2275667, p70640569, p61689097630423, trivial⟩ (by decide +kernel)
theorem p23622711776027133968945462803 : Nat.Prime 23622711776027133968945462803 := luc 23622711776027133968945462803 2 [2, 3, 3937118629337855661490910467] ⟨p2, p3, p3937118629337855661490910467, trivial⟩ (by decide +kernel)
theorem p30148023684840934037389416851 : Nat.Prime 30148023684840934037389416851 := luc 30148023684840934037389416851 18 [2, 5, 5, 7, 23, 79, 2917, 3299, 2154727, 2286256103] ⟨p2, p5, p5, p7, p23, p79, p2917, p3299, p2154727, p2286256103, trivial⟩ (by decide +kernel)
theorem p54998668539429202513612689773 : Nat.Prime 54998668539429202513612689773 := luc 54998668539429202513612689773 5 [2, 2, 7, 11, 37, 4826137990472902993472507] ⟨p2, p2, p7, p11, p37, p4826137990472902993472507, trivial⟩ (by decide +kernel)
theorem p66831921244520790184537429141 : Nat.Prime 66831921244520790184537429141 := luc 66831921244520790184537429141 7 [2, 2, 3, 3, 5, 37, 10034823009687806334014629] ⟨p2, p2, p3, p3, p5, p37, p10034823009687806334014629, trivial⟩ (by decide +kernel)
theorem p70564804926922417105012744633 : Nat.Prime 70564804926922417105012744633 := luc 70564804926922417105012744633 5 [2, 2, 2, 3, 32059, 65957627, 1390470917280901] ⟨p2, p2, p2, p3, p32059, p65957627, p1390470917280901, trivial⟩ (by decide +kernel)
theorem p104656574043926394519263288497 : Nat.Prime 104656574043926394519263288497 := luc 104656574043926394519263288497 5 [2, 2, 2, 2, 3, 13, 31, 41, 53, 101, 209063, 117913071441941] ⟨p2, p2, p2, p2, p3, p13, p31, p41, p53, p101, p209063, p117913071441941, trivial⟩ (by decide +kernel)
theorem p112300256571223066777000465619 : Nat.Prime 112300256571223066777000465619 := luc 112300256571223066777000465619 2 [2, 4627215419, 12134755614586512811] ⟨p2, p4627215419, p12134755614586512811, trivial⟩ (by decide +kernel)
theorem p210336232635038909436395453297 : Nat.Prime 210336232635038909436395453297 := luc 210336232635038909436395453297 3 [2, 2, 2, 2, 239, 55004244935941137404915129] ⟨p2, p2, p2, p2, p239, p55004244935941137404915129, trivial⟩ (by decide +kernel)
theorem p211974858762554301166042134511 : Nat.Prime 211974858762554301166042134511 := luc 211974858762554301166042134511 3 [2, 3, 5, 19, 1403311203487, 265005877672189] ⟨p2, p3, p5, p19, p1403311203487, p265005877672189, trivial⟩ (by decide +kernel)
theorem p247446041473407992103173288909 : Nat.Prime 247446041473407992103173288909 := luc 247446041473407992103173288909 2 [2, 2, 1907, 2287, 2336234423, 6071377584361] ⟨p2, p2, p1907, p2287, p2336234423, p6071377584361, trivial⟩ (by decide +kernel)
theorem p266130918394561694009970702677 : Nat.Prime 266130918394561694009970702677 := luc 266130918394561694009970702677 2 [2, 2, 709062517, 6130629943, 15305436199] ⟨p2, p2, p709062517, p6130629943, p15305436199, trivial⟩ (by decide +kernel)
theorem p307142814498017973174100190809 : Nat.Prime 307142814498017973174100190809 := luc 307142814498017973174100190809 7 [2, 2, 2, 3, 3, 3, 71, 281, 1031, 69129477526820486473] ⟨p2, p2, p2, p3, p3, p3, p71, p281, p1031, p69129477526820486473, trivial⟩ (by decide +kernel)
theorem p469499091457136457658150037173 : Nat.Prime 469499091457136457658150037173 := luc 469499091457136457658150037173 2 [2, 2, 3, 19, 29, 953, 217367197, 342779629923541] ⟨p2, p2, p3, p19, p29, p953, p217367197, p342779629923541, trivial⟩ (by decide +kernel)
theorem p552868457567634871813939657097 : Nat.Prime 552868457567634871813939657097 := luc 552868457567634871813939657097 3 [2, 2, 2, 570491, 53801381, 2251591524571847] ⟨p2, p2, p2, p570491, p53801381, p2251591524571847, trivial⟩ (by decide +kernel)
theorem p666976090327839123832733017993 : Nat.Prime 666976090327839123832733017993 := luc 666976090327839123832733017993 10 [2, 2, 2, 3, 7, 29, 571, 31880099, 57202799, 131470991] ⟨p2, p2, p2, p3, p7, p29, p571, p31880099, p57202799, p131470991, trivial⟩ (by decide +kernel)
theorem p1255444003137546104650681153921 : Nat.Prime 1255444003137546104650681153921 := luc 1255444003137546104650681153921 13 [2, 2, 2, 2, 2, 2, 2, 3, 5, 1061, 26317, 2457347293, 9529668961] ⟨p2, p2, p2, p2, p2, p2, p2, p3, p5, p1061, p26317, p2457347293, p9529668961, trivial⟩ (by decide +kernel)
theorem p1331539604023297105638690332749 : Nat.Prime 1331539604023297105638690332749 := luc 1331539604023297105638690332749 6 [2, 2, 3, 17, 5512957, 1183966231132009364341] ⟨p2, p2, p3, p17, p5512957, p1183966231132009364341, trivial⟩ (by decide +kernel)
theorem p1441699052064766860658538055113 : Nat.Prime 1441699052064766860658538055113 := luc 1441699052064766860658538055113 3 [2, 2, 2, 17, 97, 151, 723747410664684828382111] ⟨p2, p2, p2, p17, p97, p151, p723747410664684828382111, trivial⟩ (by decide +kernel)
theorem p2614253891645144988929940417511 : Nat.Prime 2614253891645144988929940417511 := luc 2614253891645144988929940417511 3 [2, 3, 5, 7, 7, 1151, 1545094707143238348747283] ⟨p2, p3, p5, p7, p7, p1151, p1545094707143238348747283, trivial⟩ (by decide +kernel)
theorem p5212529370051733457280077226407 : Nat.Prime 5212529370051733457280077226407 := luc 5212529370051733457280077226407 5 [2, 1030751731, 2528508666677045559713] ⟨p2, p1030751731, p2528508666677045559713, trivial⟩ (by decide +kernel)
theorem p8493945492334730384433307986361 : Nat.Prime 8493945492334730384433307986361 := luc 8493945492334730384433307986361 7 [2, 2, 2, 3, 3, 5, 31, 457027243, 1665341046007872647] ⟨p2, p2, p2, p3, p3, p5, p31, p457027243, p1665341046007872647, trivial⟩ (by decide +kernel)
theorem p8720811083007050916195170658889 : Nat.Prime 8720811083007050916195170658889 := luc 8720811083007050916195170658889 7 [2, 2, 2, 3, 761, 88007, 2115523, 2564637639348847] ⟨p2, p2, p2, p3, p761, p88007, p2115523, p2564637639348847, trivial⟩ (by decide +kernel)
theorem p10341075912361011322846644957113 : Nat.Prime 10341075912361011322846644957113 := luc 10341075912361011322846644957113 3 [2, 2, 2, 1579, 818641221687857134487543141] ⟨p2, p2, p2, p1579, p818641221687857134487543141, trivial⟩ (by decide +kernel)
theorem p15962969109542639560377101263883 : Nat.Prime 15962969109542639560377101263883 := luc 15962969109542639560377101263883 2 [2, 17, 469499091457136457658150037173] ⟨p2, p17, p469499091457136457658150037173, trivial⟩ (by decide +kernel)
theorem p17300388624777202327902456661357 : Nat.Prime 17300388624777202327902456661357 := luc 17300388624777202327902456661357 11 [2, 2, 3, 1441699052064766860658538055113] ⟨p2, p2, p3, p1441699052064766860658538055113, trivial⟩ (by decide +kernel)
theorem p29138068550726509008347630561573 : Nat.Prime 29138068550726509008347630561573 := luc 29138068550726509008347630561573 2 [2, 2, 626306663, 11630911130322155381711] ⟨p2, p2, p626306663, p11630911130322155381711, trivial⟩ (by decide +kernel)
theorem p50168553758853686915505884492539 : Nat.Prime 50168553758853686915505884492539 := luc 50168553758853686915505884492539 2 [2, 3, 283, 487, 271657, 5317217, 42001001824627] ⟨p2, p3, p283, p487, p271657, p5317217, p42001001824627, trivial⟩ (by decide +kernel)
theorem p62302355219043400626267251247953 : Nat.Prime 62302355219043400626267251247953 := luc 62302355219043400626267251247953 3 [2, 2, 2, 2, 7, 2617, 2977728268061, 71383470008183] ⟨p2, p2, p2, p2, p7, p2617, p2977728268061, p71383470008183, trivial⟩ (by decide +kernel)
theorem p69242845793192783376268498570817 : Nat.Prime 69242845793192783376268498570817 := luc 69242845793192783376268498570817 3 [2, 2, 2, 2, 2, 2, 7, 7, 19323097, 1142673407488307207473] ⟨p2, p2, p2, p2, p2, p2, p7, p7, p19323097, p1142673407488307207473, trivial⟩ (by decide +kernel)
theorem p158287107424639659414347012104451 : Nat.Prime 158287107424639659414347012104451 := luc 158287107424639659414347012104451 2 [2, 5, 5, 7951, 688147, 1589676757, 363968450441] ⟨p2, p5, p5, p7951, p688147, p1589676757, p363968450441, trivial⟩ (by decide +kernel)
theorem p246377773719586444029006635992127 : Nat.Prime 246377773719586444029006635992127 := luc 246377773719586444029006635992127 5 [2, 11, 13, 677, 180799049, 7038023020455030517] ⟨p2, p11, p13, p677, p180799049, p7038023020455030517, trivial⟩ (by decide +kernel)
theorem p532859711619231987411234143371687 : Nat.Prime 532859711619231987411234143371687 := luc 532859711619231987411234143371687 3 [2, 3, 413098163147, 214985104896087020723] ⟨p2, p3, p413098163147, p214985104896087020723, trivial⟩ (by decide +kernel)
theorem p646909397533168660586484124315417 : Nat.Prime 646909397533168660586484124315417 := luc 646909397533168660586484124315417 5 [2, 2, 2, 3, 3, 3, 105953, 28266787297248878896097017] ⟨p2, p2, p2, p3, p3, p3, p105953, p28266787297248878896097017, trivial⟩ (by decide +kernel)
theorem p2272859570821309566387419699207033 : Nat.Prime 2272859570821309566387419699207033 := luc 2272859570821309566387419699207033 3 [2, 2, 2, 11, 37, 47, 262723, 1206323, 46862844553776319] ⟨p2, p2, p2, p11, p37, p47, p262723, p1206323, p46862844553776319, trivial⟩ (by decide +kernel)
theorem p2451255168336219735196912916272973 : Nat.Prime 2451255168336219735196912916272973 := luc 2451255168336219735196912916272973 2 [2, 2, 149, 181, 191, 26987, 1662593, 2651488597361887] ⟨p2, p2, p149, p181, p191, p26987, p1662593, p2651488597361887, trivial⟩ (by decide +kernel)
theorem p3779744795210047162813499935862887 : Nat.Prime 3779744795210047162813499935862887 := luc 3779744795210047162813499935862887 5 [2, 3, 17, 9013, 4111430325270956290601484061] ⟨p2, p3, p17, p9013, p4111430325270956290601484061, trivial⟩ (by decide +kernel)
theorem p6666850051082521122396564301128641 : Nat.Prime 6666850051082521122396564301128641 := luc 6666850051082521122396564301128641 3 [2, 2, 2, 2, 2, 2, 5, 31, 64921, 10351989295989457413744677] ⟨p2, p2, p2, p2, p2, p2, p5, p31, p64921, p10351989295989457413744677, trivial⟩ (by decide +kernel)
theorem p6989927483221095937205801286640849 : Nat.Prime 6989927483221095937205801286640849 := luc 6989927483221095937205801286640849 11 [2, 2, 2, 2, 3, 37, 47, 46141, 119489, 658319261, 23071740581] ⟨p2, p2, p2, p2, p3, p37, p47, p46141, p119489, p658319261, p23071740581, trivial⟩ (by decide +kernel)
theorem p9200869859662557360290373210539599 : Nat.Prime 9200869859662557360290373210539599 := luc 9200869859662557360290373210539599 3 [2, 3, 3, 7, 8893, 90785633, 90446741333964659117] ⟨p2, p3, p3, p7, p8893, p90785633, p90446741333964659117, trivial⟩ (by decide +kernel)
theorem p9941825951190880369237618587064163 : Nat.Prime 9941825951190880369237618587064163 := luc 9941825951190880369237618587064163 2 [2, 11, 2357094458512121, 191719588482186251] ⟨p2, p11, p2357094458512121, p191719588482186251, trivial⟩ (by decide +kernel)
theorem p13001478996617188473260223766271789 : Nat.Prime 13001478996617188473260223766271789 := luc 13001478996617188473260223766271789 2 [2, 2, 7, 11, 29833, 3027811, 467322134510854882997] ⟨p2, p2, p7, p11, p29833, p3027811, p467322134510854882997, trivial⟩ (by decide +kernel)
theorem p16673755116897571388662118318622119 : Nat.Prime 16673755116897571388662118318622119 := luc 16673755116897571388662118318622119 11 [2, 13, 23, 37, 689241917909, 1093349041457734577] ⟨p2, p13, p23, p37, p689241917909, p1093349041457734577, trivial⟩ (by decide +kernel)
theorem p19580782066088214053609607737377057 : Nat.Prime 19580782066088214053609607737377057 := luc 19580782066088214053609607737377057 5 [2, 2, 2, 2, 2, 3, 7, 29138068550726509008347630561573] ⟨p2, p2, p2, p2, p2, p3, p7, p29138068550726509008347630561573, trivial⟩ (by decide +kernel)
theorem p26137296338199748763607548553453887 : Nat.Prime 26137296338199748763607548553453887 := luc 26137296338199748763607548553453887 5 [2, 29, 163, 3733, 26418247, 3011351093, 9309399863] ⟨p2, p29, p163, p3733, p26418247, p3011351093, p9309399863, trivial⟩ (by decide +kernel)
theorem p37184749082101827059482636588560409 : Nat.Prime 37184749082101827059482636588560409 := luc 37184749082101827059482636588560409 14 [2, 2, 2, 3, 11, 13, 5779, 230891597, 8120013550938719113] ⟨p2, p2, p2, p3, p11, p13, p5779, p230891597, p8120013550938719113, trivial⟩ (by decide +kernel)
theorem p40960143747577428725173853032696333 : Nat.Prime 40960143747577428725173853032696333 := luc 40960143747577428725173853032696333 5 [2, 2, 3, 3, 43, 1150957, 22989600115908391114411237] ⟨p2, p2, p3, p3, p43, p1150957, p22989600115908391114411237, trivial⟩ (by decide +kernel)
theorem p44385503388128431316320047179991701 : Nat.Prime 44385503388128431316320047179991701 := luc 44385503388128431316320047179991701 2 [2, 2, 5, 5, 11, 29, 17405132567, 79941654289667176229] ⟨p2, p2, p5, p5, p11, p29, p17405132567, p79941654289667176229, trivial⟩ (by decide +kernel)
theorem p58775612937267612221160212655195941 : Nat.Prime 58775612937267612221160212655195941 := luc 58775612937267612221160212655195941 2 [2, 2, 5, 107, 379, 863, 18713, 2653160803, 1691322388057] ⟨p2, p2, p5, p107, p379, p863, p18713, p2653160803, p1691322388057, trivial⟩ (by decide +kernel)
theorem p102076824296203375562312237987379829 : Nat.Prime 102076824296203375562312237987379829 := luc 102076824296203375562312237987379829 11 [2, 2, 3, 7, 67, 19759009, 42269023, 21716293007619293] ⟨p2, p2, p3, p7, p67, p19759009, p42269023, p21716293007619293, trivial⟩ (by decide +kernel)
theorem p477300509872475008941358136833476931 : Nat.Prime 477300509872475008941358136833476931 := luc 477300509872475008941358136833476931 7 [2, 3, 5, 7, 2272859570821309566387419699207033] ⟨p2, p3, p5, p7, p2272859570821309566387419699207033, trivial⟩ (by decide +kernel)
theorem p636453819810980168630946820891941763 : Nat.Prime 636453819810980168630946820891941763 := luc 636453819810980168630946820891941763 3 [2, 3, 3, 3, 3, 401827, 4904563, 1993482604664784670201] ⟨p2, p3, p3, p3, p3, p401827, p4904563, p1993482604664784670201, trivial⟩ (by decide +kernel)
theorem p861105606144703947518748491442172931 : Nat.Prime 861105606144703947518748491442172931 := luc 861105606144703947518748491442172931 2 [2, 5, 7, 593, 3945333251, 5257992842565887651593] ⟨p2, p5, p7, p593, p3945333251, p5257992842565887651593, trivial⟩ (by decide +kernel)
theorem p891161517792682524428273609065553231 : Nat.Prime 891161517792682524428273609065553231 := luc 891161517792682524428273609065553231 7 [2, 5, 10499, 17013708457, 498895402998994768961] ⟨p2, p5, p10499, p17013708457, p498895402998994768961, trivial⟩ (by decide +kernel)
theorem p1306681877611547275291432504236244667 : Nat.Prime 1306681877611547275291432504236244667 := luc 1306681877611547275291432504236244667 2 [2, 7, 73, 5167, 247446041473407992103173288909] ⟨p2, p7, p73, p5167, p247446041473407992103173288909, trivial⟩ (by decide +kernel)
theorem p1787003157212776600982642676327797299 : Nat.Prime 1787003157212776600982642676327797299 := luc 1787003157212776600982642676327797299 2 [2, 3, 41, 7036331, 1032390385909176477060380273] ⟨p2, p3, p41, p7036331, p1032390385909176477060380273, trivial⟩ (by decide +kernel)
theorem p4623665675390417417846149913640595003 : Nat.Prime 4623665675390417417846149913640595003 := luc 4623665675390417417846149913640595003 2 [2, 3, 3, 157, 572179, 2859448980054130919375071363] ⟨p2, p3, p3, p157, p572179, p2859448980054130919375071363, trivial⟩ (by decide +kernel)
theorem p4907649216432541526803996038635818231 : Nat.Prime 4907649216432541526803996038635818231 := luc 4907649216432541526803996038635818231 3 [2, 3, 3, 5, 43, 25948550667463, 48870799327724218883] ⟨p2, p3, p3, p5, p43, p25948550667463, p48870799327724218883, trivial⟩ (by decide +kernel)
theorem p5681172936932555171738429434279453139 : Nat.Prime 5681172936932555171738429434279453139 := luc 5681172936932555171738429434279453139 2 [2, 227, 163767847804087, 76410583305425796181] ⟨p2, p227, p163767847804087, p76410583305425796181, trivial⟩ (by decide +kernel)
theorem p7352335455455191802637268068399294269 : Nat.Prime 7352335455455191802637268068399294269 := luc 7352335455455191802637268068399294269 2 [2, 2, 23, 23, 233, 2198938789, 6781731466335933467579] ⟨p2, p2, p23, p23, p233, p2198938789, p6781731466335933467579, trivial⟩ (by decide +kernel)
theorem p7650907546071475543277398317482449379 : Nat.Prime 7650907546071475543277398317482449379 := luc 7650907546071475543277398317482449379 2 [2, 7478951041, 511496030935942821829564529] ⟨p2, p7478951041, p511496030935942821829564529, trivial⟩ (by decide +kernel)
theorem p7982224249997829456386562881883365861 : Nat.Prime 7982224249997829456386562881883365861 := luc 7982224249997829456386562881883365861 3 [2, 2, 5, 11, 11, 61, 3683482087, 14679800765228693168519] ⟨p2, p2, p5, p11, p11, p61, p3683482087, p14679800765228693168519, trivial⟩ (by decide +kernel)
theorem p12100923316842516285130737581699021227 : Nat.Prime 12100923316842516285130737581699021227 := luc 12100923316842516285130737581699021227 2 [2, 3, 103, 19580782066088214053609607737377057] ⟨p2, p3, p103, p19580782066088214053609607737377057, trivial⟩ (by decide +kernel)
theorem p12928946076958475388333952255888164127 : Nat.Prime 12928946076958475388333952255888164127 := luc 12928946076958475388333952255888164127 3 [2, 3, 36841949, 227356501, 257253859962729509029] ⟨p2, p3, p36841949, p227356501, p257253859962729509029, trivial⟩ (by decide +kernel)
theorem p13299191791705585930166470278250435577 : Nat.Prime 13299191791705585930166470278250435577 := luc 13299191791705585930166470278250435577 3 [2, 2, 2, 7, 7, 3584149, 7370028426311, 1284351695479477] ⟨p2, p2, p2, p7, p7, p3584149, p7370028426311, p1284351695479477, trivial⟩ (by decide +kernel)
theorem p65739441593353249226990167822491673351 : Nat.Prime 65739441593353249226990167822491673351 := luc 65739441593353249226990167822491673351 12 [2, 3, 5, 5, 12048239821, 36375682296081042474124109] ⟨p2, p3, p5, p5, p12048239821, p36375682296081042474124109, trivial⟩ (by decide +kernel)
theorem p92889910109545071761704136568515644391 : Nat.Prime 92889910109545071761704136568515644391 := luc 92889910109545071761704136568515644391 14 [2, 5, 7, 13, 102076824296203375562312237987379829] ⟨p2, p5, p7, p13, p102076824296203375562312237987379829, trivial⟩ (by decide +kernel)
theorem p155977044503780848819565524327628291941 : Nat.Prime 155977044503780848819565524327628291941 := luc 155977044503780848819565524327628291941 2 [2, 2, 3, 5, 162853, 15962969109542639560377101263883] ⟨p2, p2, p3, p5, p162853, p15962969109542639560377101263883, trivial⟩ (by decide +kernel)
theorem p174364355861807270984216517047196603163 : Nat.Prime 174364355861807270984216517047196603163 := luc 174364355861807270984216517047196603163 20 [2, 3, 31, 41, 19489, 30809, 19824911, 1920801581827062367] ⟨p2, p3, p31, p41, p19489, p30809, p19824911, p1920801581827062367, trivial⟩ (by decide +kernel)
theorem p189364130551568076696696739905130877033 : Nat.Prime 189364130551568076696696739905130877033 := luc 189364130551568076696696739905130877033 3 [2, 2, 2, 23, 137, 15073, 26263, 1011435487, 18761912580255083] ⟨p2, p2, p2, p23, p137, p15073, p26263, p1011435487, p18761912580255083, trivial⟩ (by decide +kernel)
theorem p240613609804024281595633874447699372371 : Nat.Prime 240613609804024281595633874447699372371 := luc 240613609804024281595633874447699372371 10 [2, 3, 3, 3, 5, 891161517792682524428273609065553231] ⟨p2, p3, p3, p3, p5, p891161517792682524428273609065553231, trivial⟩ (by decide +kernel)
theorem p580844319208440781686275403921553018897 : Nat.Prime 580844319208440781686275403921553018897 := luc 580844319208440781686275403921553018897 7 [2, 2, 2, 2, 3, 12100923316842516285130737581699021227] ⟨p2, p2, p2, p2, p3, p12100923316842516285130737581699021227, trivial⟩ (by decide +kernel)
theorem p753657505088638039108922435923409836069 : Nat.Prime 753657505088638039108922435923409836069 := luc 753657505088638039108922435923409836069 2 [2, 2, 3, 3, 1055529107, 19833589200024412209288386459] ⟨p2, p2, p3, p3, p1055529107, p19833589200024412209288386459, trivial⟩ (by decide +kernel)
theorem p852680960288434825102732369117038719549 : Nat.Prime 852680960288434825102732369117038719549 := luc 852680960288434825102732369117038719549 2 [2, 2, 10957, 18046817, 1078038567214027107173726123] ⟨p2, p2, p10957, p18046817, p1078038567214027107173726123, trivial⟩ (by decide +kernel)
theorem p953539802941547775798858189336978421687 : Nat.Prime 953539802941547775798858189336978421687 := luc 953539802941547775798858189336978421687 3 [2, 3, 13210368082421, 12030194730284370788790661] ⟨p2, p3, p13210368082421, p12030194730284370788790661, trivial⟩ (by decide +kernel)
theorem p7556327887196055831694689626240416123423 : Nat.Prime 7556327887196055831694689626240416123423 := luc 7556327887196055831694689626240416123423 3 [2, 3, 11, 409, 739, 2857199, 1234416928127, 107398138656829] ⟨p2, p3, p11, p409, p739, p2857199, p1234416928127, p107398138656829, trivial⟩ (by decide +kernel)
theorem p8290232555975018429522294401426796008429 : Nat.Prime 8290232555975018429522294401426796008429 := luc 8290232555975018429522294401426796008429 14 [2, 2, 3, 3, 11, 17, 23, 1973, 207341, 130882775506894521311584511] ⟨p2, p2, p3, p3, p11, p17, p23, p1973, p207341, p130882775506894521311584511, trivial⟩ (by decide +kernel)
theorem p10469877930822931495256775594436280880733 : Nat.Prime 10469877930822931495256775594436280880733 := luc 10469877930822931495256775594436280880733 2 [2, 2, 3, 3, 12641, 7142280533769541, 3221222928900608627] ⟨p2, p2, p3, p3, p12641, p7142280533769541, p3221222928900608627, trivial⟩ (by decide +kernel)
theorem p14433258379744416679408679214298324439047 : Nat.Prime 14433258379744416679408679214298324439047 := luc 14433258379744416679408679214298324439047 6 [2, 3, 11, 11, 17, 16889, 69242845793192783376268498570817] ⟨p2, p3, p11, p11, p17, p16889, p69242845793192783376268498570817, trivial⟩ (by decide +kernel)
theorem p91192558115725202723151486697963210726489 : Nat.Prime 91192558115725202723151486697963210726489 := luc 91192558115725202723151486697963210726489 11 [2, 2, 2, 3, 3, 37, 227, 283, 532859711619231987411234143371687] ⟨p2, p2, p2, p3, p3, p37, p227, p283, p532859711619231987411234143371687, trivial⟩ (by decide +kernel)
theorem p338979020725291683408290579444450894046083 : Nat.Prime 338979020725291683408290579444450894046083 := luc 338979020725291683408290579444450894046083 2 [2, 11442440409276127, 14812356831261671991583583] ⟨p2, p11442440409276127, p14812356831261671991583583, trivial⟩ (by decide +kernel)
theorem p457699105411942932383451930881749642409761 : Nat.Prime 457699105411942932383451930881749642409761 := luc 457699105411942932383451930881749642409761 11 [2, 2, 2, 2, 2, 3, 5, 953539802941547775798858189336978421687] ⟨p2, p2, p2, p2, p2, p3, p5, p953539802941547775798858189336978421687, trivial⟩ (by decide +kernel)
theorem p1003118139272977229954642970803400443509889 : Nat.Prime 1003118139272977229954642970803400443509889 := luc 1003118139272977229954642970803400443509889 3 [2, 2, 2, 2, 2, 2, 2, 23, 32949479, 10341075912361011322846644957113] ⟨p2, p2, p2, p2, p2, p2, p2, p23, p32949479, p10341075912361011322846644957113, trivial⟩ (by decide +kernel)
theorem p1379287441500343691187634084854675609825041 : Nat.Prime 1379287441500343691187634084854675609825041 := luc 1379287441500343691187634084854675609825041 6 [2, 2, 2, 2, 5, 11, 311, 563, 8929, 12421, 5790657881, 13938499829956439] ⟨p2, p2, p2, p2, p5, p11, p311, p563, p8929, p12421, p5790657881, p13938499829956439, trivial⟩ (by decide +kernel)
theorem p5272811083733620988391698185272720270581407 : Nat.Prime 5272811083733620988391698185272720270581407 := luc 5272811083733620988391698185272720270581407 3 [2, 3, 11, 3056593, 26137296338199748763607548553453887] ⟨p2, p3, p11, p3056593, p26137296338199748763607548553453887, trivial⟩ (by decide +kernel)
theorem p11034299532002749529501072678837404878600329 : Nat.Prime 11034299532002749529501072678837404878600329 := luc 11034299532002749529501072678837404878600329 3 [2, 2, 2, 1379287441500343691187634084854675609825041] ⟨p2, p2, p2, p1379287441500343691187634084854675609825041, trivial⟩ (by decide +kernel)
theorem p97497392545595809210274716408958927270183677 : Nat.Prime 97497392545595809210274716408958927270183677 := luc 97497392545595809210274716408958927270183677 6 [2, 2, 3, 17, 929, 201258648112929653, 2556186686705329322737] ⟨p2, p2, p3, p17, p929, p201258648112929653, p2556186686705329322737, trivial⟩ (by decide +kernel)
theorem p121377294852030244824511799466299731394961949 : Nat.Prime 121377294852030244824511799466299731394961949 := luc 121377294852030244824511799466299731394961949 2 [2, 2, 3, 41, 2683, 25151761, 75162583, 48638658104715896483561] ⟨p2, p2, p3, p41, p2683, p25151761, p75162583, p48638658104715896483561, trivial⟩ (by decide +kernel)
theorem p1335150243372332693069629794129297045344581429 : Nat.Prime 1335150243372332693069629794129297045344581429 := luc 1335150243372332693069629794129297045344581429 2 [2, 2, 3, 11, 41, 2683, 25151761, 75162583, 48638658104715896483561] ⟨p2, p2, p3, p11, p41, p2683, p25151761, p75162583, p48638658104715896483561, trivial⟩ (by decide +kernel)
theorem p2298945632507858750938780408778906037973493453 : Nat.Prime 2298945632507858750938780408778906037973493453 := luc 2298945632507858750938780408778906037973493453 2 [2, 2, 109, 5272811083733620988391698185272720270581407] ⟨p2, p2, p109, p5272811083733620988391698185272720270581407, trivial⟩ (by decide +kernel)
theorem p14686652677095659623765927735422267498790395709 : Nat.Prime 14686652677095659623765927735422267498790395709 := luc 14686652677095659623765927735422267498790395709 2 [2, 2, 3, 11, 11, 41, 2683, 25151761, 75162583, 48638658104715896483561] ⟨p2, p2, p3, p11, p11, p41, p2683, p25151761, p75162583, p48638658104715896483561, trivial⟩ (by decide +kernel)
theorem p44104870504744318895879588053431754920260743741 : Nat.Prime 44104870504744318895879588053431754920260743741 := luc 44104870504744318895879588053431754920260743741 2 [2, 2, 3, 3, 5, 23, 16738607, 636453819810980168630946820891941763] ⟨p2, p2, p3, p3, p5, p23, p16738607, p636453819810980168630946820891941763, trivial⟩ (by decide +kernel)
theorem p161553179448052255861425205089644942486682767329 : Nat.Prime 161553179448052255861425205089644942486682767329 := luc 161553179448052255861425205089644942486682767329 17 [2, 2, 2, 2, 2, 3, 3167, 11971679, 44385503388128431316320047179991701] ⟨p2, p2, p2, p2, p2, p3, p3167, p11971679, p44385503388128431316320047179991701, trivial⟩ (by decide +kernel)
theorem p1777084973928574814475677255986094367352577310409 : Nat.Prime 1777084973928574814475677255986094367352577310409 := luc 1777084973928574814475677255986094367352577310409 13 [2, 2, 2, 3, 283, 317, 419, 1549, 15263, 161861429, 514757330598363268726481] ⟨p2, p2, p2, p3, p283, p317, p419, p1549, p15263, p161861429, p514757330598363268726481, trivial⟩ (by decide +kernel)
theorem p19547934713214322959232449815847038040878327274469 : Nat.Prime 19547934713214322959232449815847038040878327274469 := luc 19547934713214322959232449815847038040878327274469 2 [2, 2, 3, 19, 29, 29759, 179691646643, 552868457567634871813939657097] ⟨p2, p2, p3, p19, p29, p29759, p179691646643, p552868457567634871813939657097, trivial⟩ (by decide +kernel)
theorem p215027281845357552551556947974317416801541716909029 : Nat.Prime 215027281845357552551556947974317416801541716909029 := luc 215027281845357552551556947974317416801541716909029 6 [2, 2, 3, 21601, 5790859, 1223123434681, 117118414467099463415133761] ⟨p2, p2, p3, p21601, p5790859, p1223123434681, p117118414467099463415133761, trivial⟩ (by decide +kernel)
theorem p2365300100298933078067126427717491584618660050642269 : Nat.Prime 2365300100298933078067126427717491584618660050642269 := luc 2365300100298933078067126427717491584618660050642269 2 [2, 2, 3, 11, 189479, 3136840143580331, 30148023684840934037389416851] ⟨p2, p2, p3, p11, p189479, p3136840143580331, p30148023684840934037389416851, trivial⟩ (by decide +kernel)
theorem s601 : Prefix 6851431864442163991985495448673029037 68514318644421639919854954486730290345 := jump s600 (direct 6851431864442163991985495448673029035 68514318644421639919854954486730290349 1 (by decide +kernel)) (by decide)
theorem s602 : Prefix 6851431864442163991985495566306949014 68514318644421639919854954239699058392 := jump s601 (factored 6851431864442163991985495448673029037 68514318644421639919854954486730290345 117633919976 [129397311977, 5824367551179104035758670877] ⟨p129397311977, p5824367551179104035758670877, trivial⟩ (by decide +kernel)) (by decide)
theorem s603 : Prefix 6851431864442163991985495566306949017 68514318644421639919854954239699058387 := jump s602 (direct 6851431864442163991985495566306949014 68514318644421639919854954239699058392 2 (by decide +kernel)) (by decide)
theorem s604 : Prefix 6851431864442163991985495566306950424 68514318644421639919854954239699055402 := jump s603 (factored 6851431864442163991985495566306949017 68514318644421639919854954239699058387 1406 [1579, 477300509872475008941358136833476931] ⟨p1579, p477300509872475008941358136833476931, trivial⟩ (by decide +kernel)) (by decide)
theorem s605 : Prefix 6851431864442163991985495566306950441 68514318644421639919854954239699055285 := jump s604 (direct 6851431864442163991985495566306950424 68514318644421639919854954239699055402 16 (by decide +kernel)) (by decide)
theorem s606 : Prefix 6851431864442163991985495566306950442 68514318644421639919854954239699055282 := jump s605 (direct 6851431864442163991985495566306950441 68514318644421639919854954239699055285 0 (by decide +kernel)) (by decide)
theorem s607 : Prefix 6851431864442163991985495566306950525 68514318644421639919854954239699055097 := jump s606 (direct 6851431864442163991985495566306950442 68514318644421639919854954239699055282 82 (by decide +kernel)) (by decide)
theorem s608 : Prefix 6851431864442163991985495566306950541 68514318644421639919854954239699055051 := jump s607 (direct 6851431864442163991985495566306950525 68514318644421639919854954239699055097 15 (by decide +kernel)) (by decide)
theorem s609 : Prefix 6851431864442163991985495566306950544 68514318644421639919854954239699055042 := jump s608 (direct 6851431864442163991985495566306950541 68514318644421639919854954239699055051 2 (by decide +kernel)) (by decide)
theorem s610 : Prefix 6851431864442163991985495566306950969 68514318644421639919854954239699053959 := jump s609 (factored 6851431864442163991985495566306950544 68514318644421639919854954239699055042 424 [659, 2333, 7299740091169, 67153163674064390683] ⟨p659, p2333, p7299740091169, p67153163674064390683, trivial⟩ (by decide +kernel)) (by decide)
theorem s611 : Prefix 6851431864442163991985495566306950970 68514318644421639919854954239699053950 := jump s610 (direct 6851431864442163991985495566306950969 68514318644421639919854954239699053959 0 (by decide +kernel)) (by decide)
theorem s612 : Prefix 6851431864442163991985495566306950971 68514318644421639919854954239699053943 := jump s611 (direct 6851431864442163991985495566306950970 68514318644421639919854954239699053950 0 (by decide +kernel)) (by decide)
theorem s613 : Prefix 6851431864442163991985495566306951672 68514318644421639919854954239699052516 := jump s612 (factored 6851431864442163991985495566306950971 68514318644421639919854954239699053943 700 [727, 2693, 32266299849827, 11930375106308402917] ⟨p727, p2693, p32266299849827, p11930375106308402917, trivial⟩ (by decide +kernel)) (by decide)
theorem s614 : Prefix 6851431864442163992157884047127719852 68514318644421639918734428402678827246 := jump s613 (factored 6851431864442163991985495566306951672 68514318644421639919854954239699052516 172388480820768179 [948137356199457091, 794882197353368648779] ⟨p948137356199457091, p794882197353368648779, trivial⟩ (by decide +kernel)) (by decide)
theorem s615 : Prefix 6851431864442163992157884047127719858 68514318644421639918734428402678827222 := jump s614 (direct 6851431864442163992157884047127719852 68514318644421639918734428402678827246 5 (by decide +kernel)) (by decide)
theorem s616 : Prefix 6851431864442163992157884047127719865 68514318644421639918734428402678826725 := jump s615 (direct 6851431864442163992157884047127719858 68514318644421639918734428402678827222 6 (by decide +kernel)) (by decide)
theorem s617 : Prefix 6851431864442163992157884047127719867 68514318644421639918734428402678826721 := jump s616 (direct 6851431864442163992157884047127719865 68514318644421639918734428402678826725 1 (by decide +kernel)) (by decide)
theorem s618 : Prefix 6851431864442163992157923508690019055 68514318644421639918734320083652028353 := jump s617 (factored 6851431864442163992157884047127719867 68514318644421639918734428402678826721 39461562299187 [68857464499181, 10945182349803224942350469] ⟨p68857464499181, p10945182349803224942350469, trivial⟩ (by decide +kernel)) (by decide)
theorem s619 : Prefix 6851431864442163992157923508690019057 68514318644421639918734320083652028349 := jump s618 (direct 6851431864442163992157923508690019055 68514318644421639918734320083652028353 1 (by decide +kernel)) (by decide)
theorem s620 : Prefix 6851431864442163992157923508690019063 68514318644421639918734320083652028337 := jump s619 (direct 6851431864442163992157923508690019057 68514318644421639918734320083652028349 5 (by decide +kernel)) (by decide)
theorem s621 : Prefix 6851431864442163992157923508690019120 68514318644421639918734320083652028208 := jump s620 (direct 6851431864442163992157923508690019063 68514318644421639918734320083652028337 56 (by decide +kernel)) (by decide)
theorem s622 : Prefix 6851431864442163992157923508690019531 68514318644421639918734320083652025891 := jump s621 (factored 6851431864442163992157923508690019120 68514318644421639918734320083652028208 410 [1907, 3907, 1437011, 35595008431, 1977564837074821] ⟨p1907, p3907, p1437011, p35595008431, p1977564837074821, trivial⟩ (by decide +kernel)) (by decide)
theorem s623 : Prefix 6851431864442163992157923508690019534 68514318644421639918734320083652025886 := jump s622 (direct 6851431864442163992157923508690019531 68514318644421639918734320083652025891 2 (by decide +kernel)) (by decide)
theorem s624 : Prefix 6851431864442163992157923508690021089 68514318644421639918734320083652022279 := jump s623 (factored 6851431864442163992157923508690019534 68514318644421639918734320083652025886 1554 [2053, 425035105348381217, 863694745139257709] ⟨p2053, p425035105348381217, p863694745139257709, trivial⟩ (by decide +kernel)) (by decide)
theorem s625 : Prefix 6851431864442163992157923508690021094 68514318644421639918734320083652022246 := jump s624 (direct 6851431864442163992157923508690021089 68514318644421639918734320083652022279 4 (by decide +kernel)) (by decide)
theorem s626 : Prefix 6851431864442163992157923508690021097 68514318644421639918734320083652022241 := jump s625 (direct 6851431864442163992157923508690021094 68514318644421639918734320083652022246 2 (by decide +kernel)) (by decide)
theorem s627 : Prefix 6851431864442163992157923508690267237 68514318644421639918734320083651431349 := jump s626 (factored 6851431864442163992157923508690021097 68514318644421639918734320083652022241 246139 [344753, 275494073, 1893790378481, 4190075115701] ⟨p344753, p275494073, p1893790378481, p4190075115701, trivial⟩ (by decide +kernel)) (by decide)
theorem s628 : Prefix 6851431864442163992157923508690267238 68514318644421639918734320083651431316 := jump s627 (direct 6851431864442163992157923508690267237 68514318644421639918734320083651431349 0 (by decide +kernel)) (by decide)
theorem s629 : Prefix 6851431864442163992157923508690267241 68514318644421639918734320083651431307 := jump s628 (direct 6851431864442163992157923508690267238 68514318644421639918734320083651431316 2 (by decide +kernel)) (by decide)
theorem s630 : Prefix 6851431864442163992157923508690267388 68514318644421639918734320083651430998 := jump s629 (factored 6851431864442163992157923508690267241 68514318644421639918734320083651431307 146 [163, 4623665675390417417846149913640595003] ⟨p163, p4623665675390417417846149913640595003, trivial⟩ (by decide +kernel)) (by decide)
theorem s631 : Prefix 6851431864442163992157923508690267395 68514318644421639918734320083651430985 := jump s630 (direct 6851431864442163992157923508690267388 68514318644421639918734320083651430998 6 (by decide +kernel)) (by decide)
theorem s632 : Prefix 6851431864442163992157923508690267396 68514318644421639918734320083651430972 := jump s631 (direct 6851431864442163992157923508690267395 68514318644421639918734320083651430985 0 (by decide +kernel)) (by decide)
theorem s633 : Prefix 6851431864442163992157923508690277670 68514318644421639918734320083651403940 := jump s632 (factored 6851431864442163992157923508690267396 68514318644421639918734320083651430972 10273 [16759, 6250853993, 7194267345213826101214247] ⟨p16759, p6250853993, p7194267345213826101214247, trivial⟩ (by decide +kernel)) (by decide)
theorem s634 : Prefix 6851431864442163992157923508690277679 68514318644421639918734320083651403919 := jump s633 (direct 6851431864442163992157923508690277670 68514318644421639918734320083651403940 8 (by decide +kernel)) (by decide)
theorem s635 : Prefix 6851431864442163992157923508690305229 68514318644421639918734320083650678613 := jump s634 (factored 6851431864442163992157923508690277679 68514318644421639918734320083651403919 27549 [223061, 267401, 697757, 18108528223029948830957] ⟨p223061, p267401, p697757, p18108528223029948830957, trivial⟩ (by decide +kernel)) (by decide)
theorem s636 : Prefix 6851431864442163992157923508690305230 68514318644421639918734320083650678544 := jump s635 (direct 6851431864442163992157923508690305229 68514318644421639918734320083650678613 0 (by decide +kernel)) (by decide)
theorem s637 : Prefix 6851431864442163992157923508690305241 68514318644421639918734320083650678427 := jump s636 (direct 6851431864442163992157923508690305230 68514318644421639918734320083650678544 10 (by decide +kernel)) (by decide)
theorem s638 : Prefix 6851431864442163992157923508690305242 68514318644421639918734320083650678424 := jump s637 (direct 6851431864442163992157923508690305241 68514318644421639918734320083650678427 0 (by decide +kernel)) (by decide)
theorem s639 : Prefix 6851431864442163992157923508690305252 68514318644421639918734320083650678402 := jump s638 (direct 6851431864442163992157923508690305242 68514318644421639918734320083650678424 9 (by decide +kernel)) (by decide)
theorem s640 : Prefix 6851431864442163992157923508690305279 68514318644421639918734320083650678329 := jump s639 (direct 6851431864442163992157923508690305252 68514318644421639918734320083650678402 26 (by decide +kernel)) (by decide)
theorem s641 : Prefix 6851431864442163992157923508690305281 68514318644421639918734320083650678325 := jump s640 (direct 6851431864442163992157923508690305279 68514318644421639918734320083650678329 1 (by decide +kernel)) (by decide)
theorem s642 : Prefix 75365750508863803910892243592340983607 753657505088638039108922435923409836069 := restart s641 p753657505088638039108922435923409836069
theorem s643 : Prefix 75365750508863803910892243592340983609 753657505088638039108922435923409836065 := jump s642 (direct 75365750508863803910892243592340983607 753657505088638039108922435923409836069 1 (by decide +kernel)) (by decide)
theorem s644 : Prefix 75365750508863803910892243592340983619 753657505088638039108922435923409836037 := jump s643 (direct 75365750508863803910892243592340983609 753657505088638039108922435923409836065 9 (by decide +kernel)) (by decide)
theorem s645 : Prefix 75365750508863803910892243592340983650 753657505088638039108922435923409835966 := jump s644 (direct 75365750508863803910892243592340983619 753657505088638039108922435923409836037 30 (by decide +kernel)) (by decide)
theorem s646 : Prefix 75365750508863803910892243592340983651 753657505088638039108922435923409835963 := jump s645 (direct 75365750508863803910892243592340983650 753657505088638039108922435923409835966 0 (by decide +kernel)) (by decide)
theorem s647 : Prefix 75365750508863803910892243592340983723 753657505088638039108922435923409835701 := jump s646 (direct 75365750508863803910892243592340983651 753657505088638039108922435923409835963 71 (by decide +kernel)) (by decide)
theorem s648 : Prefix 75365750508863803910892243592340983726 753657505088638039108922435923409835696 := jump s647 (direct 75365750508863803910892243592340983723 753657505088638039108922435923409835701 2 (by decide +kernel)) (by decide)
theorem s649 : Prefix 75365750508863803910892243592340983730 753657505088638039108922435923409835682 := jump s648 (direct 75365750508863803910892243592340983726 753657505088638039108922435923409835696 3 (by decide +kernel)) (by decide)
theorem s650 : Prefix 75365750508863803910892243592340983732 753657505088638039108922435923409835564 := jump s649 (direct 75365750508863803910892243592340983730 753657505088638039108922435923409835682 1 (by decide +kernel)) (by decide)
theorem s651 : Prefix 75365750508863803910892243592340983737 753657505088638039108922435923409835493 := jump s650 (direct 75365750508863803910892243592340983732 753657505088638039108922435923409835564 4 (by decide +kernel)) (by decide)
theorem s652 : Prefix 75365750508863803910892243592340983745 753657505088638039108922435923409835473 := jump s651 (direct 75365750508863803910892243592340983737 753657505088638039108922435923409835493 7 (by decide +kernel)) (by decide)
theorem s653 : Prefix 75365750508863803910892243592340983750 753657505088638039108922435923409835462 := jump s652 (direct 75365750508863803910892243592340983745 753657505088638039108922435923409835473 4 (by decide +kernel)) (by decide)
theorem s654 : Prefix 75365750508863803910892243592340983751 753657505088638039108922435923409835439 := jump s653 (direct 75365750508863803910892243592340983750 753657505088638039108922435923409835462 0 (by decide +kernel)) (by decide)
theorem s655 : Prefix 75365750508863803910892243592340983753 753657505088638039108922435923409835435 := jump s654 (direct 75365750508863803910892243592340983751 753657505088638039108922435923409835439 1 (by decide +kernel)) (by decide)
theorem s656 : Prefix 75365750508863803910892243592437757754 753657505088638039108922435923179996922 := jump s655 (factored 75365750508863803910892243592340983753 753657505088638039108922435923409835435 96774000 [133064513, 62302355219043400626267251247953] ⟨p133064513, p62302355219043400626267251247953, trivial⟩ (by decide +kernel)) (by decide)
theorem s657 : Prefix 75365750508863803910892243592437757756 753657505088638039108922435923179996918 := jump s656 (direct 75365750508863803910892243592437757754 753657505088638039108922435923179996922 1 (by decide +kernel)) (by decide)
theorem s658 : Prefix 75365750508863803910892243592437757768 753657505088638039108922435923179996824 := jump s657 (direct 75365750508863803910892243592437757756 753657505088638039108922435923179996918 11 (by decide +kernel)) (by decide)
theorem s659 : Prefix 75365750508863803910892243592437757771 753657505088638039108922435923179996813 := jump s658 (direct 75365750508863803910892243592437757768 753657505088638039108922435923179996824 2 (by decide +kernel)) (by decide)
theorem s660 : Prefix 75365750508863803910892243592437757773 753657505088638039108922435923179996799 := jump s659 (direct 75365750508863803910892243592437757771 753657505088638039108922435923179996813 1 (by decide +kernel)) (by decide)
theorem s661 : Prefix 75365750508863803910892243592437757786 753657505088638039108922435923179996750 := jump s660 (direct 75365750508863803910892243592437757773 753657505088638039108922435923179996799 12 (by decide +kernel)) (by decide)
theorem s662 : Prefix 75365750508863803941612806910095121473 753657505088638039010616633306436916731 := jump s661 (factored 75365750508863803910892243592437757786 753657505088638039108922435923179996750 30720563317657363686 [67585239299085716333, 122663360253681420893] ⟨p67585239299085716333, p122663360253681420893, trivial⟩ (by decide +kernel)) (by decide)
theorem s663 : Prefix 75365750508863803941612806910095121475 753657505088638039010616633306436916727 := jump s662 (direct 75365750508863803941612806910095121473 753657505088638039010616633306436916731 1 (by decide +kernel)) (by decide)
theorem s664 : Prefix 75365750508863803941612806910095121654 753657505088638039010616633306436916356 := jump s663 (factored 75365750508863803941612806910095121475 753657505088638039010616633306436916727 178 [193, 557, 251081, 307142814498017973174100190809] ⟨p193, p557, p251081, p307142814498017973174100190809, trivial⟩ (by decide +kernel)) (by decide)
theorem s665 : Prefix 75365750508863803941612806910095121688 753657505088638039010616633306436916286 := jump s664 (direct 75365750508863803941612806910095121654 753657505088638039010616633306436916356 33 (by decide +kernel)) (by decide)
theorem s666 : Prefix 75365750508863803941612806910095121690 753657505088638039010616633306436916274 := jump s665 (direct 75365750508863803941612806910095121688 753657505088638039010616633306436916286 1 (by decide +kernel)) (by decide)
theorem s667 : Prefix 75365750508863803941612806910095121691 753657505088638039010616633306436916181 := jump s666 (direct 75365750508863803941612806910095121690 753657505088638039010616633306436916274 0 (by decide +kernel)) (by decide)
theorem s668 : Prefix 75365750508863803941612806910095121842 753657505088638039010616633306436915714 := jump s667 (factored 75365750508863803941612806910095121691 753657505088638039010616633306436916181 150 [281, 317, 10957, 8493945492334730384433307986361] ⟨p281, p317, p10957, p8493945492334730384433307986361, trivial⟩ (by decide +kernel)) (by decide)
theorem s669 : Prefix 75365750508863803941612806910095121844 753657505088638039010616633306436915680 := jump s668 (direct 75365750508863803941612806910095121842 753657505088638039010616633306436915714 1 (by decide +kernel)) (by decide)
theorem s670 : Prefix 75365750508863803941612806910095121847 753657505088638039010616633306436915661 := jump s669 (direct 75365750508863803941612806910095121844 753657505088638039010616633306436915680 2 (by decide +kernel)) (by decide)
theorem s671 : Prefix 75365750508863803941612806910095121850 753657505088638039010616633306436915656 := jump s670 (direct 75365750508863803941612806910095121847 753657505088638039010616633306436915661 2 (by decide +kernel)) (by decide)
theorem s672 : Prefix 75365750508863803941612806910095121961 753657505088638039010616633306436915407 := jump s671 (direct 75365750508863803941612806910095121850 753657505088638039010616633306436915656 110 (by decide +kernel)) (by decide)
theorem s673 : Prefix 75365750508863803941612806910095121970 753657505088638039010616633306436915328 := jump s672 (direct 75365750508863803941612806910095121961 753657505088638039010616633306436915407 8 (by decide +kernel)) (by decide)
theorem s674 : Prefix 75365750508863803941612806910095121973 753657505088638039010616633306436915317 := jump s673 (direct 75365750508863803941612806910095121970 753657505088638039010616633306436915328 2 (by decide +kernel)) (by decide)
theorem s675 : Prefix 75365750508863803941612806910095122977 753657505088638039010616633306436911133 := jump s674 (factored 75365750508863803941612806910095121973 753657505088638039010616633306436915317 1003 [3181, 4277743237, 609239889943635956487878797] ⟨p3181, p4277743237, p609239889943635956487878797, trivial⟩ (by decide +kernel)) (by decide)
theorem s676 : Prefix 75365750508863803941612806910095122992 753657505088638039010616633306436911078 := jump s675 (direct 75365750508863803941612806910095122977 753657505088638039010616633306436911133 14 (by decide +kernel)) (by decide)
theorem s677 : Prefix 75365750508863803941612806910095122993 753657505088638039010616633306436911075 := jump s676 (direct 75365750508863803941612806910095122992 753657505088638039010616633306436911078 0 (by decide +kernel)) (by decide)
theorem s678 : Prefix 75365750508863803941612806910095123110 753657505088638039010616633306436910642 := jump s677 (direct 75365750508863803941612806910095122993 753657505088638039010616633306436911075 116 (by decide +kernel)) (by decide)
theorem s679 : Prefix 75365750508863803941612806910095123111 753657505088638039010616633306436910635 := jump s678 (direct 75365750508863803941612806910095123110 753657505088638039010616633306436910642 0 (by decide +kernel)) (by decide)
theorem s680 : Prefix 75365750508863803941612806910095123113 753657505088638039010616633306436910631 := jump s679 (direct 75365750508863803941612806910095123111 753657505088638039010616633306436910635 1 (by decide +kernel)) (by decide)
theorem s681 : Prefix 75365750508863803941612806910095123165 753657505088638039010616633306436910527 := jump s680 (direct 75365750508863803941612806910095123113 753657505088638039010616633306436910631 51 (by decide +kernel)) (by decide)
theorem s682 : Prefix 75365750508863803941612806910095123167 753657505088638039010616633306436910523 := jump s681 (direct 75365750508863803941612806910095123165 753657505088638039010616633306436910527 1 (by decide +kernel)) (by decide)
theorem s683 : Prefix 75365750508863803941612806910095123233 753657505088638039010616633306436910391 := jump s682 (direct 75365750508863803941612806910095123167 753657505088638039010616633306436910523 65 (by decide +kernel)) (by decide)
theorem s684 : Prefix 75365750508863803941612806910095123241 753657505088638039010616633306436910353 := jump s683 (direct 75365750508863803941612806910095123233 753657505088638039010616633306436910391 7 (by decide +kernel)) (by decide)
theorem s685 : Prefix 75365750508863803941612806910095123250 753657505088638039010616633306436910326 := jump s684 (direct 75365750508863803941612806910095123241 753657505088638039010616633306436910353 8 (by decide +kernel)) (by decide)
theorem s686 : Prefix 75365750508863803941612806918997321675 753657505088638039010616633223712685051 := jump s685 (factored 75365750508863803941612806910095123250 753657505088638039010616633306436910326 8902198424 [73822026851, 112300256571223066777000465619] ⟨p73822026851, p112300256571223066777000465619, trivial⟩ (by decide +kernel)) (by decide)
theorem s687 : Prefix 75365750508863803941612806918997321676 753657505088638039010616633223712685048 := jump s686 (direct 75365750508863803941612806918997321675 753657505088638039010616633223712685051 0 (by decide +kernel)) (by decide)
theorem s688 : Prefix 75365750508863803941612806918997321678 753657505088638039010616633223712685036 := jump s687 (direct 75365750508863803941612806918997321676 753657505088638039010616633223712685048 1 (by decide +kernel)) (by decide)
theorem s689 : Prefix 75365750508863803941612806918997321679 753657505088638039010616633223712685033 := jump s688 (direct 75365750508863803941612806918997321678 753657505088638039010616633223712685036 0 (by decide +kernel)) (by decide)
theorem s690 : Prefix 75365750508863803941612806919004316489 753657505088638039010616633223692875087 := jump s689 (factored 75365750508863803941612806918997321679 753657505088638039010616633223712685033 6994809 [12815137, 646909397533168660586484124315417] ⟨p12815137, p646909397533168660586484124315417, trivial⟩ (by decide +kernel)) (by decide)
theorem s691 : Prefix 75365750508863803941612806919004316491 753657505088638039010616633223692875073 := jump s690 (direct 75365750508863803941612806919004316489 753657505088638039010616633223692875087 1 (by decide +kernel)) (by decide)
theorem s692 : Prefix 75365750508863803941612806919004327738 753657505088638039010616633223692834794 := jump s691 (factored 75365750508863803941612806919004316491 753657505088638039010616633223692875073 11246 [29033, 76603, 2676421684213, 1392754214422788527] ⟨p29033, p76603, p2676421684213, p1392754214422788527, trivial⟩ (by decide +kernel)) (by decide)
theorem s693 : Prefix 75365750508863803941612806919004327741 753657505088638039010616633223692834765 := jump s692 (direct 75365750508863803941612806919004327738 753657505088638039010616633223692834794 2 (by decide +kernel)) (by decide)
theorem s694 : Prefix 75365750508863803941612806919012887535 753657505088638039010616633223666815045 := jump s693 (factored 75365750508863803941612806919004327741 753657505088638039010616633223692834765 8559793 [17459927, 40674069199403, 11673649961920341649] ⟨p17459927, p40674069199403, p11673649961920341649, trivial⟩ (by decide +kernel)) (by decide)
theorem s695 : Prefix 75365750508863803941612806919012887536 753657505088638039010616633223666815042 := jump s694 (direct 75365750508863803941612806919012887535 753657505088638039010616633223666815045 0 (by decide +kernel)) (by decide)
theorem s696 : Prefix 75365750508863803941612806919012888791 753657505088638039010616633223666712959 := jump s695 (factored 75365750508863803941612806919012887536 753657505088638039010616633223666815042 1254 [100829, 25306867, 3248948825848585776448368923] ⟨p100829, p25306867, p3248948825848585776448368923, trivial⟩ (by decide +kernel)) (by decide)
theorem s697 : Prefix 75365750508863803941612806919012888793 753657505088638039010616633223666712949 := jump s696 (direct 75365750508863803941612806919012888791 753657505088638039010616633223666712959 1 (by decide +kernel)) (by decide)
theorem s698 : Prefix 75365750508863803941612806919012888800 753657505088638039010616633223666712936 := jump s697 (direct 75365750508863803941612806919012888793 753657505088638039010616633223666712949 6 (by decide +kernel)) (by decide)
theorem s699 : Prefix 75365750508863803941612806919012889674 753657505088638039010616633223666711180 := jump s698 (factored 75365750508863803941612806919012888800 753657505088638039010616633223666712936 873 [883, 1076587, 8720811083007050916195170658889] ⟨p883, p1076587, p8720811083007050916195170658889, trivial⟩ (by decide +kernel)) (by decide)
theorem s700 : Prefix 75365750508863803941612806919012889681 753657505088638039010616633223666711163 := jump s699 (direct 75365750508863803941612806919012889674 753657505088638039010616633223666711180 6 (by decide +kernel)) (by decide)
theorem s701 : Prefix 75365750508863803941612806919012889684 753657505088638039010616633223666711158 := jump s700 (direct 75365750508863803941612806919012889681 753657505088638039010616633223666711163 2 (by decide +kernel)) (by decide)
theorem s702 : Prefix 829023255597501842952229440142679600843 8290232555975018429522294401426796008429 := restart s701 p8290232555975018429522294401426796008429
theorem s703 : Prefix 829023255597501842952229440142679600845 8290232555975018429522294401426796008425 := jump s702 (direct 829023255597501842952229440142679600843 8290232555975018429522294401426796008429 1 (by decide +kernel)) (by decide)
theorem s704 : Prefix 829023255597501842952229440142679600994 8290232555975018429522294401426796008000 := jump s703 (factored 829023255597501842952229440142679600845 8290232555975018429522294401426796008425 148 [277, 6426543895640673667, 51227380781048161051] ⟨p277, p6426543895640673667, p51227380781048161051, trivial⟩ (by decide +kernel)) (by decide)
theorem s705 : Prefix 829023255597501842952229440142679601040 8290232555975018429522294401426796007908 := jump s704 (direct 829023255597501842952229440142679600994 8290232555975018429522294401426796008000 45 (by decide +kernel)) (by decide)
theorem s706 : Prefix 829023255597501842952229440142679601043 8290232555975018429522294401426796007903 := jump s705 (direct 829023255597501842952229440142679601040 8290232555975018429522294401426796007908 2 (by decide +kernel)) (by decide)
theorem s707 : Prefix 829023255597501842952229440143077132520 8290232555975018429522294401425305264234 := jump s706 (factored 829023255597501842952229440142679601043 8290232555975018429522294401426796007903 397531476 [1093212193, 103917831872891, 802721424961718663] ⟨p1093212193, p103917831872891, p802721424961718663, trivial⟩ (by decide +kernel)) (by decide)
theorem s708 : Prefix 829023255597501842952229440143077132527 8290232555975018429522294401425305264221 := jump s707 (direct 829023255597501842952229440143077132520 8290232555975018429522294401425305264234 6 (by decide +kernel)) (by decide)
theorem s709 : Prefix 829023255597501842952229440143077132547 8290232555975018429522294401425305264171 := jump s708 (direct 829023255597501842952229440143077132527 8290232555975018429522294401425305264221 19 (by decide +kernel)) (by decide)
theorem s710 : Prefix 829023255597501842952229440143077132554 8290232555975018429522294401425305264148 := jump s709 (direct 829023255597501842952229440143077132547 8290232555975018429522294401425305264171 6 (by decide +kernel)) (by decide)
theorem s711 : Prefix 829023255597501842952229440143077132555 8290232555975018429522294401425305264145 := jump s710 (direct 829023255597501842952229440143077132554 8290232555975018429522294401425305264148 0 (by decide +kernel)) (by decide)
theorem s712 : Prefix 829023255597501842952229440143077132558 8290232555975018429522294401425305264124 := jump s711 (direct 829023255597501842952229440143077132555 8290232555975018429522294401425305264145 2 (by decide +kernel)) (by decide)
theorem s713 : Prefix 829023255597501842952229440143077132700 8290232555975018429522294401425305263826 := jump s712 (factored 829023255597501842952229440143077132558 8290232555975018429522294401425305264124 141 [157, 580844319208440781686275403921553018897] ⟨p157, p580844319208440781686275403921553018897, trivial⟩ (by decide +kernel)) (by decide)
theorem s714 : Prefix 829023255597501842952229440143077153105 8290232555975018429522294401425305192391 := jump s713 (factored 829023255597501842952229440143077132700 8290232555975018429522294401425305263826 20404 [51031, 1787003157212776600982642676327797299] ⟨p51031, p1787003157212776600982642676327797299, trivial⟩ (by decide +kernel)) (by decide)
theorem s715 : Prefix 829023255597501842952229440143077153155 8290232555975018429522294401425305192269 := jump s714 (direct 829023255597501842952229440143077153105 8290232555975018429522294401425305192391 49 (by decide +kernel)) (by decide)
theorem s716 : Prefix 829023255597501842952229440143077153652 8290232555975018429522294401425305191250 := jump s715 (factored 829023255597501842952229440143077153155 8290232555975018429522294401425305192269 496 [523, 174364355861807270984216517047196603163] ⟨p523, p174364355861807270984216517047196603163, trivial⟩ (by decide +kernel)) (by decide)
theorem s717 : Prefix 829023255597501842952229440143077153668 8290232555975018429522294401425305191218 := jump s716 (direct 829023255597501842952229440143077153652 8290232555975018429522294401425305191250 15 (by decide +kernel)) (by decide)
theorem s718 : Prefix 829023255597501842952229440143077153669 8290232555975018429522294401425305191215 := jump s717 (direct 829023255597501842952229440143077153668 8290232555975018429522294401425305191218 0 (by decide +kernel)) (by decide)
theorem s719 : Prefix 829023255597501842952229440143077153674 8290232555975018429522294401425305191204 := jump s718 (direct 829023255597501842952229440143077153669 8290232555975018429522294401425305191215 4 (by decide +kernel)) (by decide)
theorem s720 : Prefix 829023255597501842952229440143077153729 8290232555975018429522294401425305191049 := jump s719 (direct 829023255597501842952229440143077153674 8290232555975018429522294401425305191204 54 (by decide +kernel)) (by decide)
theorem s721 : Prefix 829023255597501842952229440143077153732 8290232555975018429522294401425305191044 := jump s720 (direct 829023255597501842952229440143077153729 8290232555975018429522294401425305191049 2 (by decide +kernel)) (by decide)
theorem s722 : Prefix 829023255597501842952229440143077153794 8290232555975018429522294401425305190916 := jump s721 (direct 829023255597501842952229440143077153732 8290232555975018429522294401425305191044 61 (by decide +kernel)) (by decide)
theorem s723 : Prefix 829023255597501842952229440143077153817 8290232555975018429522294401425305182057 := jump s722 (direct 829023255597501842952229440143077153794 8290232555975018429522294401425305190916 22 (by decide +kernel)) (by decide)
theorem s724 : Prefix 829023255597501842952229440143077153819 8290232555975018429522294401425305182053 := jump s723 (direct 829023255597501842952229440143077153817 8290232555975018429522294401425305182057 1 (by decide +kernel)) (by decide)
theorem s725 : Prefix 829023255597501842952229440143077153822 8290232555975018429522294401425305182038 := jump s724 (direct 829023255597501842952229440143077153819 8290232555975018429522294401425305182053 2 (by decide +kernel)) (by decide)
theorem s726 : Prefix 829023255597501842952229440143077153846 8290232555975018429522294401425305181878 := jump s725 (direct 829023255597501842952229440143077153822 8290232555975018429522294401425305182038 23 (by decide +kernel)) (by decide)
theorem s727 : Prefix 829023255597501842952229440143077153849 8290232555975018429522294401425305181873 := jump s726 (direct 829023255597501842952229440143077153846 8290232555975018429522294401425305181878 2 (by decide +kernel)) (by decide)
theorem s728 : Prefix 829023255597501842952229440143077153855 8290232555975018429522294401425305181851 := jump s727 (direct 829023255597501842952229440143077153849 8290232555975018429522294401425305181873 5 (by decide +kernel)) (by decide)
theorem s729 : Prefix 829023255597501842952229440143077153858 8290232555975018429522294401425305181846 := jump s728 (direct 829023255597501842952229440143077153855 8290232555975018429522294401425305181851 2 (by decide +kernel)) (by decide)
theorem s730 : Prefix 829023255597501842952229440143077153881 8290232555975018429522294401425305181801 := jump s729 (direct 829023255597501842952229440143077153858 8290232555975018429522294401425305181846 22 (by decide +kernel)) (by decide)
theorem s731 : Prefix 829023255597501842952229440143077153882 8290232555975018429522294401425305181792 := jump s730 (direct 829023255597501842952229440143077153881 8290232555975018429522294401425305181801 0 (by decide +kernel)) (by decide)
theorem s732 : Prefix 829023255597501842952229440143365832151 8290232555975018429522294401424440382325 := jump s731 (factored 829023255597501842952229440143077153882 8290232555975018429522294401425305181792 288678268 [576121199, 158287107424639659414347012104451] ⟨p576121199, p158287107424639659414347012104451, trivial⟩ (by decide +kernel)) (by decide)
theorem s733 : Prefix 829023255597501842952229440143365832152 8290232555975018429522294401424440382322 := jump s732 (direct 829023255597501842952229440143365832151 8290232555975018429522294401424440382325 0 (by decide +kernel)) (by decide)
theorem s734 : Prefix 829023255597501842952229440143365832578 8290232555975018429522294401424440381464 := jump s733 (factored 829023255597501842952229440143365832152 8290232555975018429522294401424440382322 425 [433, 14551, 3254813, 4048679, 10891543231, 100843951519] ⟨p433, p14551, p3254813, p4048679, p10891543231, p100843951519, trivial⟩ (by decide +kernel)) (by decide)
theorem s735 : Prefix 829023255597501842952229440143365832582 8290232555975018429522294401424440381454 := jump s734 (direct 829023255597501842952229440143365832578 8290232555975018429522294401424440381464 3 (by decide +kernel)) (by decide)
theorem s736 : Prefix 829023255597501842952229440143365832604 8290232555975018429522294401424440381396 := jump s735 (direct 829023255597501842952229440143365832582 8290232555975018429522294401424440381454 21 (by decide +kernel)) (by decide)
theorem s737 : Prefix 829023255597501842952229440143365832610 8290232555975018429522294401424440381384 := jump s736 (direct 829023255597501842952229440143365832604 8290232555975018429522294401424440381396 5 (by decide +kernel)) (by decide)
theorem s738 : Prefix 829023255597501842952229440143365832621 8290232555975018429522294401424440381363 := jump s737 (direct 829023255597501842952229440143365832610 8290232555975018429522294401424440381384 10 (by decide +kernel)) (by decide)
theorem s739 : Prefix 829023255597501842952229440143365832623 8290232555975018429522294401424440381311 := jump s738 (direct 829023255597501842952229440143365832621 8290232555975018429522294401424440381363 1 (by decide +kernel)) (by decide)
theorem s740 : Prefix 829023255597501842952229440143365832628 8290232555975018429522294401424440381116 := jump s739 (direct 829023255597501842952229440143365832623 8290232555975018429522294401424440381311 4 (by decide +kernel)) (by decide)
theorem s741 : Prefix 829023255597501842952229440143365832629 8290232555975018429522294401424440381113 := jump s740 (direct 829023255597501842952229440143365832628 8290232555975018429522294401424440381116 0 (by decide +kernel)) (by decide)
theorem s742 : Prefix 829023255597501842952229440143365832875 8290232555975018429522294401424440380495 := jump s741 (factored 829023255597501842952229440143365832629 8290232555975018429522294401424440381113 245 [373, 3658193053, 66831921244520790184537429141] ⟨p373, p3658193053, p66831921244520790184537429141, trivial⟩ (by decide +kernel)) (by decide)
theorem s743 : Prefix 829023255597501842952229440143365832876 8290232555975018429522294401424440380488 := jump s742 (direct 829023255597501842952229440143365832875 8290232555975018429522294401424440380495 0 (by decide +kernel)) (by decide)
theorem s744 : Prefix 829023255597501842952229440143365832888 8290232555975018429522294401424440380464 := jump s743 (direct 829023255597501842952229440143365832876 8290232555975018429522294401424440380488 11 (by decide +kernel)) (by decide)
theorem s745 : Prefix 829023255597501842952229440143365832976 8290232555975018429522294401424440380280 := jump s744 (direct 829023255597501842952229440143365832888 8290232555975018429522294401424440380464 87 (by decide +kernel)) (by decide)
theorem s746 : Prefix 829023255597501842952229440143365833135 8290232555975018429522294401424440379785 := jump s745 (factored 829023255597501842952229440143365832976 8290232555975018429522294401424440380280 158 [337, 38713, 6989927483221095937205801286640849] ⟨p337, p38713, p6989927483221095937205801286640849, trivial⟩ (by decide +kernel)) (by decide)
theorem s747 : Prefix 829023255597501842952229440143365833141 8290232555975018429522294401424440379751 := jump s746 (direct 829023255597501842952229440143365833135 8290232555975018429522294401424440379785 5 (by decide +kernel)) (by decide)
theorem s748 : Prefix 829023255597501842952229440143365833142 8290232555975018429522294401424440379748 := jump s747 (direct 829023255597501842952229440143365833141 8290232555975018429522294401424440379751 0 (by decide +kernel)) (by decide)
theorem s749 : Prefix 829023255597501842952229440143365833160 8290232555975018429522294401424440379708 := jump s748 (direct 829023255597501842952229440143365833142 8290232555975018429522294401424440379748 17 (by decide +kernel)) (by decide)
theorem s750 : Prefix 829023255597501842952229440143365833163 8290232555975018429522294401424440379703 := jump s749 (direct 829023255597501842952229440143365833160 8290232555975018429522294401424440379708 2 (by decide +kernel)) (by decide)
theorem s751 : Prefix 829023255597501842952229440143365833170 8290232555975018429522294401424440379690 := jump s750 (direct 829023255597501842952229440143365833163 8290232555975018429522294401424440379703 6 (by decide +kernel)) (by decide)
theorem s752 : Prefix 829023255597501842952229440143365833373 8290232555975018429522294401424440379109 := jump s751 (factored 829023255597501842952229440143365833170 8290232555975018429522294401424440379690 202 [379, 240613609804024281595633874447699372371] ⟨p379, p240613609804024281595633874447699372371, trivial⟩ (by decide +kernel)) (by decide)
theorem s753 : Prefix 829023255597501842952229440143365833374 8290232555975018429522294401424440379030 := jump s752 (direct 829023255597501842952229440143365833373 8290232555975018429522294401424440379109 0 (by decide +kernel)) (by decide)
theorem s754 : Prefix 829023255597501842952229440143365833380 8290232555975018429522294401424440378976 := jump s753 (direct 829023255597501842952229440143365833374 8290232555975018429522294401424440379030 5 (by decide +kernel)) (by decide)
theorem s755 : Prefix 829023255597501842952229447656803418688 8290232555975018429522294385645299654348 := jump s754 (factored 829023255597501842952229440143365833380 8290232555975018429522294401424440378976 7513437585307 [8265703139321, 11032643754396479309560644089] ⟨p8265703139321, p11032643754396479309560644089, trivial⟩ (by decide +kernel)) (by decide)
theorem s756 : Prefix 829023255597501842952229447656803418691 8290232555975018429522294385645299654343 := jump s755 (direct 829023255597501842952229447656803418688 8290232555975018429522294385645299654348 2 (by decide +kernel)) (by decide)
theorem s757 : Prefix 829023255597501842952229447656803694886 8290232555975018429522294385645297532590 := jump s756 (factored 829023255597501842952229447656803418691 8290232555975018429522294385645299654343 276194 [1845559, 61425671, 16558449022099, 48580491058559] ⟨p1845559, p61425671, p16558449022099, p48580491058559, trivial⟩ (by decide +kernel)) (by decide)
theorem s758 : Prefix 829023255597501842952229447656803699250 8290232555975018429522294385645297519294 := jump s757 (factored 829023255597501842952229447656803694886 8290232555975018429522294385645297532590 4363 [8933, 1849493, 43071588187, 128149963500220663723] ⟨p8933, p1849493, p43071588187, p128149963500220663723, trivial⟩ (by decide +kernel)) (by decide)
theorem s759 : Prefix 829023255597501842952229447656803699251 8290232555975018429522294385645297519177 := jump s758 (direct 829023255597501842952229447656803699250 8290232555975018429522294385645297519294 0 (by decide +kernel)) (by decide)
theorem s760 : Prefix 829023255597501842952229447656803699298 8290232555975018429522294385645297519084 := jump s759 (direct 829023255597501842952229447656803699251 8290232555975018429522294385645297519177 46 (by decide +kernel)) (by decide)
theorem s761 : Prefix 829023255597501842952229447656803699299 8290232555975018429522294385645297519081 := jump s760 (direct 829023255597501842952229447656803699298 8290232555975018429522294385645297519084 0 (by decide +kernel)) (by decide)
theorem s762 : Prefix 829023255597501842952229447656803699303 8290232555975018429522294385645297519067 := jump s761 (direct 829023255597501842952229447656803699299 8290232555975018429522294385645297519081 3 (by decide +kernel)) (by decide)
theorem s763 : Prefix 829023255597501842952229447656803699305 8290232555975018429522294385645297519063 := jump s762 (direct 829023255597501842952229447656803699303 8290232555975018429522294385645297519067 1 (by decide +kernel)) (by decide)
theorem s764 : Prefix 829023255597501842952229447656803699307 8290232555975018429522294385645297519055 := jump s763 (direct 829023255597501842952229447656803699305 8290232555975018429522294385645297519063 1 (by decide +kernel)) (by decide)
theorem s765 : Prefix 829023255597501842952229447656803699316 8290232555975018429522294385645297519034 := jump s764 (direct 829023255597501842952229447656803699307 8290232555975018429522294385645297519055 8 (by decide +kernel)) (by decide)
theorem s766 : Prefix 829023255597501842952229447656803699600 8290232555975018429522294385645297518252 := jump s765 (factored 829023255597501842952229447656803699316 8290232555975018429522294385645297519034 283 [499, 1289468951, 8314001188859, 17046604354882099] ⟨p499, p1289468951, p8314001188859, p17046604354882099, trivial⟩ (by decide +kernel)) (by decide)
theorem s767 : Prefix 829023255597501842952229447656803699611 8290232555975018429522294385645297518231 := jump s766 (direct 829023255597501842952229447656803699600 8290232555975018429522294385645297518252 10 (by decide +kernel)) (by decide)
theorem s768 : Prefix 829023255597501842952229447656803699614 8290232555975018429522294385645297518226 := jump s767 (direct 829023255597501842952229447656803699611 8290232555975018429522294385645297518231 2 (by decide +kernel)) (by decide)
theorem s769 : Prefix 829023255597501843097115951669079685132 8290232555975018429218032718127244000848 := jump s768 (factored 829023255597501842952229447656803699614 8290232555975018429522294385645297518226 144886504012275985517 [159375163505777531861, 572188012923477680069] ⟨p159375163505777531861, p572188012923477680069, trivial⟩ (by decide +kernel)) (by decide)
theorem s770 : Prefix 829023255597501843097115951669079685135 8290232555975018429218032718127244000843 := jump s769 (direct 829023255597501843097115951669079685132 8290232555975018429218032718127244000848 2 (by decide +kernel)) (by decide)
theorem s771 : Prefix 829023255597501843097115951669079685141 8290232555975018429218032718127244000831 := jump s770 (direct 829023255597501843097115951669079685135 8290232555975018429218032718127244000843 5 (by decide +kernel)) (by decide)
theorem s772 : Prefix 829023255597501843097115951669079687019 8290232555975018429218032718127243995437 := jump s771 (factored 829023255597501843097115951669079685141 8290232555975018429218032718127244000831 1877 [3517, 531637, 63750131, 169071493, 4525018534130447] ⟨p3517, p531637, p63750131, p169071493, p4525018534130447, trivial⟩ (by decide +kernel)) (by decide)
theorem s773 : Prefix 829023255597501843097115951669079687028 8290232555975018429218032718127243995410 := jump s772 (direct 829023255597501843097115951669079687019 8290232555975018429218032718127243995437 8 (by decide +kernel)) (by decide)
theorem s774 : Prefix 829023255597501843097115951669079689168 8290232555975018429218032718127243987618 := jump s773 (factored 829023255597501843097115951669079687028 8290232555975018429218032718127243995410 2139 [5653, 6581, 2451255168336219735196912916272973] ⟨p5653, p6581, p2451255168336219735196912916272973, trivial⟩ (by decide +kernel)) (by decide)
theorem s775 : Prefix 829023255597501843097115951669079689450 8290232555975018429218032718127243985878 := jump s774 (factored 829023255597501843097115951669079689168 8290232555975018429218032718127243987618 281 [1459, 75337, 213253, 214215451, 18161421696839514481] ⟨p1459, p75337, p213253, p214215451, p18161421696839514481, trivial⟩ (by decide +kernel)) (by decide)
theorem s776 : Prefix 829023255597501843097115951669079689453 8290232555975018429218032718127243985845 := jump s775 (direct 829023255597501843097115951669079689450 8290232555975018429218032718127243985878 2 (by decide +kernel)) (by decide)
theorem s777 : Prefix 829023255597501843097115951669079689454 8290232555975018429218032718127243985834 := jump s776 (direct 829023255597501843097115951669079689453 8290232555975018429218032718127243985845 0 (by decide +kernel)) (by decide)
theorem s778 : Prefix 829023255597501843097115951669079689455 8290232555975018429218032718127243985831 := jump s777 (direct 829023255597501843097115951669079689454 8290232555975018429218032718127243985834 0 (by decide +kernel)) (by decide)
theorem s779 : Prefix 829023255597501843097115951669079689483 8290232555975018429218032718127243985751 := jump s778 (direct 829023255597501843097115951669079689455 8290232555975018429218032718127243985831 27 (by decide +kernel)) (by decide)
theorem s780 : Prefix 829023255597501843097115951669079689485 8290232555975018429218032718127243985747 := jump s779 (direct 829023255597501843097115951669079689483 8290232555975018429218032718127243985751 1 (by decide +kernel)) (by decide)
theorem s781 : Prefix 829023255597501843097115951669079689487 8290232555975018429218032718127243985735 := jump s780 (direct 829023255597501843097115951669079689485 8290232555975018429218032718127243985747 1 (by decide +kernel)) (by decide)
theorem s782 : Prefix 829023255597501843097115951669079689488 8290232555975018429218032718127243985732 := jump s781 (direct 829023255597501843097115951669079689487 8290232555975018429218032718127243985735 0 (by decide +kernel)) (by decide)
theorem s783 : Prefix 829023255597501843097115951669079689501 8290232555975018429218032718127243985707 := jump s782 (direct 829023255597501843097115951669079689488 8290232555975018429218032718127243985732 12 (by decide +kernel)) (by decide)
theorem s784 : Prefix 829023255597501843097115951669079689557 8290232555975018429218032718127243985591 := jump s783 (direct 829023255597501843097115951669079689501 8290232555975018429218032718127243985707 55 (by decide +kernel)) (by decide)
theorem s785 : Prefix 829023255597501843097115951669079690966 8290232555975018429218032718127243977326 := jump s784 (factored 829023255597501843097115951669079689557 8290232555975018429218032718127243985591 1408 [6857, 13299191791705585930166470278250435577] ⟨p6857, p13299191791705585930166470278250435577, trivial⟩ (by decide +kernel)) (by decide)
theorem s786 : Prefix 829023255597501843097115951669079690967 8290232555975018429218032718127243977317 := jump s785 (direct 829023255597501843097115951669079690966 8290232555975018429218032718127243977326 0 (by decide +kernel)) (by decide)
theorem s787 : Prefix 829023255597501843097115951669079691805 8290232555975018429218032718127243975377 := jump s786 (factored 829023255597501843097115951669079690967 8290232555975018429218032718127243977317 837 [1103, 1776336977, 62458256988601, 745192833318679] ⟨p1103, p1776336977, p62458256988601, p745192833318679, trivial⟩ (by decide +kernel)) (by decide)
theorem s788 : Prefix 829023255597501843097115951669079691807 8290232555975018429218032718127243975373 := jump s787 (direct 829023255597501843097115951669079691805 8290232555975018429218032718127243975377 1 (by decide +kernel)) (by decide)
theorem s789 : Prefix 829023255597501843097115951669079691808 8290232555975018429218032718127243975362 := jump s788 (direct 829023255597501843097115951669079691807 8290232555975018429218032718127243975373 0 (by decide +kernel)) (by decide)
theorem s790 : Prefix 829023255597501843097115951669079691810 8290232555975018429218032718127243975358 := jump s789 (direct 829023255597501843097115951669079691808 8290232555975018429218032718127243975362 1 (by decide +kernel)) (by decide)
theorem s791 : Prefix 829023255597501843097115951669079692057 8290232555975018429218032718127243974801 := jump s790 (factored 829023255597501843097115951669079691810 8290232555975018429218032718127243975358 246 [311, 1889, 196568256163, 789684596501019888871957] ⟨p311, p1889, p196568256163, p789684596501019888871957, trivial⟩ (by decide +kernel)) (by decide)
theorem s792 : Prefix 829023255597501843097115951669079692059 8290232555975018429218032718127243974797 := jump s791 (direct 829023255597501843097115951669079692057 8290232555975018429218032718127243974801 1 (by decide +kernel)) (by decide)
theorem s793 : Prefix 829023255597501843097115951669079692060 8290232555975018429218032718127243974688 := jump s792 (direct 829023255597501843097115951669079692059 8290232555975018429218032718127243974797 0 (by decide +kernel)) (by decide)
theorem s794 : Prefix 829023255597501843097115951669079692279 8290232555975018429218032718127243609617 := jump s793 (factored 829023255597501843097115951669079692060 8290232555975018429218032718127243974688 218 [364853, 374741, 666976090327839123832733017993] ⟨p364853, p374741, p666976090327839123832733017993, trivial⟩ (by decide +kernel)) (by decide)
theorem s795 : Prefix 829023255597501843097115951669079692281 8290232555975018429218032718127243609613 := jump s794 (direct 829023255597501843097115951669079692279 8290232555975018429218032718127243609617 1 (by decide +kernel)) (by decide)
theorem s796 : Prefix 829023255597501843097115951669079692303 8290232555975018429218032718127243609461 := jump s795 (direct 829023255597501843097115951669079692281 8290232555975018429218032718127243609613 21 (by decide +kernel)) (by decide)
theorem s797 : Prefix 829023255597501843097115951669079692305 8290232555975018429218032718127243609457 := jump s796 (direct 829023255597501843097115951669079692303 8290232555975018429218032718127243609461 1 (by decide +kernel)) (by decide)
theorem s798 : Prefix 829023255597501843097115951669079692309 8290232555975018429218032718127243609447 := jump s797 (direct 829023255597501843097115951669079692305 8290232555975018429218032718127243609457 3 (by decide +kernel)) (by decide)
theorem s799 : Prefix 829023255597501843097115951669079692322 8290232555975018429218032718127243608278 := jump s798 (direct 829023255597501843097115951669079692309 8290232555975018429218032718127243609447 12 (by decide +kernel)) (by decide)
theorem s800 : Prefix 829023255597501843097115951669079692323 8290232555975018429218032718127243608257 := jump s799 (direct 829023255597501843097115951669079692322 8290232555975018429218032718127243608278 0 (by decide +kernel)) (by decide)
theorem s801 : Prefix 829023255597501843097115951669079692810 8290232555975018429218032718127243606884 := jump s800 (factored 829023255597501843097115951669079692323 8290232555975018429218032718127243608257 486 [887, 275911, 1353329, 275336238673713127874084353] ⟨p887, p275911, p1353329, p275336238673713127874084353, trivial⟩ (by decide +kernel)) (by decide)
theorem s802 : Prefix 829023255597501843097115951669079692812 8290232555975018429218032718127243606880 := jump s801 (direct 829023255597501843097115951669079692810 8290232555975018429218032718127243606884 1 (by decide +kernel)) (by decide)
theorem s803 : Prefix 829023255597501843097115951669079692820 8290232555975018429218032718127243606862 := jump s802 (direct 829023255597501843097115951669079692812 8290232555975018429218032718127243606880 7 (by decide +kernel)) (by decide)
theorem s804 : Prefix 829023255597501843097115951669079692821 8290232555975018429218032718127243606859 := jump s803 (direct 829023255597501843097115951669079692820 8290232555975018429218032718127243606862 0 (by decide +kernel)) (by decide)
theorem s805 : Prefix 829023255597501843097115951669079692825 8290232555975018429218032718127243606839 := jump s804 (direct 829023255597501843097115951669079692821 8290232555975018429218032718127243606859 3 (by decide +kernel)) (by decide)
theorem s806 : Prefix 829023255597501843097115951669079692827 8290232555975018429218032718127243606835 := jump s805 (direct 829023255597501843097115951669079692825 8290232555975018429218032718127243606839 1 (by decide +kernel)) (by decide)
theorem s807 : Prefix 829023255597501843097115951669079692834 8290232555975018429218032718127243606822 := jump s806 (direct 829023255597501843097115951669079692827 8290232555975018429218032718127243606835 6 (by decide +kernel)) (by decide)
theorem s808 : Prefix 829023255597501843097115951669079692874 8290232555975018429218032718127243606514 := jump s807 (direct 829023255597501843097115951669079692834 8290232555975018429218032718127243606822 39 (by decide +kernel)) (by decide)
theorem s809 : Prefix 829023255597501843097115951669079692875 8290232555975018429218032718127243606511 := jump s808 (direct 829023255597501843097115951669079692874 8290232555975018429218032718127243606514 0 (by decide +kernel)) (by decide)
theorem s810 : Prefix 829023255597501843097115951669079693005 8290232555975018429218032718127243606065 := jump s809 (factored 829023255597501843097115951669079692875 8290232555975018429218032718127243606511 129 [317, 9533, 137183, 65511007, 3357808870863253377509] ⟨p317, p9533, p137183, p65511007, p3357808870863253377509, trivial⟩ (by decide +kernel)) (by decide)
theorem s811 : Prefix 829023255597501843097115951669079693007 8290232555975018429218032718127243606061 := jump s810 (direct 829023255597501843097115951669079693005 8290232555975018429218032718127243606065 1 (by decide +kernel)) (by decide)
theorem s812 : Prefix 829023255597501843097115951669079693012 8290232555975018429218032718127243606040 := jump s811 (direct 829023255597501843097115951669079693007 8290232555975018429218032718127243606061 4 (by decide +kernel)) (by decide)
theorem s813 : Prefix 829023255597501843097115951669079693013 8290232555975018429218032718127243606037 := jump s812 (direct 829023255597501843097115951669079693012 8290232555975018429218032718127243606040 0 (by decide +kernel)) (by decide)
theorem s814 : Prefix 829023255597501843097115951669079693018 8290232555975018429218032718127243606002 := jump s813 (direct 829023255597501843097115951669079693013 8290232555975018429218032718127243606037 4 (by decide +kernel)) (by decide)
theorem s815 : Prefix 829023255597501843097115951669081709155 8290232555975018429218032718127239363493 := jump s814 (factored 829023255597501843097115951669079693018 8290232555975018429218032718127243606002 2016136 [2226373, 40960143747577428725173853032696333] ⟨p2226373, p40960143747577428725173853032696333, trivial⟩ (by decide +kernel)) (by decide)
theorem s816 : Prefix 9119255811572520272315148669796321072649 91192558115725202723151486697963210726489 := restart s815 p91192558115725202723151486697963210726489
theorem s817 : Prefix 9119255811572520272315148669796321072651 91192558115725202723151486697963210726485 := jump s816 (direct 9119255811572520272315148669796321072649 91192558115725202723151486697963210726489 1 (by decide +kernel)) (by decide)
theorem s818 : Prefix 9119255811572520272315148669796321072745 91192558115725202723151486697963210726241 := jump s817 (direct 9119255811572520272315148669796321072651 91192558115725202723151486697963210726485 93 (by decide +kernel)) (by decide)
theorem s819 : Prefix 9119255811572520272315148669796321072746 91192558115725202723151486697963210726234 := jump s818 (direct 9119255811572520272315148669796321072745 91192558115725202723151486697963210726241 0 (by decide +kernel)) (by decide)
theorem s820 : Prefix 9119255811572520272315148669796323525053 91192558115725202723151486697963181297327 := jump s819 (factored 9119255811572520272315148669796321072746 91192558115725202723151486697963210726234 2452306 [26976601, 37184749082101827059482636588560409] ⟨p26976601, p37184749082101827059482636588560409, trivial⟩ (by decide +kernel)) (by decide)
theorem s821 : Prefix 9119255811572520272315148669796323526638 91192558115725202723151486697963181291512 := jump s820 (factored 9119255811572520272315148669796323525053 91192558115725202723151486697963181297327 1584 [3121, 4231, 54537970236983641, 1392888392345734399] ⟨p3121, p4231, p54537970236983641, p1392888392345734399, trivial⟩ (by decide +kernel)) (by decide)
theorem s822 : Prefix 9119255811572520272315148669796323526645 91192558115725202723151486697963181291495 := jump s821 (direct 9119255811572520272315148669796323526638 91192558115725202723151486697963181291512 6 (by decide +kernel)) (by decide)
theorem s823 : Prefix 9119255811572520272315148669796323526648 91192558115725202723151486697963181291490 := jump s822 (direct 9119255811572520272315148669796323526645 91192558115725202723151486697963181291495 2 (by decide +kernel)) (by decide)
theorem s824 : Prefix 9119255811572520272315148669796323526653 91192558115725202723151486697963181291463 := jump s823 (direct 9119255811572520272315148669796323526648 91192558115725202723151486697963181291490 4 (by decide +kernel)) (by decide)
theorem s825 : Prefix 9119255811572520272315148669796323526654 91192558115725202723151486697963181291460 := jump s824 (direct 9119255811572520272315148669796323526653 91192558115725202723151486697963181291463 0 (by decide +kernel)) (by decide)
theorem s826 : Prefix 9119255811572520272315148669796323526740 91192558115725202723151486697963181291092 := jump s825 (direct 9119255811572520272315148669796323526654 91192558115725202723151486697963181291460 85 (by decide +kernel)) (by decide)
theorem s827 : Prefix 9119255811572520272315148669796323526820 91192558115725202723151486697963181282276 := jump s826 (direct 9119255811572520272315148669796323526740 91192558115725202723151486697963181291092 79 (by decide +kernel)) (by decide)
theorem s828 : Prefix 9119255811572520272315148669796325469821 91192558115725202723151486697963173542435 := jump s827 (factored 9119255811572520272315148669796323526820 91192558115725202723151486697963181282276 1943000 [5796841, 30322729, 5706796823372582476230070921] ⟨p5796841, p30322729, p5706796823372582476230070921, trivial⟩ (by decide +kernel)) (by decide)
theorem s829 : Prefix 9119255811572520272315148669796325469854 91192558115725202723151486697963173542360 := jump s828 (direct 9119255811572520272315148669796325469821 91192558115725202723151486697963173542435 32 (by decide +kernel)) (by decide)
theorem s830 : Prefix 9119255811572520272315148669796325469863 91192558115725202723151486697963173542333 := jump s829 (direct 9119255811572520272315148669796325469854 91192558115725202723151486697963173542360 8 (by decide +kernel)) (by decide)
theorem s831 : Prefix 9119255811572520272315148669796325469872 91192558115725202723151486697963173542314 := jump s830 (direct 9119255811572520272315148669796325469863 91192558115725202723151486697963173542333 8 (by decide +kernel)) (by decide)
theorem s832 : Prefix 9119255811572520272315148669796325469874 91192558115725202723151486697963173542310 := jump s831 (direct 9119255811572520272315148669796325469872 91192558115725202723151486697963173542314 1 (by decide +kernel)) (by decide)
theorem s833 : Prefix 9119255811572520272315148669796325469884 91192558115725202723151486697963173542284 := jump s832 (direct 9119255811572520272315148669796325469874 91192558115725202723151486697963173542310 9 (by decide +kernel)) (by decide)
theorem s834 : Prefix 9119255811572520272315148669796325469886 91192558115725202723151486697963173542280 := jump s833 (direct 9119255811572520272315148669796325469884 91192558115725202723151486697963173542284 1 (by decide +kernel)) (by decide)
theorem s835 : Prefix 9119255811572520272315148669796325469897 91192558115725202723151486697963173542257 := jump s834 (direct 9119255811572520272315148669796325469886 91192558115725202723151486697963173542280 10 (by decide +kernel)) (by decide)
theorem s836 : Prefix 9119255811572520272315148669796325498046 91192558115725202723151486697963173436522 := jump s835 (factored 9119255811572520272315148669796325469897 91192558115725202723151486697963173542257 28148 [77587, 12928946076958475388333952255888164127] ⟨p77587, p12928946076958475388333952255888164127, trivial⟩ (by decide +kernel)) (by decide)
theorem s837 : Prefix 9119255811572520272315148669796325498067 91192558115725202723151486697963173436471 := jump s836 (direct 9119255811572520272315148669796325498046 91192558115725202723151486697963173436522 20 (by decide +kernel)) (by decide)
theorem s838 : Prefix 9119255811572520272315148669796325498101 91192558115725202723151486697963173436289 := jump s837 (direct 9119255811572520272315148669796325498067 91192558115725202723151486697963173436471 33 (by decide +kernel)) (by decide)
theorem s839 : Prefix 9119255811572520272315148669796325498104 91192558115725202723151486697963173436284 := jump s838 (direct 9119255811572520272315148669796325498101 91192558115725202723151486697963173436289 2 (by decide +kernel)) (by decide)
theorem s840 : Prefix 9119255811572520272315148669796325498138 91192558115725202723151486697963173436144 := jump s839 (direct 9119255811572520272315148669796325498104 91192558115725202723151486697963173436284 33 (by decide +kernel)) (by decide)
theorem s841 : Prefix 9119255811572520272315148669796325498140 91192558115725202723151486697963173436140 := jump s840 (direct 9119255811572520272315148669796325498138 91192558115725202723151486697963173436144 1 (by decide +kernel)) (by decide)
theorem s842 : Prefix 9119255811572520272315148669796325498146 91192558115725202723151486697963173436128 := jump s841 (direct 9119255811572520272315148669796325498140 91192558115725202723151486697963173436140 5 (by decide +kernel)) (by decide)
theorem s843 : Prefix 9119255811572520272315148669796325498281 91192558115725202723151486697963173435663 := jump s842 (factored 9119255811572520272315148669796325498146 91192558115725202723151486697963173436128 134 [271, 331, 335689, 238637854706701, 139597728824533141] ⟨p271, p331, p335689, p238637854706701, p139597728824533141, trivial⟩ (by decide +kernel)) (by decide)
theorem s844 : Prefix 9119255811572520272315148669796325498286 91192558115725202723151486697963173435652 := jump s843 (direct 9119255811572520272315148669796325498281 91192558115725202723151486697963173435663 4 (by decide +kernel)) (by decide)
theorem s845 : Prefix 9119255811572520272315148708400081691870 91192558115725202723151486616895277274406 := jump s844 (factored 9119255811572520272315148669796325498286 91192558115725202723151486697963173435652 38603756193583 [42464139967663, 23622711776027133968945462803] ⟨p42464139967663, p23622711776027133968945462803, trivial⟩ (by decide +kernel)) (by decide)
theorem s846 : Prefix 9119255811572520272315148708400081691876 91192558115725202723151486616895277274354 := jump s845 (direct 9119255811572520272315148708400081691870 91192558115725202723151486616895277274406 5 (by decide +kernel)) (by decide)
theorem s847 : Prefix 9119255811572520272315148708400081691878 91192558115725202723151486616895277274350 := jump s846 (direct 9119255811572520272315148708400081691876 91192558115725202723151486616895277274354 1 (by decide +kernel)) (by decide)
theorem s848 : Prefix 9119255811572520272315148708400081691889 91192558115725202723151486616895277274327 := jump s847 (direct 9119255811572520272315148708400081691878 91192558115725202723151486616895277274350 10 (by decide +kernel)) (by decide)
theorem s849 : Prefix 9119255811572520272315148708400081692219 91192558115725202723151486616895277270165 := jump s848 (factored 9119255811572520272315148708400081691889 91192558115725202723151486616895277274327 329 [3833, 69239, 3779744795210047162813499935862887] ⟨p3833, p69239, p3779744795210047162813499935862887, trivial⟩ (by decide +kernel)) (by decide)
theorem s850 : Prefix 9119255811572520272315148708400081692220 91192558115725202723151486616895277270162 := jump s849 (direct 9119255811572520272315148708400081692219 91192558115725202723151486616895277270165 0 (by decide +kernel)) (by decide)
theorem s851 : Prefix 9119255811572520272315148708400081692954 91192558115725202723151486616895277268518 := jump s850 (factored 9119255811572520272315148708400081692220 91192558115725202723151486616895277270162 733 [911, 608441832953, 1809733562998215665017098163] ⟨p911, p608441832953, p1809733562998215665017098163, trivial⟩ (by decide +kernel)) (by decide)
theorem s852 : Prefix 9119255811572520272315148708400081692955 91192558115725202723151486616895277268515 := jump s851 (direct 9119255811572520272315148708400081692954 91192558115725202723151486616895277268518 0 (by decide +kernel)) (by decide)
theorem s853 : Prefix 9119255811572520272315148708400081692959 91192558115725202723151486616895277268453 := jump s852 (direct 9119255811572520272315148708400081692955 91192558115725202723151486616895277268515 3 (by decide +kernel)) (by decide)
theorem s854 : Prefix 9119255811572520272315148708400081692961 91192558115725202723151486616895277268449 := jump s853 (direct 9119255811572520272315148708400081692959 91192558115725202723151486616895277268453 1 (by decide +kernel)) (by decide)
theorem s855 : Prefix 9119255811572520272315148708400081692962 91192558115725202723151486616895277268430 := jump s854 (direct 9119255811572520272315148708400081692961 91192558115725202723151486616895277268449 0 (by decide +kernel)) (by decide)
theorem s856 : Prefix 9119255811572520272315148708400081692968 91192558115725202723151486616895277268412 := jump s855 (direct 9119255811572520272315148708400081692962 91192558115725202723151486616895277268430 5 (by decide +kernel)) (by decide)
theorem s857 : Prefix 9119255811572520272315148708400081692970 91192558115725202723151486616895277268400 := jump s856 (direct 9119255811572520272315148708400081692968 91192558115725202723151486616895277268412 1 (by decide +kernel)) (by decide)
theorem s858 : Prefix 9119255811572520272315148708400081692973 91192558115725202723151486616895277268395 := jump s857 (direct 9119255811572520272315148708400081692970 91192558115725202723151486616895277268400 2 (by decide +kernel)) (by decide)
theorem s859 : Prefix 9119255811572520272315148708400081692975 91192558115725202723151486616895277268387 := jump s858 (direct 9119255811572520272315148708400081692973 91192558115725202723151486616895277268395 1 (by decide +kernel)) (by decide)
theorem s860 : Prefix 9119255811572520272315148708400111810974 91192558115725202723151486616895146251606 := jump s859 (factored 9119255811572520272315148708400081692975 91192558115725202723151486616895277268387 30117998 [100898783, 9941825951190880369237618587064163] ⟨p100898783, p9941825951190880369237618587064163, trivial⟩ (by decide +kernel)) (by decide)
theorem s861 : Prefix 9119255811572520272315148708400111810975 91192558115725202723151486616895146251603 := jump s860 (direct 9119255811572520272315148708400111810974 91192558115725202723151486616895146251606 0 (by decide +kernel)) (by decide)
theorem s862 : Prefix 9119255811572520272315148711537619546934 91192558115725202723151486609025387978346 := jump s861 (factored 9119255811572520272315148708400111810975 91192558115725202723151486616895146251603 3137507735958 [4732250537299, 211974858762554301166042134511] ⟨p4732250537299, p211974858762554301166042134511, trivial⟩ (by decide +kernel)) (by decide)
theorem s863 : Prefix 9119255811572520272315148711537619546943 91192558115725202723151486609025387978321 := jump s862 (direct 9119255811572520272315148711537619546934 91192558115725202723151486609025387978346 8 (by decide +kernel)) (by decide)
theorem s864 : Prefix 9119255811572520272315148711537619546945 91192558115725202723151486609025387978317 := jump s863 (direct 9119255811572520272315148711537619546943 91192558115725202723151486609025387978321 1 (by decide +kernel)) (by decide)
theorem s865 : Prefix 9119255811572520272315148711537619546950 91192558115725202723151486609025387978306 := jump s864 (direct 9119255811572520272315148711537619546945 91192558115725202723151486609025387978317 4 (by decide +kernel)) (by decide)
theorem s866 : Prefix 9119255811572520272315148711537619546982 91192558115725202723151486609025387978166 := jump s865 (direct 9119255811572520272315148711537619546950 91192558115725202723151486609025387978306 31 (by decide +kernel)) (by decide)
theorem s867 : Prefix 9119255811572520272315148711537619546994 91192558115725202723151486609025387978124 := jump s866 (direct 9119255811572520272315148711537619546982 91192558115725202723151486609025387978166 11 (by decide +kernel)) (by decide)
theorem s868 : Prefix 9119255811572520272315148711537619548069 91192558115725202723151486609025387972321 := jump s867 (factored 9119255811572520272315148711537619546994 91192558115725202723151486609025387978124 1074 [4729, 40694363, 5212529370051733457280077226407] ⟨p4729, p40694363, p5212529370051733457280077226407, trivial⟩ (by decide +kernel)) (by decide)
theorem s869 : Prefix 9119255811572520272315148711537619548070 91192558115725202723151486609025387972314 := jump s868 (direct 9119255811572520272315148711537619548069 91192558115725202723151486609025387972321 0 (by decide +kernel)) (by decide)
theorem s870 : Prefix 9119255811572520272315148711537619548076 91192558115725202723151486609025387972262 := jump s869 (direct 9119255811572520272315148711537619548070 91192558115725202723151486609025387972314 5 (by decide +kernel)) (by decide)
theorem s871 : Prefix 9119255811572520272315148711537619548079 91192558115725202723151486609025387972257 := jump s870 (direct 9119255811572520272315148711537619548076 91192558115725202723151486609025387972262 2 (by decide +kernel)) (by decide)
theorem s872 : Prefix 9119255811572520272315148715191502937173 91192558115725202723151486601602238894967 := jump s871 (factored 9119255811572520272315148711537619548079 91192558115725202723151486609025387972257 3653883389093 [3769265688197, 266130918394561694009970702677] ⟨p3769265688197, p266130918394561694009970702677, trivial⟩ (by decide +kernel)) (by decide)
theorem s873 : Prefix 9119255811572520272315148715191502937176 91192558115725202723151486601602238894962 := jump s872 (direct 9119255811572520272315148715191502937173 91192558115725202723151486601602238894967 2 (by decide +kernel)) (by decide)
theorem s874 : Prefix 9119255811572520272316921922386308365113 91192558115725202723147546080023472335459 := jump s873 (factored 9119255811572520272315148715191502937176 91192558115725202723151486601602238894962 1773207194805427936 [2167314383961131567, 462839238597037367279267] ⟨p2167314383961131567, p462839238597037367279267, trivial⟩ (by decide +kernel)) (by decide)
theorem s875 : Prefix 9119255811572520272316921922386308365114 91192558115725202723147546080023472335456 := jump s874 (direct 9119255811572520272316921922386308365113 91192558115725202723147546080023472335459 0 (by decide +kernel)) (by decide)
theorem s876 : Prefix 9119255811572520272316921922386308365135 91192558115725202723147546080023472335407 := jump s875 (direct 9119255811572520272316921922386308365114 91192558115725202723147546080023472335456 20 (by decide +kernel)) (by decide)
theorem s877 : Prefix 9119255811572520272316921922386308365138 91192558115725202723147546080023472335402 := jump s876 (direct 9119255811572520272316921922386308365135 91192558115725202723147546080023472335407 2 (by decide +kernel)) (by decide)
theorem s878 : Prefix 9119255811572520272316921922386308365139 91192558115725202723147546080023472335389 := jump s877 (direct 9119255811572520272316921922386308365138 91192558115725202723147546080023472335402 0 (by decide +kernel)) (by decide)
theorem s879 : Prefix 9119255811572520272316921922386308498061 91192558115725202723147546080023073448491 := jump s878 (factored 9119255811572520272316921922386308365139 91192558115725202723147546080023472335389 132921 [1557551, 398753977, 1615119945049437371042959007] ⟨p1557551, p398753977, p1615119945049437371042959007, trivial⟩ (by decide +kernel)) (by decide)
theorem s880 : Prefix 9119255811572520272316940547886975263726 91192558115725202723147356532457193042558 := jump s879 (factored 9119255811572520272316921922386308498061 91192558115725202723147546080023073448491 18625500666765664 [170922065213640269, 5868862735885807466320541] ⟨p170922065213640269, p5868862735885807466320541, trivial⟩ (by decide +kernel)) (by decide)
theorem s881 : Prefix 9119255811572520272316940547886975263728 91192558115725202723147356532457193042554 := jump s880 (direct 9119255811572520272316940547886975263726 91192558115725202723147356532457193042558 1 (by decide +kernel)) (by decide)
theorem s882 : Prefix 9119255811572520272316940547886975263746 91192558115725202723147356532457193042508 := jump s881 (direct 9119255811572520272316940547886975263728 91192558115725202723147356532457193042554 17 (by decide +kernel)) (by decide)
theorem s883 : Prefix 9119255811572520272316940547886975263749 91192558115725202723147356532457193042503 := jump s882 (direct 9119255811572520272316940547886975263746 91192558115725202723147356532457193042508 2 (by decide +kernel)) (by decide)
theorem s884 : Prefix 9119255811572520272316940547886975263912 91192558115725202723147356532457193041850 := jump s883 (factored 9119255811572520272316940547886975263749 91192558115725202723147356532457193042503 162 [491, 4502028931, 9313539365147, 48724518446288467] ⟨p491, p4502028931, p9313539365147, p48724518446288467, trivial⟩ (by decide +kernel)) (by decide)
theorem s885 : Prefix 9119255811572520272316940547886975263914 91192558115725202723147356532457193041846 := jump s884 (direct 9119255811572520272316940547886975263912 91192558115725202723147356532457193041850 1 (by decide +kernel)) (by decide)
theorem s886 : Prefix 9119255811572520272316940547886975263920 91192558115725202723147356532457193041812 := jump s885 (direct 9119255811572520272316940547886975263914 91192558115725202723147356532457193041846 5 (by decide +kernel)) (by decide)
theorem s887 : Prefix 9119255811572520272316940547886975263923 91192558115725202723147356532457193041807 := jump s886 (direct 9119255811572520272316940547886975263920 91192558115725202723147356532457193041812 2 (by decide +kernel)) (by decide)
theorem s888 : Prefix 9119255811572520272316940547886975263931 91192558115725202723147356532457193041789 := jump s887 (direct 9119255811572520272316940547886975263923 91192558115725202723147356532457193041807 7 (by decide +kernel)) (by decide)
theorem s889 : Prefix 9119255811572520272316940547886975263932 91192558115725202723147356532457193041780 := jump s888 (direct 9119255811572520272316940547886975263931 91192558115725202723147356532457193041789 0 (by decide +kernel)) (by decide)
theorem s890 : Prefix 9119255811572520272316940547886975286964 91192558115725202723147356532457192990356 := jump s889 (factored 9119255811572520272316940547886975263932 91192558115725202723147356532457193041780 23031 [28393, 1329499945634317, 26573727512922113491909] ⟨p28393, p1329499945634317, p26573727512922113491909, trivial⟩ (by decide +kernel)) (by decide)
theorem s891 : Prefix 9119255811572520272316940547886975286966 91192558115725202723147356532457192990336 := jump s890 (direct 9119255811572520272316940547886975286964 91192558115725202723147356532457192990356 1 (by decide +kernel)) (by decide)
theorem s892 : Prefix 9119255811572520272316940547886980136894 91192558115725202723147356532457161916766 := jump s891 (factored 9119255811572520272316940547886975286966 91192558115725202723147356532457192990336 4849927 [26223643, 1831401765821, 20886969437326138086443] ⟨p26223643, p1831401765821, p20886969437326138086443, trivial⟩ (by decide +kernel)) (by decide)
theorem s893 : Prefix 9119255811572520272316940547886980136924 91192558115725202723147356532457161916706 := jump s892 (direct 9119255811572520272316940547886980136894 91192558115725202723147356532457161916766 29 (by decide +kernel)) (by decide)
theorem s894 : Prefix 9119255811572520272316940547886980137325 91192558115725202723147356532457161915729 := jump s893 (factored 9119255811572520272316940547886980136924 91192558115725202723147356532457161916706 400 [577, 16611534661, 104656574043926394519263288497] ⟨p577, p16611534661, p104656574043926394519263288497, trivial⟩ (by decide +kernel)) (by decide)
theorem s895 : Prefix 9119255811572520272316940547886980137329 91192558115725202723147356532457161915677 := jump s894 (direct 9119255811572520272316940547886980137325 91192558115725202723147356532457161915729 3 (by decide +kernel)) (by decide)
theorem s896 : Prefix 9119255811572520272316940547886980149234 91192558115725202723147356532457161772662 := jump s895 (factored 9119255811572520272316940547886980137329 91192558115725202723147356532457161915677 11904 [131111, 7650907546071475543277398317482449379] ⟨p131111, p7650907546071475543277398317482449379, trivial⟩ (by decide +kernel)) (by decide)
theorem s897 : Prefix 9119255811572520272316940547886980149237 91192558115725202723147356532457161772657 := jump s896 (direct 9119255811572520272316940547886980149234 91192558115725202723147356532457161772662 2 (by decide +kernel)) (by decide)
theorem s898 : Prefix 9119255811572520272316940547886980149339 91192558115725202723147356532457161772317 := jump s897 (direct 9119255811572520272316940547886980149237 91192558115725202723147356532457161772657 101 (by decide +kernel)) (by decide)
theorem s899 : Prefix 9119255811572520272316940547886980149342 91192558115725202723147356532457161772312 := jump s898 (direct 9119255811572520272316940547886980149339 91192558115725202723147356532457161772317 2 (by decide +kernel)) (by decide)
theorem s900 : Prefix 9119255811572520272316940547886980149358 91192558115725202723147356532457161772280 := jump s899 (direct 9119255811572520272316940547886980149342 91192558115725202723147356532457161772312 15 (by decide +kernel)) (by decide)
theorem s901 : Prefix 9119255811572520272316940547886980149360 91192558115725202723147356532457161772276 := jump s900 (direct 9119255811572520272316940547886980149358 91192558115725202723147356532457161772280 1 (by decide +kernel)) (by decide)
theorem s902 : Prefix 9119255811572520272316940547886980149361 91192558115725202723147356532457161772265 := jump s901 (direct 9119255811572520272316940547886980149360 91192558115725202723147356532457161772276 0 (by decide +kernel)) (by decide)
theorem s903 : Prefix 9119255811572520272316940547886980149363 91192558115725202723147356532457161772261 := jump s902 (direct 9119255811572520272316940547886980149361 91192558115725202723147356532457161772265 1 (by decide +kernel)) (by decide)
theorem s904 : Prefix 9119255811572520272316940547886980155724 91192558115725202723147356532457161752808 := jump s903 (factored 9119255811572520272316940547886980149363 91192558115725202723147356532457161772261 6360 [13093, 3065384888441, 24993547557200798566560173] ⟨p13093, p3065384888441, p24993547557200798566560173, trivial⟩ (by decide +kernel)) (by decide)
theorem s905 : Prefix 9119255811572520272316940547886980155725 91192558115725202723147356532457161752801 := jump s904 (direct 9119255811572520272316940547886980155724 91192558115725202723147356532457161752808 0 (by decide +kernel)) (by decide)
theorem s906 : Prefix 9119255811572520272316940547886980158895 91192558115725202723147356532457161743315 := jump s905 (factored 9119255811572520272316940547886980155725 91192558115725202723147356532457161752801 3169 [6317, 15581, 27389136210101, 372106745984683330697] ⟨p6317, p15581, p27389136210101, p372106745984683330697, trivial⟩ (by decide +kernel)) (by decide)
theorem s907 : Prefix 9119255811572520272316940547886980158897 91192558115725202723147356532457161743311 := jump s906 (direct 9119255811572520272316940547886980158895 91192558115725202723147356532457161743315 1 (by decide +kernel)) (by decide)
theorem s908 : Prefix 9119255811572520272316940547887214969099 91192558115725202723147356532452855469503 := jump s907 (factored 9119255811572520272316940547886980158897 91192558115725202723147356532457161743311 234810201 [4071463607, 246377773719586444029006635992127] ⟨p4071463607, p246377773719586444029006635992127, trivial⟩ (by decide +kernel)) (by decide)
theorem s909 : Prefix 9119255811572520272316940547887214969101 91192558115725202723147356532452855469499 := jump s908 (direct 9119255811572520272316940547887214969099 91192558115725202723147356532452855469503 1 (by decide +kernel)) (by decide)
theorem s910 : Prefix 9119255811572520272316940547887214988816 91192558115725202723147356532452855324116 := jump s909 (factored 9119255811572520272316940547887214969101 91192558115725202723147356532452855469499 19714 [125669, 7982224249997829456386562881883365861] ⟨p125669, p7982224249997829456386562881883365861, trivial⟩ (by decide +kernel)) (by decide)
theorem s911 : Prefix 9119255811572520272316940547887214988817 91192558115725202723147356532452855324113 := jump s910 (direct 9119255811572520272316940547887214988816 91192558115725202723147356532452855324116 0 (by decide +kernel)) (by decide)
theorem s912 : Prefix 9119255811572520272316940547887214988823 91192558115725202723147356532452855324097 := jump s911 (direct 9119255811572520272316940547887214988817 91192558115725202723147356532452855324113 5 (by decide +kernel)) (by decide)
theorem s913 : Prefix 9119255811572520272316940547887214988826 91192558115725202723147356532452855324092 := jump s912 (direct 9119255811572520272316940547887214988823 91192558115725202723147356532452855324097 2 (by decide +kernel)) (by decide)
theorem s914 : Prefix 9119255811572520272316940547887214988853 91192558115725202723147356532452855324037 := jump s913 (direct 9119255811572520272316940547887214988826 91192558115725202723147356532452855324092 26 (by decide +kernel)) (by decide)
theorem s915 : Prefix 9119255811572520272316940547887214988856 91192558115725202723147356532452855324032 := jump s914 (direct 9119255811572520272316940547887214988853 91192558115725202723147356532452855324037 2 (by decide +kernel)) (by decide)
theorem s916 : Prefix 9119255811572520272316940547887214988868 91192558115725202723147356532452855323024 := jump s915 (direct 9119255811572520272316940547887214988856 91192558115725202723147356532452855324032 11 (by decide +kernel)) (by decide)
theorem s917 : Prefix 9119255811572520272316940547887215003667 91192558115725202723147356532452855292267 := jump s916 (factored 9119255811572520272316940547887214988868 91192558115725202723147356532452855323024 14798 [15959, 50066711, 1255444003137546104650681153921] ⟨p15959, p50066711, p1255444003137546104650681153921, trivial⟩ (by decide +kernel)) (by decide)
theorem s918 : Prefix 9119255811572520272316940547887215003670 91192558115725202723147356532452855292262 := jump s917 (direct 9119255811572520272316940547887215003667 91192558115725202723147356532452855292267 2 (by decide +kernel)) (by decide)
theorem s919 : Prefix 9119255811572520272316940547887215004147 91192558115725202723147356532452855289075 := jump s918 (factored 9119255811572520272316940547887215003670 91192558115725202723147356532452855292262 476 [2711, 909691, 497245088642023, 818009158160600723] ⟨p2711, p909691, p497245088642023, p818009158160600723, trivial⟩ (by decide +kernel)) (by decide)
theorem s920 : Prefix 9119255811572520272316940547887215004150 91192558115725202723147356532452855289010 := jump s919 (direct 9119255811572520272316940547887215004147 91192558115725202723147356532452855289075 2 (by decide +kernel)) (by decide)
theorem s921 : Prefix 9119255811572520272316940547887215004867 91192558115725202723147356532452855286631 := jump s920 (factored 9119255811572520272316940547887215004150 91192558115725202723147356532452855289010 716 [1663, 129900107, 151545181, 30641371125984474858329] ⟨p1663, p129900107, p151545181, p30641371125984474858329, trivial⟩ (by decide +kernel)) (by decide)
theorem s922 : Prefix 9119255811572520272316940547887215004939 91192558115725202723147356532452855286463 := jump s921 (direct 9119255811572520272316940547887215004867 91192558115725202723147356532452855286631 71 (by decide +kernel)) (by decide)
theorem s923 : Prefix 9119255811572520272316940547887215004941 91192558115725202723147356532452855286455 := jump s922 (direct 9119255811572520272316940547887215004939 91192558115725202723147356532452855286463 1 (by decide +kernel)) (by decide)
theorem s924 : Prefix 9119255811572520272316940547887215004946 91192558115725202723147356532452855286380 := jump s923 (direct 9119255811572520272316940547887215004941 91192558115725202723147356532452855286455 4 (by decide +kernel)) (by decide)
theorem s925 : Prefix 9119255811572520272316940547887215004948 91192558115725202723147356532452855286376 := jump s924 (direct 9119255811572520272316940547887215004946 91192558115725202723147356532452855286380 1 (by decide +kernel)) (by decide)
theorem s926 : Prefix 9119255811572520272316940547887215004954 91192558115725202723147356532452855286348 := jump s925 (direct 9119255811572520272316940547887215004948 91192558115725202723147356532452855286376 5 (by decide +kernel)) (by decide)
theorem s927 : Prefix 9119255811572520272316940547887215004957 91192558115725202723147356532452855286343 := jump s926 (direct 9119255811572520272316940547887215004954 91192558115725202723147356532452855286348 2 (by decide +kernel)) (by decide)
theorem s928 : Prefix 9119255811572520272316940547887215005065 91192558115725202723147356532452855286055 := jump s927 (direct 9119255811572520272316940547887215004957 91192558115725202723147356532452855286343 107 (by decide +kernel)) (by decide)
theorem s929 : Prefix 9119255811572520272316940547887215005078 91192558115725202723147356532452855286030 := jump s928 (direct 9119255811572520272316940547887215005065 91192558115725202723147356532452855286055 12 (by decide +kernel)) (by decide)
theorem s930 : Prefix 9119255811572520272316940547887215005081 91192558115725202723147356532452855286021 := jump s929 (direct 9119255811572520272316940547887215005078 91192558115725202723147356532452855286030 2 (by decide +kernel)) (by decide)
theorem s931 : Prefix 9119255811572520272316940547887219074472 91192558115725202723147356532452825303400 := jump s930 (factored 9119255811572520272316940547887215005081 91192558115725202723147356532452855286021 4069390 [25913231, 69785228983, 554711295446472722506973] ⟨p25913231, p69785228983, p554711295446472722506973, trivial⟩ (by decide +kernel)) (by decide)
theorem s932 : Prefix 9119255811572520272316940547887219074475 91192558115725202723147356532452825303395 := jump s931 (direct 9119255811572520272316940547887219074472 91192558115725202723147356532452825303400 2 (by decide +kernel)) (by decide)
theorem s933 : Prefix 9119255811572520272316940547887219074477 91192558115725202723147356532452825303363 := jump s932 (direct 9119255811572520272316940547887219074475 91192558115725202723147356532452825303395 1 (by decide +kernel)) (by decide)
theorem s934 : Prefix 9119255811572520272316940547887219080702 91192558115725202723147356532452825286340 := jump s933 (factored 9119255811572520272316940547887219074477 91192558115725202723147356532452825303363 6224 [10799, 92889910109545071761704136568515644391] ⟨p10799, p92889910109545071761704136568515644391, trivial⟩ (by decide +kernel)) (by decide)
theorem s935 : Prefix 9119255811572520272316940547887219080703 91192558115725202723147356532452825286337 := jump s934 (direct 9119255811572520272316940547887219080702 91192558115725202723147356532452825286340 0 (by decide +kernel)) (by decide)
theorem s936 : Prefix 9119255811572520272316940547887219080708 91192558115725202723147356532452825286320 := jump s935 (direct 9119255811572520272316940547887219080703 91192558115725202723147356532452825286337 4 (by decide +kernel)) (by decide)
theorem s937 : Prefix 9119255811572520272316940547887219080712 91192558115725202723147356532452825286310 := jump s936 (direct 9119255811572520272316940547887219080708 91192558115725202723147356532452825286320 3 (by decide +kernel)) (by decide)
theorem s938 : Prefix 9119255811572520272316940547887219081330 91192558115725202723147356532452825285002 := jump s937 (factored 9119255811572520272316940547887219080712 91192558115725202723147356532452825286310 617 [691, 10687, 12838127, 10580752591002609487449742631] ⟨p691, p10687, p12838127, p10580752591002609487449742631, trivial⟩ (by decide +kernel)) (by decide)
theorem s939 : Prefix 9119255811572520272316940547887219081332 91192558115725202723147356532452825284984 := jump s938 (direct 9119255811572520272316940547887219081330 91192558115725202723147356532452825285002 1 (by decide +kernel)) (by decide)
theorem s940 : Prefix 9119255811572520272316940547887219081333 91192558115725202723147356532452825284981 := jump s939 (direct 9119255811572520272316940547887219081332 91192558115725202723147356532452825284984 0 (by decide +kernel)) (by decide)
theorem s941 : Prefix 9119255811572520272316940547887219081335 91192558115725202723147356532452825284973 := jump s940 (direct 9119255811572520272316940547887219081333 91192558115725202723147356532452825284981 1 (by decide +kernel)) (by decide)
theorem s942 : Prefix 9119255811572520272316940547887219081343 91192558115725202723147356532452825284947 := jump s941 (direct 9119255811572520272316940547887219081335 91192558115725202723147356532452825284973 7 (by decide +kernel)) (by decide)
theorem s943 : Prefix 9119255811572520272316940547887219086748 91192558115725202723147356532452825264284 := jump s942 (factored 9119255811572520272316940547887219081343 91192558115725202723147356532452825284947 5404 [15259, 65739441593353249226990167822491673351] ⟨p15259, p65739441593353249226990167822491673351, trivial⟩ (by decide +kernel)) (by decide)
theorem s944 : Prefix 9119255811572520272316940547887219086755 91192558115725202723147356532452825264261 := jump s943 (direct 9119255811572520272316940547887219086748 91192558115725202723147356532452825264284 6 (by decide +kernel)) (by decide)
theorem s945 : Prefix 9119255811572520272316940547887219086756 91192558115725202723147356532452825264232 := jump s944 (direct 9119255811572520272316940547887219086755 91192558115725202723147356532452825264261 0 (by decide +kernel)) (by decide)
theorem s946 : Prefix 100311813927297722995464297080340044350989 1003118139272977229954642970803400443509889 := restart s945 p1003118139272977229954642970803400443509889
theorem s947 : Prefix 100311813927297722995464297080340044351011 1003118139272977229954642970803400443509627 := jump s946 (direct 100311813927297722995464297080340044350989 1003118139272977229954642970803400443509889 21 (by decide +kernel)) (by decide)
theorem s948 : Prefix 100311813927297722995464297080340044351188 1003118139272977229954642970803400443508844 := jump s947 (factored 100311813927297722995464297080340044351011 1003118139272977229954642970803400443509627 176 [607, 242353637, 1174575361, 32176161293, 1984684233227] ⟨p607, p242353637, p1174575361, p32176161293, p1984684233227, trivial⟩ (by decide +kernel)) (by decide)
theorem s949 : Prefix 1103429953200274952950107267883740487860033 11034299532002749529501072678837404878600329 := restart s948 p11034299532002749529501072678837404878600329
theorem s950 : Prefix 1103429953200274952950107267883740487860039 11034299532002749529501072678837404878600311 := jump s949 (direct 1103429953200274952950107267883740487860033 11034299532002749529501072678837404878600329 5 (by decide +kernel)) (by decide)
theorem s951 : Prefix 1103429953200274952950107267883740487860042 11034299532002749529501072678837404878600298 := jump s950 (direct 1103429953200274952950107267883740487860039 11034299532002749529501072678837404878600311 2 (by decide +kernel)) (by decide)
theorem s952 : Prefix 1103429953200274952950107267883740488041331 11034299532002749529501072678837404876424711 := jump s951 (factored 1103429953200274952950107267883740487860042 11034299532002749529501072678837404878600298 181288 [1994299, 21832164797, 2787727900901037812967825503] ⟨p1994299, p21832164797, p2787727900901037812967825503, trivial⟩ (by decide +kernel)) (by decide)
theorem s953 : Prefix 1103429953200274952950107267883740488046540 11034299532002749529501072678837404876400772 := jump s952 (factored 1103429953200274952950107267883740488041331 11034299532002749529501072678837404876424711 5208 [18731, 46727, 53047, 2614253891645144988929940417511] ⟨p18731, p46727, p53047, p2614253891645144988929940417511, trivial⟩ (by decide +kernel)) (by decide)
theorem s954 : Prefix 1103429953200274952950107267883740488046541 11034299532002749529501072678837404876400769 := jump s953 (direct 1103429953200274952950107267883740488046540 11034299532002749529501072678837404876400772 0 (by decide +kernel)) (by decide)
theorem s955 : Prefix 1103429953200274952950107267883740488667623 11034299532002749529501072678837404875138715 := jump s954 (factored 1103429953200274952950107267883740488046541 11034299532002749529501072678837404876400769 621081 [640973, 189364130551568076696696739905130877033] ⟨p640973, p189364130551568076696696739905130877033, trivial⟩ (by decide +kernel)) (by decide)
theorem s956 : Prefix 1103429953200274952950107267883740488667625 11034299532002749529501072678837404875138711 := jump s955 (direct 1103429953200274952950107267883740488667623 11034299532002749529501072678837404875138715 1 (by decide +kernel)) (by decide)
theorem s957 : Prefix 1103429953200274952950107267883740488667629 11034299532002749529501072678837404875138697 := jump s956 (direct 1103429953200274952950107267883740488667625 11034299532002749529501072678837404875138711 3 (by decide +kernel)) (by decide)
theorem s958 : Prefix 1103429953200274952950107267883740488667631 11034299532002749529501072678837404875138693 := jump s957 (direct 1103429953200274952950107267883740488667629 11034299532002749529501072678837404875138697 1 (by decide +kernel)) (by decide)
theorem s959 : Prefix 1103429953200274952950107267883740488667719 11034299532002749529501072678837404875138517 := jump s958 (direct 1103429953200274952950107267883740488667631 11034299532002749529501072678837404875138693 87 (by decide +kernel)) (by decide)
theorem s960 : Prefix 1103429953200274952950107267883740488667721 11034299532002749529501072678837404875138513 := jump s959 (direct 1103429953200274952950107267883740488667719 11034299532002749529501072678837404875138517 1 (by decide +kernel)) (by decide)
theorem s961 : Prefix 1103429953200274952950107267883740488667738 11034299532002749529501072678837404875138436 := jump s960 (direct 1103429953200274952950107267883740488667721 11034299532002749529501072678837404875138513 16 (by decide +kernel)) (by decide)
theorem s962 : Prefix 1103429953200274952950107267883740488667781 11034299532002749529501072678837404875138287 := jump s961 (direct 1103429953200274952950107267883740488667738 11034299532002749529501072678837404875138436 42 (by decide +kernel)) (by decide)
theorem s963 : Prefix 1103429953200274952950107267883740488667784 11034299532002749529501072678837404875138282 := jump s962 (direct 1103429953200274952950107267883740488667781 11034299532002749529501072678837404875138287 2 (by decide +kernel)) (by decide)
theorem s964 : Prefix 1103429953200274952950107267883740488667854 11034299532002749529501072678837404875138110 := jump s963 (direct 1103429953200274952950107267883740488667784 11034299532002749529501072678837404875138282 69 (by decide +kernel)) (by decide)
theorem s965 : Prefix 1103429953200274952950107267883740488668201 11034299532002749529501072678837404875136715 := jump s964 (factored 1103429953200274952950107267883740488667854 11034299532002749529501072678837404875138110 346 [1049, 134371, 861105606144703947518748491442172931] ⟨p1049, p134371, p861105606144703947518748491442172931, trivial⟩ (by decide +kernel)) (by decide)
theorem s966 : Prefix 1103429953200274952950107267883740488668204 11034299532002749529501072678837404875136704 := jump s965 (direct 1103429953200274952950107267883740488668201 11034299532002749529501072678837404875136715 2 (by decide +kernel)) (by decide)
theorem s967 : Prefix 1103429953200274952950107267883740488668446 11034299532002749529501072678837404875135624 := jump s966 (factored 1103429953200274952950107267883740488668204 11034299532002749529501072678837404875136704 241 [839, 29942886808513079, 4831498229158221935616769] ⟨p839, p29942886808513079, p4831498229158221935616769, trivial⟩ (by decide +kernel)) (by decide)
theorem s968 : Prefix 1103429953200274952950107267883740488668447 11034299532002749529501072678837404875135615 := jump s967 (direct 1103429953200274952950107267883740488668446 11034299532002749529501072678837404875135624 0 (by decide +kernel)) (by decide)
theorem s969 : Prefix 1103429953200274952950107267883740488668452 11034299532002749529501072678837404875135604 := jump s968 (direct 1103429953200274952950107267883740488668447 11034299532002749529501072678837404875135615 4 (by decide +kernel)) (by decide)
theorem s970 : Prefix 1103429953200274952950107267883740488914055 11034299532002749529501072678837404874270413 := jump s969 (factored 1103429953200274952950107267883740488668452 11034299532002749529501072678837404875135604 245602 [619589, 82319111689, 2379759559177378850301142589] ⟨p619589, p82319111689, p2379759559177378850301142589, trivial⟩ (by decide +kernel)) (by decide)
theorem s971 : Prefix 1103429953200274952950107267883740488914057 11034299532002749529501072678837404874270409 := jump s970 (direct 1103429953200274952950107267883740488914055 11034299532002749529501072678837404874270413 1 (by decide +kernel)) (by decide)
theorem s972 : Prefix 1103429953200274952950107267883740488914064 11034299532002749529501072678837404874270356 := jump s971 (direct 1103429953200274952950107267883740488914057 11034299532002749529501072678837404874270409 6 (by decide +kernel)) (by decide)
theorem s973 : Prefix 1103429953200274952950107267883740488914066 11034299532002749529501072678837404874270346 := jump s972 (direct 1103429953200274952950107267883740488914064 11034299532002749529501072678837404874270356 1 (by decide +kernel)) (by decide)
theorem s974 : Prefix 1103429953200274952950107267883740488914124 11034299532002749529501072678837404874270218 := jump s973 (direct 1103429953200274952950107267883740488914066 11034299532002749529501072678837404874270346 57 (by decide +kernel)) (by decide)
theorem s975 : Prefix 1103429953200274952950107267883740488914126 11034299532002749529501072678837404874270214 := jump s974 (direct 1103429953200274952950107267883740488914124 11034299532002749529501072678837404874270218 1 (by decide +kernel)) (by decide)
theorem s976 : Prefix 1103429953200274952950107267883740488914132 11034299532002749529501072678837404874270186 := jump s975 (direct 1103429953200274952950107267883740488914126 11034299532002749529501072678837404874270214 5 (by decide +kernel)) (by decide)
theorem s977 : Prefix 1103429953200274952950107267883740488914135 11034299532002749529501072678837404874270181 := jump s976 (direct 1103429953200274952950107267883740488914132 11034299532002749529501072678837404874270186 2 (by decide +kernel)) (by decide)
theorem s978 : Prefix 1103429953200274952950107267883740488914232 11034299532002749529501072678837404874269988 := jump s977 (direct 1103429953200274952950107267883740488914135 11034299532002749529501072678837404874270181 96 (by decide +kernel)) (by decide)
theorem s979 : Prefix 1103429953200274952950107267883740488914238 11034299532002749529501072678837404874269972 := jump s978 (direct 1103429953200274952950107267883740488914232 11034299532002749529501072678837404874269988 5 (by decide +kernel)) (by decide)
theorem s980 : Prefix 1103429953200274952950107267883740488914240 11034299532002749529501072678837404874269968 := jump s979 (direct 1103429953200274952950107267883740488914238 11034299532002749529501072678837404874269972 1 (by decide +kernel)) (by decide)
theorem s981 : Prefix 1103429953200274952950107267883740488914251 11034299532002749529501072678837404874269435 := jump s980 (direct 1103429953200274952950107267883740488914240 11034299532002749529501072678837404874269968 10 (by decide +kernel)) (by decide)
theorem s982 : Prefix 1103429953200274952950107267883740488914261 11034299532002749529501072678837404874269413 := jump s981 (direct 1103429953200274952950107267883740488914251 11034299532002749529501072678837404874269435 9 (by decide +kernel)) (by decide)
theorem s983 : Prefix 1103429953200274952950107267916887979378880 11034299532002749529501072678713101781308794 := jump s982 (factored 1103429953200274952950107267883740488914261 11034299532002749529501072678837404874269413 33147490464618 [91155602496001, 1331539604023297105638690332749] ⟨p91155602496001, p1331539604023297105638690332749, trivial⟩ (by decide +kernel)) (by decide)
theorem s984 : Prefix 1103429953200274952950107267916887979378965 11034299532002749529501072678713101781308511 := jump s983 (direct 1103429953200274952950107267916887979378880 11034299532002749529501072678713101781308794 84 (by decide +kernel)) (by decide)
theorem s985 : Prefix 1103429953200274952950107267916887979378980 11034299532002749529501072678713101781308430 := jump s984 (direct 1103429953200274952950107267916887979378965 11034299532002749529501072678713101781308511 14 (by decide +kernel)) (by decide)
theorem s986 : Prefix 1103429953200274952950107267916895426442422 11034299532002749529501072678713084998592108 := jump s985 (factored 1103429953200274952950107267916887979378980 11034299532002749529501072678713101781308430 7447063441 [9335652881, 13001478996617188473260223766271789] ⟨p9335652881, p13001478996617188473260223766271789, trivial⟩ (by decide +kernel)) (by decide)
theorem s987 : Prefix 1103429953200274952950107267916895426442424 11034299532002749529501072678713084998592104 := jump s986 (direct 1103429953200274952950107267916895426442422 11034299532002749529501072678713084998592108 1 (by decide +kernel)) (by decide)
theorem s988 : Prefix 1103429953200274952950107267916895426442431 11034299532002749529501072678713084998592049 := jump s987 (direct 1103429953200274952950107267916895426442424 11034299532002749529501072678713084998592104 6 (by decide +kernel)) (by decide)
theorem s989 : Prefix 1103429953200274952950107267916895426442730 11034299532002749529501072678713084998591132 := jump s988 (factored 1103429953200274952950107267916895426442431 11034299532002749529501072678713084998592049 298 [619, 144967, 2789120431, 532614898969, 910535904358747] ⟨p619, p144967, p2789120431, p532614898969, p910535904358747, trivial⟩ (by decide +kernel)) (by decide)
theorem s990 : Prefix 1103429953200274952950107267916895426442734 11034299532002749529501072678713084998591076 := jump s989 (direct 1103429953200274952950107267916895426442730 11034299532002749529501072678713084998591132 3 (by decide +kernel)) (by decide)
theorem s991 : Prefix 1103429953200274952950107267916895426442736 11034299532002749529501072678713084998591066 := jump s990 (direct 1103429953200274952950107267916895426442734 11034299532002749529501072678713084998591076 1 (by decide +kernel)) (by decide)
theorem s992 : Prefix 1103429953200274952950107267916895426442742 11034299532002749529501072678713084998591050 := jump s991 (direct 1103429953200274952950107267916895426442736 11034299532002749529501072678713084998591066 5 (by decide +kernel)) (by decide)
theorem s993 : Prefix 1103429953200274952950107267916895426442745 11034299532002749529501072678713084998591039 := jump s992 (direct 1103429953200274952950107267916895426442742 11034299532002749529501072678713084998591050 2 (by decide +kernel)) (by decide)
theorem s994 : Prefix 1103429953200274952950107267916895426442758 11034299532002749529501072678713084998591010 := jump s993 (direct 1103429953200274952950107267916895426442745 11034299532002749529501072678713084998591039 12 (by decide +kernel)) (by decide)
theorem s995 : Prefix 1103429953200274952950107267916895426442760 11034299532002749529501072678713084998591006 := jump s994 (direct 1103429953200274952950107267916895426442758 11034299532002749529501072678713084998591010 1 (by decide +kernel)) (by decide)
theorem s996 : Prefix 1103429953200274952950107267916895426447700 11034299532002749529501072678713084998574474 := jump s995 (factored 1103429953200274952950107267916895426442760 11034299532002749529501072678713084998591006 4939 [11593, 10469877930822931495256775594436280880733] ⟨p11593, p10469877930822931495256775594436280880733, trivial⟩ (by decide +kernel)) (by decide)
theorem s997 : Prefix 1103429953200274952950107267916895430608255 11034299532002749529501072678713084988446373 := jump s996 (factored 1103429953200274952950107267916895426447700 11034299532002749529501072678713084998574474 4160554 [5967547, 369819179, 54998668539429202513612689773] ⟨p5967547, p369819179, p54998668539429202513612689773, trivial⟩ (by decide +kernel)) (by decide)
theorem s998 : Prefix 1103429953200274952950107267916895430608265 11034299532002749529501072678713084988446333 := jump s997 (direct 1103429953200274952950107267916895430608255 11034299532002749529501072678713084988446373 9 (by decide +kernel)) (by decide)
theorem s999 : Prefix 1103429953200274952950107267916895430608266 11034299532002749529501072678713084988446322 := jump s998 (direct 1103429953200274952950107267916895430608265 11034299532002749529501072678713084988446333 0 (by decide +kernel)) (by decide)
theorem s1000 : Prefix 1103429953200274952950107267916895430608269 11034299532002749529501072678713084988446311 := jump s999 (direct 1103429953200274952950107267916895430608266 11034299532002749529501072678713084988446322 2 (by decide +kernel)) (by decide)
theorem s1001 : Prefix 1103429953200274952950107267916895430608286 11034299532002749529501072678713084988446212 := jump s1000 (direct 1103429953200274952950107267916895430608269 11034299532002749529501072678713084988446311 16 (by decide +kernel)) (by decide)
theorem s1002 : Prefix 1103429953200274952950107267916895430608287 11034299532002749529501072678713084988446203 := jump s1001 (direct 1103429953200274952950107267916895430608286 11034299532002749529501072678713084988446212 0 (by decide +kernel)) (by decide)
theorem s1003 : Prefix 1103429953200274952950107267916895430608306 11034299532002749529501072678713084988446118 := jump s1002 (direct 1103429953200274952950107267916895430608287 11034299532002749529501072678713084988446203 18 (by decide +kernel)) (by decide)
theorem s1004 : Prefix 1103429953200274952950107267916895430608360 11034299532002749529501072678713084988446006 := jump s1003 (direct 1103429953200274952950107267916895430608306 11034299532002749529501072678713084988446118 53 (by decide +kernel)) (by decide)
theorem s1005 : Prefix 1103429953200274952950107267916895430608362 11034299532002749529501072678713084988446002 := jump s1004 (direct 1103429953200274952950107267916895430608360 11034299532002749529501072678713084988446006 1 (by decide +kernel)) (by decide)
theorem s1006 : Prefix 1103429953200274952950107267916895430613250 11034299532002749529501072678713084988425052 := jump s1005 (factored 1103429953200274952950107267916895430608362 11034299532002749529501072678713084988446002 4887 [16063, 7556327887196055831694689626240416123423] ⟨p16063, p7556327887196055831694689626240416123423, trivial⟩ (by decide +kernel)) (by decide)
theorem s1007 : Prefix 1103429953200274952950107267916895430613402 11034299532002749529501072678713084988424710 := jump s1006 (factored 1103429953200274952950107267916895430613250 11034299532002749529501072678713084988425052 151 [191, 303533421501552161, 2093618607061125770900779] ⟨p191, p303533421501552161, p2093618607061125770900779, trivial⟩ (by decide +kernel)) (by decide)
theorem s1008 : Prefix 1103429953200274952950107267916895430613405 11034299532002749529501072678713084988424705 := jump s1007 (direct 1103429953200274952950107267916895430613402 11034299532002749529501072678713084988424710 2 (by decide +kernel)) (by decide)
theorem s1009 : Prefix 1103429953200274952950107267916895430613608 11034299532002749529501072678713084988424240 := jump s1008 (factored 1103429953200274952950107267916895430613405 11034299532002749529501072678713084988424705 202 [263, 9199201337, 50168553758853686915505884492539] ⟨p263, p9199201337, p50168553758853686915505884492539, trivial⟩ (by decide +kernel)) (by decide)
theorem s1010 : Prefix 1103429953200274952950107267916895430613609 11034299532002749529501072678713084988424237 := jump s1009 (direct 1103429953200274952950107267916895430613608 11034299532002749529501072678713084988424240 0 (by decide +kernel)) (by decide)
theorem s1011 : Prefix 1103429953200274952950107267916897843092275 11034299532002749529501072678713075296403921 := jump s1010 (factored 1103429953200274952950107267916895430613609 11034299532002749529501072678713084988424237 2412478665 [7279541651, 16673755116897571388662118318622119] ⟨p7279541651, p16673755116897571388662118318622119, trivial⟩ (by decide +kernel)) (by decide)
theorem s1012 : Prefix 1103429953200274952950107267916897843092277 11034299532002749529501072678713075296403917 := jump s1011 (direct 1103429953200274952950107267916897843092275 11034299532002749529501072678713075296403921 1 (by decide +kernel)) (by decide)
theorem s1013 : Prefix 12137729485203024482451179946629973139496195 121377294852030244824511799466299731394961949 := restart s1012 p121377294852030244824511799466299731394961949
theorem s1014 : Prefix 12137729485203024482451179946629973139496197 121377294852030244824511799466299731394961945 := jump s1013 (direct 12137729485203024482451179946629973139496195 121377294852030244824511799466299731394961949 1 (by decide +kernel)) (by decide)
theorem s1015 : Prefix 133515024337233269306962979412929704534458143 1335150243372332693069629794129297045344581429 := restart s1014 p1335150243372332693069629794129297045344581429
theorem s1016 : Prefix 133515024337233269306962979412929704534458145 1335150243372332693069629794129297045344581425 := jump s1015 (direct 133515024337233269306962979412929704534458143 1335150243372332693069629794129297045344581429 1 (by decide +kernel)) (by decide)
theorem s1017 : Prefix 1468665267709565962376592773542226749879039571 14686652677095659623765927735422267498790395709 := restart s1016 p14686652677095659623765927735422267498790395709
theorem s1018 : Prefix 1468665267709565962376592773542226749879039573 14686652677095659623765927735422267498790395705 := jump s1017 (direct 1468665267709565962376592773542226749879039571 14686652677095659623765927735422267498790395709 1 (by decide +kernel)) (by decide)
theorem s1019 : Prefix 1468665267709565962376592773542226749879040776 14686652677095659623765927735422267498790392846 := jump s1018 (factored 1468665267709565962376592773542226749879039573 14686652677095659623765927735422267498790395705 1202 [1657, 97497392545595809210274716408958927270183677] ⟨p1657, p97497392545595809210274716408958927270183677, trivial⟩ (by decide +kernel)) (by decide)
theorem s1020 : Prefix 1468665267709565962376592773542226749879040864 14686652677095659623765927735422267498790392362 := jump s1019 (direct 1468665267709565962376592773542226749879040776 14686652677095659623765927735422267498790392846 87 (by decide +kernel)) (by decide)
theorem s1021 : Prefix 1468665267709565962376592773542226749879040866 14686652677095659623765927735422267498790392332 := jump s1020 (direct 1468665267709565962376592773542226749879040864 14686652677095659623765927735422267498790392362 1 (by decide +kernel)) (by decide)
theorem s1022 : Prefix 1468665267709565962376592773542226749879040869 14686652677095659623765927735422267498790392327 := jump s1021 (direct 1468665267709565962376592773542226749879040866 14686652677095659623765927735422267498790392332 2 (by decide +kernel)) (by decide)
theorem s1023 : Prefix 1468665267709565962376592773542226749879040872 14686652677095659623765927735422267498790392318 := jump s1022 (direct 1468665267709565962376592773542226749879040869 14686652677095659623765927735422267498790392327 2 (by decide +kernel)) (by decide)
theorem s1024 : Prefix 1468665267709565962376592773542226749879041139 14686652677095659623765927735422267498790391735 := jump s1023 (factored 1468665267709565962376592773542226749879040872 14686652677095659623765927735422267498790392318 266 [317, 6323, 24809, 96821, 532751, 62983960923666870303598241] ⟨p317, p6323, p24809, p96821, p532751, p62983960923666870303598241, trivial⟩ (by decide +kernel)) (by decide)
theorem s1025 : Prefix 1468665267709565962376592773542226749879041142 14686652677095659623765927735422267498790391730 := jump s1024 (direct 1468665267709565962376592773542226749879041139 14686652677095659623765927735422267498790391735 2 (by decide +kernel)) (by decide)
theorem s1026 : Prefix 1468665267709565962376592773542226749879041152 14686652677095659623765927735422267498790391702 := jump s1025 (direct 1468665267709565962376592773542226749879041142 14686652677095659623765927735422267498790391730 9 (by decide +kernel)) (by decide)
theorem s1027 : Prefix 1468665267709565962376592773542226749879349019 14686652677095659623765927735422267498788948385 := jump s1026 (factored 1468665267709565962376592773542226749879041152 14686652677095659623765927735422267498790391702 307866 [1135451, 1416997, 391981459, 53841937993, 4757644340293241] ⟨p1135451, p1416997, p391981459, p53841937993, p4757644340293241, trivial⟩ (by decide +kernel)) (by decide)
theorem s1028 : Prefix 1468665267709565962376592773542226749879349020 14686652677095659623765927735422267498788948382 := jump s1027 (direct 1468665267709565962376592773542226749879349019 14686652677095659623765927735422267498788948385 0 (by decide +kernel)) (by decide)
theorem s1029 : Prefix 1468665267709565962376592773542226749879355023 14686652677095659623765927735422267498788921717 := jump s1028 (factored 1468665267709565962376592773542226749879349020 14686652677095659623765927735422267498788948382 6002 [20663, 170668271, 47089509659, 972848417818947399141647] ⟨p20663, p170668271, p47089509659, p972848417818947399141647, trivial⟩ (by decide +kernel)) (by decide)
theorem s1030 : Prefix 1468665267709565962376592773542226749879355025 14686652677095659623765927735422267498788921709 := jump s1029 (direct 1468665267709565962376592773542226749879355023 14686652677095659623765927735422267498788921717 1 (by decide +kernel)) (by decide)
theorem s1031 : Prefix 1468665267709565962376592773542226749879355026 14686652677095659623765927735422267498788921706 := jump s1030 (direct 1468665267709565962376592773542226749879355025 14686652677095659623765927735422267498788921709 0 (by decide +kernel)) (by decide)
theorem s1032 : Prefix 16155317944805225586142520508964494248668276733 161553179448052255861425205089644942486682767329 := restart s1031 p161553179448052255861425205089644942486682767329
theorem s1033 : Prefix 16155317944805225586142520508964494248668276735 161553179448052255861425205089644942486682767325 := jump s1032 (direct 16155317944805225586142520508964494248668276733 161553179448052255861425205089644942486682767329 1 (by decide +kernel)) (by decide)
theorem s1034 : Prefix 16155317944805225586142520508964494248668276743 161553179448052255861425205089644942486682767281 := jump s1033 (direct 16155317944805225586142520508964494248668276735 161553179448052255861425205089644942486682767325 7 (by decide +kernel)) (by decide)
theorem s1035 : Prefix 16155317944805225586142520508964494248668276799 161553179448052255861425205089644942486682767117 := jump s1034 (direct 16155317944805225586142520508964494248668276743 161553179448052255861425205089644942486682767281 55 (by decide +kernel)) (by decide)
theorem s1036 : Prefix 16155317944805225586142520508964494248668277282 161553179448052255861425205089644942486682765862 := jump s1035 (factored 16155317944805225586142520508964494248668276799 161553179448052255861425205089644942486682767117 482 [773, 2298945632507858750938780408778906037973493453] ⟨p773, p2298945632507858750938780408778906037973493453, trivial⟩ (by decide +kernel)) (by decide)
theorem s1037 : Prefix 16155317944805225586142520508964494248668277284 161553179448052255861425205089644942486682765858 := jump s1036 (direct 16155317944805225586142520508964494248668277282 161553179448052255861425205089644942486682765862 1 (by decide +kernel)) (by decide)
theorem s1038 : Prefix 16155317944805225586142520508964494248668277671 161553179448052255861425205089644942486682764811 := jump s1037 (factored 16155317944805225586142520508964494248668277284 161553179448052255861425205089644942486682765858 386 [661, 208896047, 1608729139, 8000066281315453020378109733] ⟨p661, p208896047, p1608729139, p8000066281315453020378109733, trivial⟩ (by decide +kernel)) (by decide)
theorem s1039 : Prefix 16155317944805225586142520508964494248668277689 161553179448052255861425205089644942486682764753 := jump s1038 (direct 16155317944805225586142520508964494248668277671 161553179448052255861425205089644942486682764811 17 (by decide +kernel)) (by decide)
theorem s1040 : Prefix 16155317944805225586142520508964494248668277692 161553179448052255861425205089644942486682764634 := jump s1039 (direct 16155317944805225586142520508964494248668277689 161553179448052255861425205089644942486682764753 2 (by decide +kernel)) (by decide)
theorem s1041 : Prefix 16155317944805225586142520508964494248668277701 161553179448052255861425205089644942486682764565 := jump s1040 (direct 16155317944805225586142520508964494248668277692 161553179448052255861425205089644942486682764634 8 (by decide +kernel)) (by decide)
theorem s1042 : Prefix 16155317944805225586142520508964494248668277707 161553179448052255861425205089644942486682764553 := jump s1041 (direct 16155317944805225586142520508964494248668277701 161553179448052255861425205089644942486682764565 5 (by decide +kernel)) (by decide)
theorem s1043 : Prefix 16155317944805225586142520508964494248668277711 161553179448052255861425205089644942486682764531 := jump s1042 (direct 16155317944805225586142520508964494248668277707 161553179448052255861425205089644942486682764553 3 (by decide +kernel)) (by decide)
theorem s1044 : Prefix 16155317944805225586142520508964494248668278942 161553179448052255861425205089644942486682761850 := jump s1043 (factored 16155317944805225586142520508964494248668277711 161553179448052255861425205089644942486682764531 1230 [1451, 3613, 338979020725291683408290579444450894046083] ⟨p1451, p3613, p338979020725291683408290579444450894046083, trivial⟩ (by decide +kernel)) (by decide)
theorem s1045 : Prefix 16155317944805225586142520508964494248668278943 161553179448052255861425205089644942486682761847 := jump s1044 (direct 16155317944805225586142520508964494248668278942 161553179448052255861425205089644942486682761850 0 (by decide +kernel)) (by decide)
theorem s1046 : Prefix 16155317944805225586142520508964494248671185174 161553179448052255861425205089644942486674522930 := jump s1045 (factored 16155317944805225586142520508964494248668278943 161553179448052255861425205089644942486682761847 2906230 [5332687, 4722521630179, 70564804926922417105012744633] ⟨p5332687, p4722521630179, p70564804926922417105012744633, trivial⟩ (by decide +kernel)) (by decide)
theorem s1047 : Prefix 16155317944805225586142520508964494248671185182 161553179448052255861425205089644942486674522912 := jump s1046 (direct 16155317944805225586142520508964494248671185174 161553179448052255861425205089644942486674522930 7 (by decide +kernel)) (by decide)
theorem s1048 : Prefix 16155317944805225586142520508964494248671185184 161553179448052255861425205089644942486674522908 := jump s1047 (direct 16155317944805225586142520508964494248671185182 161553179448052255861425205089644942486674522912 1 (by decide +kernel)) (by decide)
theorem s1049 : Prefix 16155317944805225586142520508964494248671191889 161553179448052255861425205089644942486674504887 := jump s1048 (factored 16155317944805225586142520508964494248671185184 161553179448052255861425205089644942486674522908 6704 [11317, 12656899, 143334637487, 86556245882284746606697649] ⟨p11317, p12656899, p143334637487, p86556245882284746606697649, trivial⟩ (by decide +kernel)) (by decide)
theorem s1050 : Prefix 16155317944805225586142520508964494248671191896 161553179448052255861425205089644942486674504828 := jump s1049 (direct 16155317944805225586142520508964494248671191889 161553179448052255861425205089644942486674504887 6 (by decide +kernel)) (by decide)
theorem s1051 : Prefix 16155317944805225586142520508964494248671191898 161553179448052255861425205089644942486674504824 := jump s1050 (direct 16155317944805225586142520508964494248671191896 161553179448052255861425205089644942486674504828 1 (by decide +kernel)) (by decide)
theorem s1052 : Prefix 16155317944805225586142520508964494248728938436 161553179448052255861425205089644942486532680028 := jump s1051 (factored 16155317944805225586142520508964494248671191898 161553179448052255861425205089644942486674504824 57746537 [84078259, 46010377575247, 459376407706495183366505473] ⟨p84078259, p46010377575247, p459376407706495183366505473, trivial⟩ (by decide +kernel)) (by decide)
theorem s1053 : Prefix 16155317944805225586142520508964494248728938465 161553179448052255861425205089644942486532679963 := jump s1052 (direct 16155317944805225586142520508964494248728938436 161553179448052255861425205089644942486532680028 28 (by decide +kernel)) (by decide)
theorem s1054 : Prefix 16155317944805225586142520508964494248728938468 161553179448052255861425205089644942486532679954 := jump s1053 (direct 16155317944805225586142520508964494248728938465 161553179448052255861425205089644942486532679963 2 (by decide +kernel)) (by decide)
theorem s1055 : Prefix 16155317944805225586142520508964494248728938474 161553179448052255861425205089644942486532679798 := jump s1054 (direct 16155317944805225586142520508964494248728938468 161553179448052255861425205089644942486532679954 5 (by decide +kernel)) (by decide)
theorem s1056 : Prefix 16155317944805225586142520508964494248728941324 161553179448052255861425205089644942486532672696 := jump s1055 (factored 16155317944805225586142520508964494248728938474 161553179448052255861425205089644942486532679798 2849 [4253, 2678873, 155977044503780848819565524327628291941] ⟨p4253, p2678873, p155977044503780848819565524327628291941, trivial⟩ (by decide +kernel)) (by decide)
theorem s1057 : Prefix 16155317944805225586142520508964494248728941325 161553179448052255861425205089644942486532672693 := jump s1056 (direct 16155317944805225586142520508964494248728941324 161553179448052255861425205089644942486532672696 0 (by decide +kernel)) (by decide)
theorem s1058 : Prefix 16155317944805225586142520508964494248728941331 161553179448052255861425205089644942486532672681 := jump s1057 (direct 16155317944805225586142520508964494248728941325 161553179448052255861425205089644942486532672693 5 (by decide +kernel)) (by decide)
theorem s1059 : Prefix 16155317944805225586142520508964494248728941334 161553179448052255861425205089644942486532672666 := jump s1058 (direct 16155317944805225586142520508964494248728941331 161553179448052255861425205089644942486532672681 2 (by decide +kernel)) (by decide)
theorem s1060 : Prefix 16155317944805225586142520508964494248728941376 161553179448052255861425205089644942486532672402 := jump s1059 (direct 16155317944805225586142520508964494248728941334 161553179448052255861425205089644942486532672666 41 (by decide +kernel)) (by decide)
theorem s1061 : Prefix 16155317944805225586142520508964494248728941386 161553179448052255861425205089644942486532672380 := jump s1060 (direct 16155317944805225586142520508964494248728941376 161553179448052255861425205089644942486532672402 9 (by decide +kernel)) (by decide)
theorem s1062 : Prefix 16155317944805225586142520508964494248728941387 161553179448052255861425205089644942486532672373 := jump s1061 (direct 16155317944805225586142520508964494248728941386 161553179448052255861425205089644942486532672380 0 (by decide +kernel)) (by decide)
theorem s1063 : Prefix 16155317944805225586142520508964494248728941438 161553179448052255861425205089644942486532672270 := jump s1062 (direct 16155317944805225586142520508964494248728941387 161553179448052255861425205089644942486532672373 50 (by decide +kernel)) (by decide)
theorem s1064 : Prefix 16155317944805225586142520508964494248728941439 161553179448052255861425205089644942486532672267 := jump s1063 (direct 16155317944805225586142520508964494248728941438 161553179448052255861425205089644942486532672270 0 (by decide +kernel)) (by decide)
theorem s1065 : Prefix 16155317944805225586142520508964494248728941443 161553179448052255861425205089644942486532672245 := jump s1064 (direct 16155317944805225586142520508964494248728941439 161553179448052255861425205089644942486532672267 3 (by decide +kernel)) (by decide)
theorem s1066 : Prefix 16155317944805225586142520508964494248729681413 161553179448052255861425205089644942486528049627 := jump s1065 (factored 16155317944805225586142520508964494248728941443 161553179448052255861425205089644942486532672245 739969 [3882649, 457699105411942932383451930881749642409761] ⟨p3882649, p457699105411942932383451930881749642409761, trivial⟩ (by decide +kernel)) (by decide)
theorem s1067 : Prefix 177708497392857481447567725598609436735257731041 1777084973928574814475677255986094367352577310409 := restart s1066 p1777084973928574814475677255986094367352577310409
theorem s1068 : Prefix 177708497392857481447567725598609436735257731043 1777084973928574814475677255986094367352577310405 := jump s1067 (direct 177708497392857481447567725598609436735257731041 1777084973928574814475677255986094367352577310409 1 (by decide +kernel)) (by decide)
theorem s1069 : Prefix 177708497392857481447567725598609436735257731093 1777084973928574814475677255986094367352577310165 := jump s1068 (direct 177708497392857481447567725598609436735257731043 1777084973928574814475677255986094367352577310405 49 (by decide +kernel)) (by decide)
theorem s1070 : Prefix 177708497392857481447567725598609436735257731094 1777084973928574814475677255986094367352577310162 := jump s1069 (direct 177708497392857481447567725598609436735257731093 1777084973928574814475677255986094367352577310165 0 (by decide +kernel)) (by decide)
theorem s1071 : Prefix 177708497392857481447567725598609436735257953670 1777084973928574814475677255986094367352576781448 := jump s1070 (factored 177708497392857481447567725598609436735257731094 1777084973928574814475677255986094367352577310162 222575 [306139, 13010941, 4907649216432541526803996038635818231] ⟨p306139, p13010941, p4907649216432541526803996038635818231, trivial⟩ (by decide +kernel)) (by decide)
theorem s1072 : Prefix 177708497392857481447567725598609436735257961330 1777084973928574814475677255986094367352576757086 := jump s1071 (factored 177708497392857481447567725598609436735257953670 1777084973928574814475677255986094367352576781448 7659 [16703, 84247, 19008144412098689, 730823041140096258680461] ⟨p16703, p84247, p19008144412098689, p730823041140096258680461, trivial⟩ (by decide +kernel)) (by decide)
theorem s1073 : Prefix 177708497392857481447567725598609436735257961332 1777084973928574814475677255986094367352576757082 := jump s1072 (direct 177708497392857481447567725598609436735257961330 1777084973928574814475677255986094367352576757086 1 (by decide +kernel)) (by decide)
theorem s1074 : Prefix 177708497392857481447567725598609436735257961390 1777084973928574814475677255986094367352576756964 := jump s1073 (direct 177708497392857481447567725598609436735257961332 1777084973928574814475677255986094367352576757082 57 (by decide +kernel)) (by decide)
theorem s1075 : Prefix 177708497392857481447567725598609436735257961391 1777084973928574814475677255986094367352576756915 := jump s1074 (direct 177708497392857481447567725598609436735257961390 1777084973928574814475677255986094367352576756964 0 (by decide +kernel)) (by decide)
theorem s1076 : Prefix 177708497392857481447567725598609436735258244045 1777084973928574814475677255986094367352574485533 := jump s1075 (factored 177708497392857481447567725598609436735257961391 1777084973928574814475677255986094367352576756915 282653 [1988729, 46731657193813, 210336232635038909436395453297] ⟨p1988729, p46731657193813, p210336232635038909436395453297, trivial⟩ (by decide +kernel)) (by decide)
theorem s1077 : Prefix 177708497392857481447567725598609436735258244046 1777084973928574814475677255986094367352574485530 := jump s1076 (direct 177708497392857481447567725598609436735258244045 1777084973928574814475677255986094367352574485533 0 (by decide +kernel)) (by decide)
theorem s1078 : Prefix 177708497392857481447567725598609436735258244206 1777084973928574814475677255986094367352574484394 := jump s1077 (factored 177708497392857481447567725598609436735258244046 1777084973928574814475677255986094367352574485530 159 [977, 27481, 28859, 274355247623, 91955822746511696417792741] ⟨p977, p27481, p28859, p274355247623, p91955822746511696417792741, trivial⟩ (by decide +kernel)) (by decide)
theorem s1079 : Prefix 177708497392857481447567725598609436735258244208 1777084973928574814475677255986094367352574484390 := jump s1078 (direct 177708497392857481447567725598609436735258244206 1777084973928574814475677255986094367352574484394 1 (by decide +kernel)) (by decide)
theorem s1080 : Prefix 177708497392857481447567725598609436735258244625 1777084973928574814475677255986094367352574482887 := jump s1079 (factored 177708497392857481447567725598609436735258244208 1777084973928574814475677255986094367352574484390 416 [1087, 379931, 1096219, 20514271, 111638031917, 18853892213841889] ⟨p1087, p379931, p1096219, p20514271, p111638031917, p18853892213841889, trivial⟩ (by decide +kernel)) (by decide)
theorem s1081 : Prefix 177708497392857481447567725598609436735258244632 1777084973928574814475677255986094367352574482874 := jump s1080 (direct 177708497392857481447567725598609436735258244625 1777084973928574814475677255986094367352574482887 6 (by decide +kernel)) (by decide)
theorem s1082 : Prefix 177708497392857481447567725598609436735258244662 1777084973928574814475677255986094367352574482798 := jump s1081 (direct 177708497392857481447567725598609436735258244632 1777084973928574814475677255986094367352574482874 29 (by decide +kernel)) (by decide)
theorem s1083 : Prefix 177708497392857481447567725598609436735258244664 1777084973928574814475677255986094367352574482794 := jump s1082 (direct 177708497392857481447567725598609436735258244662 1777084973928574814475677255986094367352574482798 1 (by decide +kernel)) (by decide)
theorem s1084 : Prefix 177708497392857481447567725598609436735258244673 1777084973928574814475677255986094367352574482773 := jump s1083 (direct 177708497392857481447567725598609436735258244664 1777084973928574814475677255986094367352574482794 8 (by decide +kernel)) (by decide)
theorem s1085 : Prefix 1954793471321432295923244981584703804087832727447 19547934713214322959232449815847038040878327274469 := restart s1084 p19547934713214322959232449815847038040878327274469
theorem s1086 : Prefix 1954793471321432295923244981584703804087832727449 19547934713214322959232449815847038040878327274465 := jump s1085 (direct 1954793471321432295923244981584703804087832727447 19547934713214322959232449815847038040878327274469 1 (by decide +kernel)) (by decide)
theorem s1087 : Prefix 1954793471321432295923244981584703804087832727457 19547934713214322959232449815847038040878327274421 := jump s1086 (direct 1954793471321432295923244981584703804087832727449 19547934713214322959232449815847038040878327274465 7 (by decide +kernel)) (by decide)
theorem s1088 : Prefix 1954793471321432295923244981584703804087832727459 19547934713214322959232449815847038040878327274407 := jump s1087 (direct 1954793471321432295923244981584703804087832727457 19547934713214322959232449815847038040878327274421 1 (by decide +kernel)) (by decide)
theorem s1089 : Prefix 1954793471321432295923244981584703804087832727475 19547934713214322959232449815847038040878327274375 := jump s1088 (direct 1954793471321432295923244981584703804087832727459 19547934713214322959232449815847038040878327274407 15 (by decide +kernel)) (by decide)
theorem s1090 : Prefix 1954793471321432295923244981584703804087832727476 19547934713214322959232449815847038040878327274372 := jump s1089 (direct 1954793471321432295923244981584703804087832727475 19547934713214322959232449815847038040878327274375 0 (by decide +kernel)) (by decide)
theorem s1091 : Prefix 1954793471321432295923244981584703804087834364944 19547934713214322959232449815847038040878322634816 := jump s1090 (factored 1954793471321432295923244981584703804087832727476 19547934713214322959232449815847038040878327274372 1637467 [3002089, 4140131570293, 17300388624777202327902456661357] ⟨p3002089, p4140131570293, p17300388624777202327902456661357, trivial⟩ (by decide +kernel)) (by decide)
theorem s1092 : Prefix 1954793471321432295923244981584703804087834364946 19547934713214322959232449815847038040878322634808 := jump s1091 (direct 1954793471321432295923244981584703804087834364944 19547934713214322959232449815847038040878322634816 1 (by decide +kernel)) (by decide)
theorem s1093 : Prefix 1954793471321432295923244981584703804087835436406 19547934713214322959232449815847038040878320469992 := jump s1092 (factored 1954793471321432295923244981584703804087834364946 19547934713214322959232449815847038040878322634808 1071459 [1093357, 64317697, 66024773691345013, 46312067398538825437] ⟨p1093357, p64317697, p66024773691345013, p46312067398538825437, trivial⟩ (by decide +kernel)) (by decide)
theorem s1094 : Prefix 1954793471321432295923244981584703804087835436468 19547934713214322959232449815847038040878320469702 := jump s1093 (direct 1954793471321432295923244981584703804087835436406 19547934713214322959232449815847038040878320469992 61 (by decide +kernel)) (by decide)
theorem s1095 : Prefix 1954793471321432295923244981584703804087835436488 19547934713214322959232449815847038040878320469630 := jump s1094 (direct 1954793471321432295923244981584703804087835436468 19547934713214322959232449815847038040878320469702 19 (by decide +kernel)) (by decide)
theorem s1096 : Prefix 1954793471321432295923244981584703804087835436491 19547934713214322959232449815847038040878320469625 := jump s1095 (direct 1954793471321432295923244981584703804087835436488 19547934713214322959232449815847038040878320469630 2 (by decide +kernel)) (by decide)
theorem s1097 : Prefix 1954793471321432295923244981584703804087835436496 19547934713214322959232449815847038040878320469590 := jump s1096 (direct 1954793471321432295923244981584703804087835436491 19547934713214322959232449815847038040878320469625 4 (by decide +kernel)) (by decide)
theorem s1098 : Prefix 1954793471321432295923244981584703834007792290482 19547934713214322959232449815847037846398583970998 := jump s1097 (factored 1954793471321432295923244981584703804087835436496 19547934713214322959232449815847038040878320469590 29919956853985 [164559779644607, 1306681877611547275291432504236244667] ⟨p164559779644607, p1306681877611547275291432504236244667, trivial⟩ (by decide +kernel)) (by decide)
theorem s1099 : Prefix 1954793471321432295923244981584703834007792290484 19547934713214322959232449815847037846398583970988 := jump s1098 (direct 1954793471321432295923244981584703834007792290482 19547934713214322959232449815847037846398583970998 1 (by decide +kernel)) (by decide)
theorem s1100 : Prefix 1954793471321432295923244981584703834221843424671 19547934713214322959232449815847037845932354950981 := jump s1099 (factored 1954793471321432295923244981584703834007792290484 19547934713214322959232449815847037846398583970988 214051134186 [252177885821, 852680960288434825102732369117038719549] ⟨p252177885821, p852680960288434825102732369117038719549, trivial⟩ (by decide +kernel)) (by decide)
theorem s1101 : Prefix 1954793471321432295923244981584703834221843424673 19547934713214322959232449815847037845932354950977 := jump s1100 (direct 1954793471321432295923244981584703834221843424671 19547934713214322959232449815847037845932354950981 1 (by decide +kernel)) (by decide)
theorem s1102 : Prefix 1954793471321432295923244981584703834221843424674 19547934713214322959232449815847037845932354950970 := jump s1101 (direct 1954793471321432295923244981584703834221843424673 19547934713214322959232449815847037845932354950977 0 (by decide +kernel)) (by decide)
theorem s1103 : Prefix 1954793471321432295923244981584703834221843424678 19547934713214322959232449815847037845932354950954 := jump s1102 (direct 1954793471321432295923244981584703834221843424674 19547934713214322959232449815847037845932354950970 3 (by decide +kernel)) (by decide)
theorem s1104 : Prefix 1954793471321432295923244981584703834221843424733 19547934713214322959232449815847037845932354950727 := jump s1103 (direct 1954793471321432295923244981584703834221843424678 19547934713214322959232449815847037845932354950954 54 (by decide +kernel)) (by decide)
theorem s1105 : Prefix 1954793471321432295923244981584703834221843424736 19547934713214322959232449815847037845932354950722 := jump s1104 (direct 1954793471321432295923244981584703834221843424733 19547934713214322959232449815847037845932354950727 2 (by decide +kernel)) (by decide)
theorem s1106 : Prefix 1954793471321432295923244981584703834221843424762 19547934713214322959232449815847037845932354950380 := jump s1105 (direct 1954793471321432295923244981584703834221843424736 19547934713214322959232449815847037845932354950722 25 (by decide +kernel)) (by decide)
theorem s1107 : Prefix 1954793471321432295923244981584703834221843424763 19547934713214322959232449815847037845932354950377 := jump s1106 (direct 1954793471321432295923244981584703834221843424762 19547934713214322959232449815847037845932354950380 0 (by decide +kernel)) (by decide)
theorem s1108 : Prefix 1954793471321432295923244981584703834221844343603 19547934713214322959232449815847037845932327652611 := jump s1107 (factored 1954793471321432295923244981584703834221843424763 19547934713214322959232449815847037845932354950377 918839 [26378927, 1222688287, 6666850051082521122396564301128641] ⟨p26378927, p1222688287, p6666850051082521122396564301128641, trivial⟩ (by decide +kernel)) (by decide)
theorem s1109 : Prefix 1954793471321432295923244981584703834221844343606 19547934713214322959232449815847037845932327652606 := jump s1108 (direct 1954793471321432295923244981584703834221844343603 19547934713214322959232449815847037845932327652611 2 (by decide +kernel)) (by decide)
theorem s1110 : Prefix 1954793471321432295923244981584703834221844343607 19547934713214322959232449815847037845932327652589 := jump s1109 (direct 1954793471321432295923244981584703834221844343606 19547934713214322959232449815847037845932327652606 0 (by decide +kernel)) (by decide)
theorem s1111 : Prefix 1954793471321432295923244981584703834221844343609 19547934713214322959232449815847037845932327652585 := jump s1110 (direct 1954793471321432295923244981584703834221844343607 19547934713214322959232449815847037845932327652589 1 (by decide +kernel)) (by decide)
theorem s1112 : Prefix 1954793471321432295923244981584703834221844406489 19547934713214322959232449815847037845932327491719 := jump s1111 (factored 1954793471321432295923244981584703834221844343609 19547934713214322959232449815847037845932327652585 62879 [97987, 152041, 14433258379744416679408679214298324439047] ⟨p97987, p152041, p14433258379744416679408679214298324439047, trivial⟩ (by decide +kernel)) (by decide)
theorem s1113 : Prefix 1954793471321432295923244981584703834221844406498 19547934713214322959232449815847037845932327491688 := jump s1112 (direct 1954793471321432295923244981584703834221844406489 19547934713214322959232449815847037845932327491719 8 (by decide +kernel)) (by decide)
theorem s1114 : Prefix 1954793471321432295923244981584703834221844406501 19547934713214322959232449815847037845932327491683 := jump s1113 (direct 1954793471321432295923244981584703834221844406498 19547934713214322959232449815847037845932327491688 2 (by decide +kernel)) (by decide)
theorem s1115 : Prefix 1954793471321432295923244981584703834221844492519 19547934713214322959232449815847037845932327198409 := jump s1114 (factored 1954793471321432295923244981584703834221844406501 19547934713214322959232449815847037845932327491683 86017 [207257, 182619163, 5681172936932555171738429434279453139] ⟨p207257, p182619163, p5681172936932555171738429434279453139, trivial⟩ (by decide +kernel)) (by decide)
theorem s1116 : Prefix 1954793471321432295923244981584703834221844492520 19547934713214322959232449815847037845932327198406 := jump s1115 (direct 1954793471321432295923244981584703834221844492519 19547934713214322959232449815847037845932327198409 0 (by decide +kernel)) (by decide)
theorem s1117 : Prefix 1954793471321432295923244981584703834221844492527 19547934713214322959232449815847037845932327198383 := jump s1116 (direct 1954793471321432295923244981584703834221844492520 19547934713214322959232449815847037845932327198406 6 (by decide +kernel)) (by decide)
theorem s1118 : Prefix 1954793471321432295923244981584703834221844492529 19547934713214322959232449815847037845932327198379 := jump s1117 (direct 1954793471321432295923244981584703834221844492527 19547934713214322959232449815847037845932327198383 1 (by decide +kernel)) (by decide)
theorem s1119 : Prefix 1954793471321432295923244981584703834221844492531 19547934713214322959232449815847037845932327198371 := jump s1118 (direct 1954793471321432295923244981584703834221844492529 19547934713214322959232449815847037845932327198379 1 (by decide +kernel)) (by decide)
theorem s1120 : Prefix 21502728184535755255155694797431741680154171690903 215027281845357552551556947974317416801541716909029 := restart s1119 p215027281845357552551556947974317416801541716909029
theorem s1121 : Prefix 21502728184535755255155694797431741680154171690905 215027281845357552551556947974317416801541716909025 := jump s1120 (direct 21502728184535755255155694797431741680154171690903 215027281845357552551556947974317416801541716909029 1 (by decide +kernel)) (by decide)
theorem s1122 : Prefix 21502728184535755255155694797431741685561737850081 215027281845357552551556947974317416776306408166197 := jump s1121 (factored 21502728184535755255155694797431741680154171690905 215027281845357552551556947974317416801541716909025 5407566159175 [19827742583653, 4007551090310715611, 29766920704336938923] ⟨p19827742583653, p4007551090310715611, p29766920704336938923, trivial⟩ (by decide +kernel)) (by decide)
theorem s1123 : Prefix 21502728184535755255155694797431741685561737850084 215027281845357552551556947974317416776306408166172 := jump s1122 (direct 21502728184535755255155694797431741685561737850081 215027281845357552551556947974317416776306408166197 2 (by decide +kernel)) (by decide)
theorem s1124 : Prefix 21502728184535755255155694797431741685561737850085 215027281845357552551556947974317416776306408166169 := jump s1123 (direct 21502728184535755255155694797431741685561737850084 215027281845357552551556947974317416776306408166172 0 (by decide +kernel)) (by decide)
theorem s1125 : Prefix 21502728184535755255155694797431741685562553521287 215027281845357552551556947974317416776303959691849 := jump s1124 (factored 21502728184535755255155694797431741685561737850085 215027281845357552551556947974317416776306408166169 815671201 [1632803119, 94184340281802241, 15380615976086037176917531] ⟨p1632803119, p94184340281802241, p15380615976086037176917531, trivial⟩ (by decide +kernel)) (by decide)
theorem s1126 : Prefix 21502728184535755255155694797431741685562553624396 215027281845357552551556947974317416776303958181190 := jump s1125 (factored 21502728184535755255155694797431741685562553521287 215027281845357552551556947974317416776303959691849 103108 [1407551, 182638874681, 9200869859662557360290373210539599] ⟨p1407551, p182638874681, p9200869859662557360290373210539599, trivial⟩ (by decide +kernel)) (by decide)
theorem s1127 : Prefix 21502728184535755255155694797431741685562553624398 215027281845357552551556947974317416776303958181186 := jump s1126 (direct 21502728184535755255155694797431741685562553624396 215027281845357552551556947974317416776303958181190 1 (by decide +kernel)) (by decide)
theorem s1128 : Prefix 21502728184535755255155694797431741685562643747712 215027281845357552551556947974317416776303698862380 := jump s1127 (factored 21502728184535755255155694797431741685562553624398 215027281845357552551556947974317416776303958181186 90123313 [169195493, 17616404873469852071, 793560745938169242609283] ⟨p169195493, p17616404873469852071, p793560745938169242609283, trivial⟩ (by decide +kernel)) (by decide)
theorem s1129 : Prefix 21502728184535755255155694797431741685562643747713 215027281845357552551556947974317416776303698862377 := jump s1128 (direct 21502728184535755255155694797431741685562643747712 215027281845357552551556947974317416776303698862380 0 (by decide +kernel)) (by decide)
theorem s1130 : Prefix 21502728184535755255155694797431741685562643748922 215027281845357552551556947974317416776303698859686 := jump s1129 (factored 21502728184535755255155694797431741685562643747713 215027281845357552551556947974317416776303698862377 1208 [1483, 216930084467, 7352335455455191802637268068399294269] ⟨p1483, p216930084467, p7352335455455191802637268068399294269, trivial⟩ (by decide +kernel)) (by decide)
theorem s1131 : Prefix 21502728184535755255155694797431741685562643778564 215027281845357552551556947974317416776303698776416 := jump s1130 (factored 21502728184535755255155694797431741685562643748922 215027281845357552551556947974317416776303698859686 29641 [53629, 44104870504744318895879588053431754920260743741] ⟨p53629, p44104870504744318895879588053431754920260743741, trivial⟩ (by decide +kernel)) (by decide)
theorem s1132 : Prefix 21502728184535755255155694797431741685562673979600 215027281845357552551556947974317416776303331084970 := jump s1131 (factored 21502728184535755255155694797431741685562643778564 215027281845357552551556947974317416776303698776416 30201035 [119241559, 337490411, 58775612937267612221160212655195941] ⟨p119241559, p337490411, p58775612937267612221160212655195941, trivial⟩ (by decide +kernel)) (by decide)
theorem s1133 : Prefix 21502728184535755255155694797431741685562673979601 215027281845357552551556947974317416776303331084967 := jump s1132 (direct 21502728184535755255155694797431741685562673979600 215027281845357552551556947974317416776303331084970 0 (by decide +kernel)) (by decide)
theorem s1134 : Prefix 21502728184535755255155694797431741685562673979608 215027281845357552551556947974317416776303331084950 := jump s1133 (direct 21502728184535755255155694797431741685562673979601 215027281845357552551556947974317416776303331084967 6 (by decide +kernel)) (by decide)
theorem s1135 : Prefix 21502728184535755255155694797431741685562673979610 215027281845357552551556947974317416776303331084946 := jump s1134 (direct 21502728184535755255155694797431741685562673979608 215027281845357552551556947974317416776303331084950 1 (by decide +kernel)) (by decide)
theorem s1136 : Prefix 21502728184535755255155694797431741685562673979616 215027281845357552551556947974317416776303331084682 := jump s1135 (direct 21502728184535755255155694797431741685562673979610 215027281845357552551556947974317416776303331084946 5 (by decide +kernel)) (by decide)
theorem s1137 : Prefix 21502728184535755255155694797431741685562673979659 215027281845357552551556947974317416776303331084569 := jump s1136 (direct 21502728184535755255155694797431741685562673979616 215027281845357552551556947974317416776303331084682 42 (by decide +kernel)) (by decide)
theorem s1138 : Prefix 21502728184535755255155694797431741685562673979661 215027281845357552551556947974317416776303331084565 := jump s1137 (direct 21502728184535755255155694797431741685562673979659 215027281845357552551556947974317416776303331084569 1 (by decide +kernel)) (by decide)
theorem s1139 : Prefix 236530010029893307806712642771749158461866005064227 2365300100298933078067126427717491584618660050642269 := restart s1138 p2365300100298933078067126427717491584618660050642269
theorem full_prefix : ∀ i, 1 ≤ i → i ≤ 236530010029893307806712642771749158461866005064226 → a i = 0 → (10*i+9).Prime := fun i hi hle => s1139.ok i hi (Nat.lt_succ_of_le hle)
end Verify
open OMA.S_oeis_a261310

namespace ZeroSpacing

def N₁ := 236530010029893307806712642771749158461866005064226

theorem tail_zero : a N₁ = 0 := by
  have hl {t v : ℕ} (h : Verify.Prefix t v) (hp : (10*(t+v)+9).Prime) :
      a (t+v) = 0 := by
    have hc : Verify.Clear t v v := by
      apply Verify.factored t v v [10*(t+v)+9] ⟨hp, trivial⟩
      simp [Nat.mod_eq_of_lt (show v < 10*(t+v)+9 by omega)]
    exact (Verify.skip h hc le_rfl).val.trans (Nat.sub_self v)
  rw [show N₁ = 21502728184535755255155694797431741685562673979661 + 215027281845357552551556947974317416776303331084565 by decide +kernel]
  exact hl (t := 21502728184535755255155694797431741685562673979661) (v := 215027281845357552551556947974317416776303331084565) Verify.s1138 Verify.p2365300100298933078067126427717491584618660050642269


theorem tail_necessary {n : ℕ} (hn : 1 ≤ n) (hz : a n = 0) (hbad : ¬ (X n).Prime) :
    ∃ b, N₁ ≤ b ∧ Cycle b n ∧ 228 ≤ K b n ∧
      14039527830079534284650780 ≤ 2^G b n * (12*K b n+21) ∧
      (1000000000 < K b n ∨ 51 ≤ G b n) ∧
      (G b n = 0 → 7019763915039767142325390 ≤ K b n) := by
  have hbig : N₁ < n := by
    by_contra! h
    exact hbad (Verify.full_prefix n hn h hz)
  let b := Nat.findGreatest (fun i => a i = 0) (n-1)
  have hle : b ≤ n-1 := Nat.findGreatest_le _
  have hl : N₁ ≤ n-1 := by omega
  have hb : N₁ ≤ b := Nat.le_findGreatest hl tail_zero
  have hpos : 1 ≤ N₁ := by decide +kernel
  have h : Cycle b n := by
    refine ⟨by omega, Nat.findGreatest_spec (P := fun i => a i = 0) hl tail_zero, by omega, ?_, hz⟩
    intro i hbi hin
    exact Nat.findGreatest_is_greatest (P := fun i => a i = 0) hbi (by omega)
  have hp : 2365300100298933078067126427717491584618660050642269 ≤ X b := by
    unfold X
    unfold N₁ at hb
    omega
  have hw := Cycle.scale_tail hp
  have hB : 0 < B b := Nat.le_sqrt.mpr (by omega)
  obtain ⟨h1,h2⟩ := h.oversized hbad
  have hu := Nat.le_of_mul_le_mul_right (hw.trans h1) hB
  refine ⟨b, hb, h, h.tail_count hp hbad, hu, ?_, ?_⟩
  · by_contra! hsmall
    have hh := Nat.mul_le_mul
      (Nat.pow_le_pow_right (show 0 < 2 by decide) (show G b n ≤ 50 by omega))
      (show 12*K b n+21 ≤ 12*1000000000+21 by omega)
    exact (by decide +kernel : ¬ 14039527830079534284650780 ≤ 2^50*(12*1000000000+21)) (hu.trans hh)
  · intro hg
    have := Nat.le_of_mul_le_mul_right (hw.trans (h2 hg)) hB
    omega

theorem prime_of_tail_bound {b n : ℕ} (h : Cycle b n) (hk : K b n ≤ 227) :
    (10*n+9).Prime := by
  by_contra hbad
  obtain ⟨c, _, h', hc, _⟩ := tail_necessary (h.pos.trans h.lt.le) h.stop hbad
  rcases lt_trichotomy c b with hlt | rfl | hgt
  · exact h'.mid b hlt h.lt h.start
  · omega
  · exact h.mid c hgt h'.lt h'.start

end ZeroSpacing
