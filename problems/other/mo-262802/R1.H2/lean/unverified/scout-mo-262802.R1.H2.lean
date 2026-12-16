import OMAReductions.R_mo_262802_R1

namespace Nonprimitive262802

/-- Equal valuations ensure that each reduced base is coprime to the whole common part. -/
theorem split_common {x z : ℕ} (hx : 0 < x) (hxz : x < z) (hn : ¬x.Coprime z)
    (hv : ∀ p : ℕ, p.Prime → p ∣ x → p ∣ z → padicValNat p x = padicValNat p z) :
    ∃ g X Z : ℕ, 1 < g ∧ 0 < X ∧ X < Z ∧ x = g * X ∧ z = g * Z ∧
      X.Coprime Z ∧ g.Coprime X ∧ g.Coprime Z := by
  let g := x.gcd z
  let X := x / g
  let Z := z / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left z hx
  have hge : 1 < g := by
    have hne : g ≠ 1 := hn
    omega
  have ex : x = g * X := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x z)).symm
  have ez : z = g * Z := (Nat.mul_div_cancel' (Nat.gcd_dvd_right x z)).symm
  have hX : 0 < X := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at ex; omega)
  have hXZ : X < Z := Nat.lt_of_mul_lt_mul_left (by rwa [← ex, ← ez] : g * X < g * Z)
  have hZ := hX.trans hXZ
  have hcop : X.Coprime Z := Nat.coprime_div_gcd_div_gcd hg
  have both (p : ℕ) (hp : p.Prime) (hpg : p ∣ g) : p ∣ X ↔ p ∣ Z := by
    let : Fact p.Prime := ⟨hp⟩
    have h := hv p hp (hpg.trans (Nat.gcd_dvd_left x z)) (hpg.trans (Nat.gcd_dvd_right x z))
    rw [ex, ez, padicValNat.mul hg.ne' hX.ne', padicValNat.mul hg.ne' hZ.ne'] at h
    rw [dvd_iff_padicValNat_ne_zero hX.ne', dvd_iff_padicValNat_ne_zero hZ.ne',
      Nat.add_left_cancel h]
  refine ⟨g, X, Z, hge, hX, hXZ, ex, ez, hcop, Nat.coprime_of_dvd ?_, Nat.coprime_of_dvd ?_⟩
  · intro p hp hpg hpx
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hcop hpx ((both p hp hpg).mp hpx))
  · intro p hp hpg hpz
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hcop ((both p hp hpg).mpr hpz) hpz)

/-- The residual factor K is coprime to g, so the b-th power splits into two b-th powers. -/
theorem cancel_common {x z g X Z b c : ℕ} (hg : 1 < g) (ex : x = g * X)
    (ez : z = g * Z) (cg : g.Coprime Z) (hb : 0 < b)
    (eqn : x^(b+c) + (x+z)^b = z^c) :
    ∃ H D : ℕ, g^c = H^b ∧ x+z = H*D ∧ x^b * X^c + D^b = Z^c ∧ g.Coprime D := by
  have gc : 0 < g^c := Nat.pow_pos (by omega)
  have ea : x^(b+c) = g^c * (x^b * X^c) := by rw [pow_add, ex, mul_pow g X c]; ring
  have eb : z^c = g^c * Z^c := by rw [ez, mul_pow]
  rw [ea, eb] at eqn
  have div : g^c ∣ (x+z)^b := (Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr
    (by rw [eqn]; exact dvd_mul_right _ _)
  obtain ⟨K, hk⟩ := div
  rw [hk, ← mul_add] at eqn
  have ek := Nat.eq_of_mul_eq_mul_left gc eqn
  have ck : g.Coprime K := by
    apply Nat.coprime_of_dvd
    intro p hp hpg hpk
    have hpx : p ∣ x := hpg.trans ⟨X, ex⟩
    have hpz : p ∣ Z^c := by
      rw [← ek]
      exact dvd_add (dvd_mul_of_dvd_left (hpx.trans (dvd_pow_self _ hb.ne')) _) hpk
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes cg hpg (hp.dvd_of_dvd_pow hpz))
  have hu : IsUnit (gcd (g^c) K) := Nat.isUnit_iff.mpr (ck.pow_left c).gcd_eq_one
  obtain ⟨H, eh⟩ := exists_eq_pow_of_mul_eq_pow hu hk.symm
  have hh : H^b ∣ (x+z)^b := by rw [← eh, hk]; exact dvd_mul_right _ _
  obtain ⟨D, ed⟩ := (Nat.pow_dvd_pow_iff hb.ne').mp hh
  have eD : K = D^b := by
    apply Nat.eq_of_mul_eq_mul_left gc
    rw [← hk, ed, mul_pow, eh]
  rw [eD] at ek ck
  exact ⟨H, D, eh, ed, ek, ck.of_dvd_right (dvd_pow_self D hb.ne')⟩

theorem reduce_bases {g H x z X Z D b c : ℕ}
    (hg : 1 < g) (ex : x = g * X) (ez : z = g * Z)
    (hXZ : X < Z) (hb : 0 < b) (hbc : b < c)
    (eh : g^c = H^b) (ed : x+z = H * D) :
    ∃ w : ℕ, 1 < w ∧ g = w^(b / b.gcd c) ∧
      X + Z = w^(c / b.gcd c - b / b.gcd c) * D ∧ D < Z := by
  obtain ⟨w, ew, ehw⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inr hb.ne') eh
  rw [Nat.gcd_comm c b] at ew ehw
  have hw : 1 < w := by
    by_contra! h
    have hle := Nat.pow_le_pow_left h (b / b.gcd c)
    rw [one_pow, ← ew] at hle
    omega
  have hrs : b / b.gcd c < c / b.gcd c := by
    apply Nat.lt_of_mul_lt_mul_left (a := b.gcd c)
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..), Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
  have ehg : H = g * w^(c / b.gcd c - b / b.gcd c) := by
    rw [ew, ehw, ← pow_add, Nat.add_sub_of_le hrs.le]
  rw [ex, ez, ← mul_add, ehg, mul_assoc] at ed
  have er := Nat.eq_of_mul_eq_mul_left (show 0 < g by omega) ed
  have hh := Nat.one_lt_pow (Nat.sub_pos_of_lt hrs).ne' hw
  have low := Nat.mul_le_mul_right D (show 2 ≤ w^(c / b.gcd c - b / b.gcd c) by omega)
  exact ⟨w, hw, ew, er, by omega⟩

/-- A lower bound on the distance to any smaller n-th power. -/
theorem power_gap {A B n : ℕ} (hab : A < B) (hn : 0 < n) :
    A^n + B^(n-1) ≤ B^n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_sub_one, pow_succ, pow_succ]
  calc
    _ ≤ B^k * A + B^k := Nat.add_le_add_right (Nat.mul_le_mul_right A
      (Nat.pow_le_pow_left hab.le k)) _
    _ = B^k * (A+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hab

theorem root_gap {A Z D b c d s : ℕ} (hb : 0 < b) (hbc : b < c) (hd : 0 < d)
    (hD : 0 < D) (hDZ : D < Z) (ec : c = s*d) (eqn : A^d + D^b = Z^c) :
    c-b < s := by
  have z1 : 1 < Z := by omega
  have dd := Nat.pow_pos hD (n := b)
  have hp : A^d < (Z^s)^d := by rw [← pow_mul, ← ec]; omega
  have hab := (Nat.pow_lt_pow_iff_left hd.ne').mp hp
  have gap := power_gap hab hd
  have sub : s * (d-1) = c-s := by rw [Nat.mul_sub, ← ec, mul_one]
  rw [← pow_mul, sub, ← pow_mul, ← ec] at gap
  have small := Nat.pow_lt_pow_left hDZ hb.ne'
  have hsub := (Nat.pow_lt_pow_iff_right z1).mp (show Z^(c-s) < Z^b by omega)
  omega

theorem exponent_gap {x X Z D b c : ℕ} (hb : 0 < b) (hbc : b < c)
    (hD : 0 < D) (hDZ : D < Z) (eqn : x^b * X^c + D^b = Z^c) :
    c-b < c / b.gcd c := by
  apply root_gap (A := x^(b / b.gcd c) * X^(c / b.gcd c)) hb hbc
    (Nat.gcd_pos_of_pos_left c hb) hD hDZ (Nat.div_mul_cancel (Nat.gcd_dvd_right b c)).symm
  rwa [mul_pow, ← pow_mul, ← pow_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left ..),
    Nat.div_mul_cancel (Nat.gcd_dvd_right ..)]

theorem root_interval {x X Z D b c : ℕ} (hb : 0 < b) (hbc : b < c)
    (hD : 0 < D) (hDZ : D < Z) (eqn : x^b * X^c + D^b = Z^c) :
    (Z-1)^c < x^b * X^c ∧ x^b * X^c < Z^c := by
  have hZ : 0 < Z := hD.trans hDZ
  have hg := power_gap (show Z-1 < Z by omega) (hb.trans hbc)
  have sm := (Nat.pow_lt_pow_left hDZ hb.ne').trans_le
    (Nat.pow_le_pow_right hZ (show b ≤ c-1 by omega))
  have pos := Nat.pow_pos hD (n := b)
  omega

theorem exponent_divisor_bound {b c : ℕ} (hb : 0 < b) (hbc : b < c)
    (gap : c-b < c / b.gcd c) : b.gcd c ≤ b / b.gcd c := by
  let d := b.gcd c
  let r := b / d
  let s := c / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left c hb
  have er : d*r = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left b c)
  have es : d*s = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right b c)
  have hrs : r < s := Nat.lt_of_mul_lt_mul_left (a := d) (by omega)
  have h := Nat.mul_le_mul_left (d-1) (show r+1 ≤ s from hrs)
  rw [Nat.sub_mul, Nat.sub_mul, one_mul, one_mul, add_comm r, mul_add, mul_one, er, es] at h
  change c-b < s at gap
  change d ≤ r
  omega

theorem far_coprime {b c : ℕ} (hb : 0 < b) (hfar : 2*b ≤ c)
    (gap : c-b < c / b.gcd c) : b.Coprime c := by
  have hd := Nat.gcd_pos_of_pos_left c hb
  by_contra hn
  have h2 : 2 ≤ b.gcd c := by rw [Nat.coprime_iff_gcd_eq_one] at hn; omega
  have ha := Nat.mul_le_mul_right (c / b.gcd c) h2
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)] at ha
  omega

theorem base_bound {x X Z D b c : ℕ} (hx : 1 < x) (hb : 0 < b) (hbc : b < c)
    (hD : 0 < D) (hDZ : D < Z) (eqn : x^b * X^c + D^b = Z^c) : Z ≤ x * X := by
  have h := (root_interval hb hbc hD hDZ eqn).1
  have he := Nat.mul_le_mul_right (X^c) (Nat.pow_lt_pow_right hx hbc).le
  rw [← mul_pow] at he
  have := (Nat.pow_lt_pow_iff_left (hb.trans hbc).ne').mp (h.trans_le he)
  omega

/-- Write d = gcd(b,c), r = b/d and s = c/d. The shared factor is w^r and x+z = w^s D. -/
structure Reduced (x z b c : ℕ) where
  g : ℕ
  X : ℕ
  Z : ℕ
  w : ℕ
  D : ℕ
  hg : 1 < g
  hX : 0 < X
  hXZ : X < Z
  hw : 1 < w
  hD : 0 < D
  hDZ : D < Z
  ex : x = g * X
  ez : z = g * Z
  cop : X.Coprime Z
  cgx : g.Coprime X
  cgz : g.Coprime Z
  cgd : g.Coprime D
  eg : g = w^(b / b.gcd c)
  sum : X+Z = w^(c / b.gcd c - b / b.gcd c) * D
  eqn : x^b * X^c + D^b = Z^c
  hb : 0 < b
  hbc : b < c

theorem normalize_solution {x z b c : ℕ} (hx : 0 < x) (hxz : x < z)
    (hb : 0 < b) (hbc : b < c) (hn : ¬x.Coprime z)
    (hv : ∀ p : ℕ, p.Prime → p ∣ x → p ∣ z → padicValNat p x = padicValNat p z)
    (eqn : x^(b+c) + (x+z)^b = z^c) : Nonempty (Reduced x z b c) := by
  obtain ⟨g, X, Z, hg, hX, hXZ, ex, ez, cop, cgx, cgz⟩ := split_common hx hxz hn hv
  obtain ⟨H, D, eh, ed, e, cgd⟩ := cancel_common hg ex ez cgz hb eqn
  obtain ⟨w, hw, eg, es, hDZ⟩ := reduce_bases hg ex ez hXZ hb hbc eh ed
  have hD : 0 < D := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at ed; omega)
  exact ⟨⟨g, X, Z, w, D, hg, hX, hXZ, hw, hD, hDZ, ex, ez, cop, cgx, cgz, cgd,
    eg, es, e, hb, hbc⟩⟩

namespace Reduced

variable {x z b c : ℕ} (R : Reduced x z b c)

include R in
theorem gap : c-b < c / b.gcd c :=
  exponent_gap R.hb R.hbc R.hD R.hDZ R.eqn

include R in
theorem x_large : 1 < x :=
  R.hg.trans_le (Nat.le_of_dvd (by rw [R.ex]; exact Nat.mul_pos (by have := R.hg; omega) R.hX)
    ⟨R.X, R.ex⟩)

include R in
theorem z_bound : z ≤ x^2 := by
  have h := Nat.mul_le_mul_left R.g (base_bound R.x_large R.hb R.hbc R.hD R.hDZ R.eqn)
  rwa [← R.ez, mul_left_comm, ← R.ex, ← sq] at h

theorem sum_power : x+z = R.w^(c / b.gcd c) * R.D := by
  have hrs : b / b.gcd c < c / b.gcd c := by
    apply Nat.lt_of_mul_lt_mul_left (a := b.gcd c)
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..), Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
    exact R.hbc
  refine (congrArg₂ (· + ·) R.ex R.ez).trans ?_
  rw [← mul_add, R.sum, R.eg, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hrs.le]

include R in
theorem exponent_sizes :
    2^(b / b.gcd c) ≤ x ∧ 2^(c / b.gcd c) ≤ x + x^2 ∧ b.gcd c ≤ b / b.gcd c := by
  have h1 := Nat.pow_le_pow_left (show 2 ≤ R.w from R.hw) (b / b.gcd c)
  rw [← R.eg] at h1
  have h2 := Nat.pow_le_pow_left (show 2 ≤ R.w from R.hw) (c / b.gcd c)
  have h3 := Nat.le_mul_of_pos_right (R.w^(c / b.gcd c)) R.hD
  rw [← R.sum_power] at h3
  exact ⟨h1.trans ((Nat.le_mul_of_pos_right R.g R.hX).trans R.ex.ge),
    (h2.trans h3).trans (Nat.add_le_add_left R.z_bound _),
    exponent_divisor_bound R.hb R.hbc R.gap⟩

theorem wide_sizes (hfar : 2*b ≤ c) :
    R.g = R.w^b ∧ R.g ≤ R.X + R.Z ∧ (R.Z-1)^2 < R.g * R.X^3 := by
  have hd := (far_coprime R.hb hfar R.gap).gcd_eq_one
  have he := R.eg
  have es := R.sum
  rw [hd, Nat.div_one] at he
  rw [hd, Nat.div_one, Nat.div_one] at es
  refine ⟨he, ?_, ?_⟩
  · rw [he, es]
    exact (Nat.pow_le_pow_right (by have := R.hw; omega) (show b ≤ c-b by omega)).trans
      (Nat.le_mul_of_pos_right _ R.hD)
  have hr := (root_interval R.hb R.hbc R.hD R.hDZ R.eqn).1
  have h2 := Nat.pow_lt_pow_left hr (by decide : 2 ≠ 0)
  rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul, mul_comm b 2] at h2
  have le := Nat.pow_le_pow_right (show 0 < x by have := R.x_large; omega) hfar
  have h := h2.trans_le (Nat.mul_le_mul_right _ le)
  rw [mul_comm c 2, pow_mul, pow_mul R.X, ← mul_pow] at h
  have hp := (Nat.pow_lt_pow_iff_left (R.hb.trans R.hbc).ne').mp h
  exact hp.trans_eq (by rw [congrArg (· * R.X^2) R.ex]; ring)

theorem wide_bound (hfar : 2*b ≤ c) : R.g < R.X^3 + 2*R.X + 2 := by
  obtain ⟨_, hsum, hsq⟩ := R.wide_sizes hfar
  by_contra! h
  have hz := R.hXZ
  have low := Nat.pow_le_pow_left (show R.g - (R.X+1) ≤ R.Z-1 by omega) 2
  have hg : R.g = R.g - (R.X+1) + (R.X+1) := by omega
  have hh := Nat.mul_le_mul_left R.g h
  have hsq' := low.trans_lt hsq
  generalize R.g - (R.X+1) = u at hg hsq'
  rw [hg] at hh hsq'
  nlinarith only [hh, hsq', sq_nonneg (R.X+1)]

theorem wide_nonproportional (hfar : 2*b ≤ c) (h1 : b = 1 → ¬ x ∣ z) :
    1 < R.X := by
  by_contra! h
  have hx := R.hX
  have e : R.X = 1 := by omega
  obtain ⟨he, hsum, hsq⟩ := R.wide_sizes hfar
  rw [e] at hsum hsq
  simp only [one_pow, mul_one] at hsq
  have h3 : R.g ≤ 3 := by
    by_contra! h4
    have hz : 2 ≤ R.Z-1 := by omega
    have le := Nat.mul_le_mul_left (R.Z-1) hz
    rw [← sq] at le
    omega
  have hb := R.hb
  have b1 : b = 1 := by
    by_contra hn
    have h4 := (Nat.pow_le_pow_left (show 2 ≤ R.w from R.hw) 2).trans
      (Nat.pow_le_pow_right (show 0 < R.w by have := R.hw; omega) (show 2 ≤ b by omega))
    rw [← he] at h4
    omega
  apply h1 b1
  have ex := R.ex
  rw [e, mul_one] at ex
  exact ⟨R.Z, R.ez.trans (congrArg (· * R.Z) ex.symm)⟩

end Reduced

/-- The expansion stops at the quadratic term modulo X^3. -/
theorem quadratic_truncation {A : Type*} [CommRing A] {t : A} (ht : t^3 = 0) (b : ℕ) :
    (1+t)^b = 1 + b*t + (b.choose 2 : A)*t^2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, ih, Nat.choose_succ_succ b 1, Nat.choose_one_right]
    push_cast
    linear_combination (b.choose 2 : A) * ht

theorem triangle_square (b : ℕ) : b.choose 2 + (b+1).choose 2 = b^2 := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [Nat.choose_succ_succ (b+1) 1, Nat.choose_one_right]
    rw [Nat.choose_succ_succ b 1, Nat.choose_one_right] at ih ⊢
    nlinarith only [ih]

/-- Take t = x/z. Then z = (1+t)^b and x = t + b t^2. -/
theorem consecutive_identity {A : Type*} [CommRing A] {x z : A} {b : ℕ}
    (hb : 0 < b) (hu : IsUnit z) (hx : x^3 = 0)
    (eqn : x^(b+(b+1)) + (x+z)^b = z^(b+1)) :
    z + ((b+1).choose 2 : A)*x^2 = 1 + b*x := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  let t := x*v
  have xt : x = z*t := by dsimp [t]; rw [mul_left_comm, hv, mul_one]
  have ht : t^3 = 0 := by dsimp [t]; rw [mul_pow, hx, zero_mul]
  have high : x^(b+(b+1)) = 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 3 ≤ b+(b+1) by omega)
    rw [hk, pow_add, hx, zero_mul]
  have ze : z = 1 + b*t + (b.choose 2 : A)*t^2 := by
    rw [← quadratic_truncation ht b]
    apply (hu.pow b).mul_left_cancel
    rw [← pow_succ, ← mul_pow, mul_add, mul_one, ← xt, add_comm z]
    simpa only [high, zero_add] using eqn.symm
  have xe : x = t + b*t^2 := by
    rw [xt, ze]
    linear_combination (b.choose 2 : A) * ht
  have xx : x^2 = t^2 := by
    rw [xe]
    linear_combination (2*(b:A) + (b:A)^2*t) * ht
  have cc : (b.choose 2 : A) + ((b+1).choose 2 : A) = (b:A)^2 := by
    rw [← Nat.cast_add, triangle_square, Nat.cast_pow]
  rw [xx, xe, ze]
  linear_combination t^2 * cc

theorem consecutive_mod {x z X b : ℕ} (hb : 0 < b) (div : X ∣ x)
    (cop : z.Coprime X) (eqn : x^(b+(b+1)) + (x+z)^b = z^(b+1)) :
    z + (b+1).choose 2 * x^2 ≡ 1 + b*x [MOD X^3] := by
  have hu := (ZMod.isUnit_iff_coprime z (X^3)).mpr (cop.pow_right 3)
  have hx : (x : ZMod (X^3))^3 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow_of_dvd div 3
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast
  apply consecutive_identity hb hu hx
  exact_mod_cast congrArg (fun k : ℕ => (k : ZMod (X^3))) eqn

theorem consecutive_size {x z X g b : ℕ} (hx : 1 < x) (hxz : x < z)
    (hz : z ≤ x^2) (ex : x = g*X)
    (hm : z + (b+1).choose 2 * x^2 ≡ 1 + b*x [MOD X^3]) :
    X < ((b+1).choose 2 + 1) * g^2 := by
  have bc : b ≤ (b+1).choose 2 := by
    rw [Nat.choose_succ_succ b 1, Nat.choose_one_right]
    omega
  have hsm := Nat.mul_le_mul bc (show x ≤ x^2 by nlinarith)
  have pos : 1 + b*x < z + (b+1).choose 2 * x^2 := by omega
  have div := (Nat.modEq_iff_dvd' pos.le).mp hm.symm
  have le := Nat.le_of_dvd (Nat.sub_pos_of_lt pos) div
  have h : X^3 < x^2 + (b+1).choose 2 * x^2 := by omega
  apply Nat.lt_of_mul_lt_mul_right (a := X^2)
  calc
    _ = X^3 := by ring
    _ < _ := h
    _ = _ := by rw [ex]; ring

theorem Reduced.consecutive_bound {x z b : ℕ} (R : Reduced x z b (b+1))
    (eqn : x^(b+(b+1)) + (x+z)^b = z^(b+1)) :
    R.X < ((b+1).choose 2 + 1) * R.g^2 := by
  have cop : z.Coprime R.X :=
    (congrArg (fun m => Nat.Coprime m R.X) R.ez).mpr (R.cgx.mul_left R.cop.symm)
  have div : R.X ∣ x := ⟨R.g, R.ex.trans (mul_comm ..)⟩
  have hlt := Nat.mul_lt_mul_of_pos_left R.hXZ (show 0 < R.g from Nat.lt_trans Nat.zero_lt_one R.hg)
  exact consecutive_size R.x_large (R.ex.trans_lt (hlt.trans_eq R.ez.symm))
    R.z_bound R.ex (consecutive_mod R.hb div cop eqn)

theorem cube_sum_divisor {w X Z D : ℕ} (sum : X+Z = w*D)
    (eqn : w^4 * X^5 + D^2 = Z^3) : w ∣ D^2 + X^3 := by
  have div : w ∣ Z^3 + X^3 := by
    refine dvd_trans (show w ∣ X+Z from ⟨D, sum⟩) ?_
    have h : (X:ℤ)+Z ∣ (Z:ℤ)^3 + X^3 := ⟨(Z:ℤ)^2 - Z*X + X^2, by ring⟩
    exact_mod_cast h
  rw [← eqn, add_assoc] at div
  exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (dvd_pow_self w
    (by decide : 4 ≠ 0)) _)).mpr div

theorem small_cube_exclusion {w Z D : ℕ} (hw : 1 < w) (hd : 0 < D)
    (sum : 1+Z = w*D) (eqn : w^4 + D^2 = Z^3)
    (est : (Z-1)^3 < w^4) : False := by
  have div := cube_sum_divisor (X := 1) sum (by simpa using eqn)
  simp only [one_pow] at div
  have le := Nat.le_of_dvd (by omega) div
  have h : (D-1)^3 < w := by
    apply Nat.lt_of_mul_lt_mul_left (a := w^3)
    rw [← mul_pow, ← pow_succ]
    have low : w * (D-1) ≤ Z-1 := by rw [Nat.mul_sub, mul_one]; omega
    exact (Nat.pow_le_pow_left low 3).trans_lt est
  have d3 : D ≤ 3 := by
    by_contra! h4
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 4 ≤ D from h4)
    rw [hk, show 4+k-1 = 3+k by omega] at h
    rw [hk] at le
    nlinarith only [h, le, Nat.zero_le k, Nat.zero_le (k^2), Nat.zero_le (k^3)]
  have w10 : w ≤ 10 := by have := Nat.pow_le_pow_left d3 2; omega
  have table : ∀ i : Fin 11, ∀ j : Fin 4, 1 < i.val → 0 < j.val →
      i.val^4 + j.val^2 ≠ (i.val*j.val-1)^3 := by decide +kernel
  apply table ⟨w, by omega⟩ ⟨D, by omega⟩ hw hd
  change w^4 + D^2 = (w*D-1)^3
  rwa [← sum, Nat.add_sub_cancel_left]

theorem Reduced.two_three {x z : ℕ} (R : Reduced x z 2 3) : 1 < R.X := by
  by_contra! h
  have hx := R.hX
  have he : R.X = 1 := by omega
  have eg : R.g = R.w^2 := R.eg
  have es : R.X + R.Z = R.w^1 * R.D := R.sum
  have eqn := R.eqn
  have est := (root_interval R.hb R.hbc R.hD R.hDZ R.eqn).1
  have ex := R.ex
  rw [he, eg, mul_one] at ex
  rw [he, pow_one] at es
  have hpow : x^2 * R.X^3 = R.w^4 := by
    rw [he, one_pow, mul_one]
    exact (congrArg (· ^ 2) ex).trans (by ring)
  rw [hpow] at eqn est
  exact small_cube_exclusion R.hw R.hD es eqn est

theorem Reduced.not_proportional_two {x z c : ℕ} (R : Reduced x z 2 c) :
    1 < R.X := by
  have hc := R.hbc
  by_cases h : c = 3
  · subst c
    exact R.two_three
  exact R.wide_nonproportional (by omega) (by intro h; omega)

/-- For (b,c) = (4,6), use F = z^3 - x^5 and L = 2F - z - 4x.
The cubic L^3 - 72L - 216x cancels the leading terms. The exact
remainder is bounded using t = x/z, u = x^2/z and v = F/z^3. -/
theorem aux_polynomial {t P Q R : ℚ} (ht : 0 < t) (hts : t ≤ 1/16)
    (hp : P = 6 + 4*t + t^2) (hq : Q = 108 + 136*t + 66*t^2 + 12*t^3 + t^4)
    (hr : R = 72*P + t*Q) :
    6 ≤ P ∧ P ≤ 7 ∧ 0 < Q ∧ Q ≤ 128 ∧ 0 < R ∧ R ≤ 512 ∧ P^3 = 216 + t*R := by
  have p1 : 6 ≤ P := by rw [hp]; nlinarith
  have p2 : P ≤ 7 := by
    rw [hp]
    calc
      _ ≤ 6 + 4*(1/16:ℚ) + (1/16)^2 := by gcongr
      _ ≤ _ := by norm_num
  have q1 : 0 < Q := by rw [hq]; positivity
  have q2 : Q ≤ 128 := by
    rw [hq]
    calc
      _ ≤ 108 + 136*(1/16:ℚ) + 66*(1/16)^2 + 12*(1/16)^3 + (1/16)^4 := by gcongr
      _ ≤ _ := by norm_num
  refine ⟨p1, p2, q1, q2, ?_, ?_, ?_⟩
  · rw [hr]; have : 0 < P := by linarith
    positivity
  · rw [hr]
    nlinarith only [p2, mul_le_mul hts q2 q1.le (by norm_num : (0:ℚ) ≤ 1/16)]
  · rw [hr, hp, hq]; ring

theorem aux_identity {t u x v L M F P Q R : ℚ}
    (hu : u^3 = x*(1-v)) (hut : u^2*t = 1-v)
    (hl : L = M+F*v) (hm : M = u*P) (hp : P^3 = 216+t*R) (hr : R = 72*P + t*Q) :
    L^3 - 72*L - 216*x =
      u*t*Q + v*(F*(L^2+L*M+M^2-72) - u*R - 216*x) := by
  have e : M^3 = 216*x*(1-v) + u*(1-v)*R := by
    rw [hm, mul_pow, hp]
    linear_combination 216*hu + u*R*hut
  linear_combination (L^2+L*M+M^2-72)*hl + e + u*hr - 72*hm

theorem aux_estimate {t u x v L F : ℚ} (ht : 0 < t) (hts : t ≤ 1/16)
    (hu1 : 1 ≤ u) (hux : u ≤ x/16) (hut1 : u*t ≤ 1/4)
    (hv : 0 < v) (hf : 8*x ≤ F) (hfv : F*v*u^2 ≤ 9/64)
    (hu : u^3 = x*(1-v)) (hut : u^2*t = 1-v)
    (hl : L = u*(6+4*t+t^2) + F*v) :
    0 < L^3 - 72*L - 216*x ∧ L^3 - 72*L - 216*x < 64 := by
  let P := 6+4*t+t^2
  let Q := 108 + 136*t + 66*t^2 + 12*t^3 + t^4
  let R := 72*P + t*Q
  let M := u*P
  let S := L^2+L*M+M^2
  obtain ⟨hp1, hp2, hq1, hq2, hr1, hr2, hp⟩ :=
    aux_polynomial (P := P) (Q := Q) (R := R) ht hts rfl rfl rfl
  have u0 : 0 < u := by linarith only [hu1]
  have x0 : 0 < x := by linarith only [hu1, hux]
  have f0 : 0 < F := by linarith only [hf, x0]
  have m1 : 6 ≤ M := by
    dsimp [M]
    nlinarith only [hp1, hu1]
  have m2 : M ≤ 7*u := by
    dsimp [M]
    nlinarith only [mul_le_mul_of_nonneg_left hp2 u0.le]
  change L = M + F*v at hl
  have vf := mul_pos f0 hv
  have l1 : M ≤ L := by linarith only [hl, vf]
  have l2 : L ≤ 8*u := by
    have he := mul_le_mul_of_nonneg_left (show 1 ≤ u^2 by nlinarith only [hu1]) vf.le
    linarith only [he, hfv, hl, m2, hu1]
  have m0 : 0 < M := by linarith only [m1]
  have l0 := m0.trans_le l1
  have s1 : 108 ≤ S := by
    calc
      (108:ℚ) = 6^2+6*6+6^2 := by norm_num
      _ ≤ L^2+L*M+M^2 := by have := m1.trans l1; gcongr
  have s2 : S ≤ 192*u^2 := by
    calc
      L^2+L*M+M^2 ≤ (8*u)^2 + (8*u)*(8*u) + (8*u)^2 := by have := l1.trans l2; gcongr
      _ = _ := by ring
  have b1 : 0 ≤ F*(S-72) - u*R - 216*x := by
    have e1 := mul_le_mul_of_nonneg_left s1 f0.le
    have e2 := mul_le_mul_of_nonneg_left hr2 u0.le
    linarith only [e1, e2, hf, hux, x0]
  have b2 : F*(S-72) - u*R - 216*x ≤ F*(192*u^2) := by
    linarith only [mul_le_mul_of_nonneg_left s2 f0.le, mul_pos u0 hr1, f0, x0]
  rw [aux_identity hu hut hl (show M = u*P from rfl) hp (show R = 72*P+t*Q from rfl)]
  constructor
  · exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hv.le b1)
  · have he := mul_le_mul hut1 hq2 hq1.le (by norm_num : (0:ℚ) ≤ 1/4)
    change u*t*Q + v*(F*(S-72)-u*R-216*x) < 64
    linarith only [he, mul_le_mul_of_nonneg_left b2 hv.le, hfv]

theorem rational_estimate {x z : ℚ} (hx : 64 ≤ x) (hz0 : 0 < z) (hz : z ≤ x^2)
    (eqn : x^10 + (x+z)^4 = z^6) :
    let L := 2*(z^3 - x^5) - z - 4*x
    0 < L^3 - 72*L - 216*x ∧ L^3 - 72*L - 216*x < 64 := by
  have x0 : 0 < x := by linarith only [hx]
  have cub : x^5 < z^3 := by
    by_contra! hh
    have le := pow_le_pow_left₀ (by positivity : 0 ≤ z^3) hh 2
    linarith only [le, eqn, show 0 < (x+z)^4 by positivity]
  have large : 16*x ≤ z := by
    by_contra! hl
    have a := pow_lt_pow_left₀ hl hz0.le (by decide : (3:ℕ) ≠ 0)
    have b := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 64) hx 2
    linarith only [a, cub, mul_le_mul_of_nonneg_right b (show 0 ≤ x^3 by positivity)]
  let F := z^3-x^5
  let t := x/z
  let u := x^2/z
  let v := F/z^3
  have hf : 0 < F := sub_pos.mpr cub
  have fac : F*(z^3+x^5) = (x+z)^4 := by dsimp [F]; linear_combination -eqn
  have low : 8*x ≤ F := by
    apply le_of_mul_le_mul_right _ (show 0 < z^3 by positivity)
    have a := mul_le_mul_of_nonneg_left cub.le hf.le
    have b := pow_le_pow_left₀ hz0.le (show z ≤ x+z by linarith only [x0]) 4
    linarith only [a, b, fac, mul_le_mul_of_nonneg_right large (show 0 ≤ z^3 by positivity)]
  have high : F ≤ 3*z := by
    apply le_of_mul_le_mul_right _ (show 0 < z^3 by positivity)
    have a := pow_le_pow_left₀ (show 0 ≤ x+z by positivity)
      (show x+z ≤ 17/16*z by linarith only [large]) 4
    linarith only [a, fac, show 0 < F*x^5 by positivity, show 0 < z^4 by positivity]
  have ht : 0 < t := div_pos x0 hz0
  have hts : t ≤ 1/16 := (div_le_iff₀ hz0).mpr (by linarith only [large])
  have hux : u ≤ x/16 := (div_le_iff₀ hz0).mpr (by
    linarith only [mul_le_mul_of_nonneg_left large x0.le])
  have u1 : 1 ≤ u := (le_div_iff₀ hz0).mpr (by linarith only [hz])
  have hu : u^3 = x*(1-v) := by dsimp [u, v, F]; field_simp; ring
  have hut : u^2*t = 1-v := by dsimp [u, t, v, F]; field_simp; ring
  have hv : 0 < v := div_pos hf (by positivity)
  have small : u*t ≤ 1/4 := by
    have a := mul_le_mul_of_nonneg_right (show u^2*t ≤ 1 by linarith only [hut,hv]) ht.le
    nlinarith only [a, hts, sq_nonneg (u*t-1/4)]
  have vf : F*v*u^2 ≤ 9/64 := by
    calc
      _ = (F/z)^2 * (u^2/z) := by dsimp [v]; field_simp
      _ ≤ 3^2 * (1/64) := by
        have f3 : F/z ≤ 3 := (div_le_iff₀ hz0).mpr high
        have u2 : u^2/z ≤ 1/64 := by
          dsimp [u]
          field_simp
          linarith only [cub, mul_le_mul_of_nonneg_right hx (show 0 ≤ x^4 by positivity)]
        gcongr
      _ = 9/64 := by norm_num
  apply aux_estimate ht hts u1 hux small hv low vf hu hut
  dsimp [u, t, v, F]
  field_simp
  linear_combination -eqn

/-- The same cubic is divisible by w^3 and has extra divisibility for w = 2 or 3. -/
theorem large_multiple {w : ℕ} {E J D : ℤ} (hw : 1 < w) (he : 0 < E)
    (eqn : E = (w:ℤ)^6 * J + 72*(w:ℤ)^3 * D) : 64 ≤ E := by
  by_cases h2 : w = 2
  · subst w
    apply Int.le_of_dvd he
    exact ⟨J + 9*D, by rw [eqn]; norm_num; ring⟩
  by_cases h3 : w = 3
  · subst w
    have h : (81:ℤ) ∣ E := ⟨9*J + 24*D, by rw [eqn]; norm_num; ring⟩
    exact le_trans (by decide : (64:ℤ) ≤ 81) (Int.le_of_dvd he h)
  have h : (w:ℤ)^3 ∣ E := ⟨(w:ℤ)^3*J + 72*D, by rw [eqn]; ring⟩
  have low : (64:ℤ) ≤ (w:ℤ)^3 := by
    exact_mod_cast Nat.pow_le_pow_left (show 4 ≤ w by omega) 3
  exact low.trans (Int.le_of_dvd he h)

theorem large_four_six {w x z X Z D : ℕ} (hw : 1 < w) (hx : 64 ≤ x)
    (hz0 : 0 < z) (hz : z ≤ x^2)
    (ex : x = w^2 * X) (ez : z = w^2 * Z) (ed : x+z = w^3 * D)
    (eqn : x^10 + (x+z)^4 = z^6) : False := by
  let F := (z:ℤ)^3-(x:ℤ)^5
  let L := 2*F-z-4*x
  let E := L^3-72*L-216*x
  have bounds : 0 < E ∧ E < 64 := by
    have a := rational_estimate (x := x) (z := z) (by exact_mod_cast hx)
      (by exact_mod_cast hz0) (by exact_mod_cast hz) (by exact_mod_cast eqn)
    dsimp [E,L,F]
    dsimp only at a
    exact_mod_cast a
  let K := (Z:ℤ)^3 - (w:ℤ)^4*X^5
  let J := 2*(w:ℤ)^4*K - Z - 4*X
  have eF : F = (w:ℤ)^6*K := by dsimp [F,K]; rw [ex,ez]; push_cast; ring
  have eL : L = (w:ℤ)^2*J := by dsimp [L,J]; rw [eF,ex,ez]; push_cast; ring
  have ed' : (x:ℤ)+z = (w:ℤ)^3*D := by exact_mod_cast ed
  have eE : E = (w:ℤ)^6*(J^3 - 144*K) + 72*(w:ℤ)^3*D := by
    calc
      E = L^3 + 72*((x:ℤ)+z) - 144*F := by dsimp [E,L]; ring
      _ = _ := by rw [eL, eF, ed']; ring
  exact (large_multiple hw bounds.1 eE).not_gt bounds.2

/-- The table entries k certify k < z < k+2 and exclude z = k+1. -/
theorem small_four_six {x z : ℕ} (h4 : 4 ≤ x) (hx : x < 64) (hz : z ≤ x^2)
    (eqn : x^10 + (x+z)^4 = z^6) : False := by
  let roots : List ℕ := [0, 1, 3, 6, 10, 14, 19, 25, 32, 38, 46, 54, 62, 71, 81, 91, 101, 112, 123, 135, 147, 159, 172, 186, 199, 213, 228, 243, 258, 273, 289, 305, 322, 339, 356, 374, 392, 410, 429, 448, 467, 487, 507, 527, 548, 569, 590, 612, 633, 656, 678, 701, 724, 747, 771, 795, 819, 844, 869, 894, 919, 945, 971, 997]
  have table : ∀ i : Fin 64, 4 ≤ i.val →
      let k := roots[i.val]?.getD 0
      k^6 ≤ i.val^10 ∧ i.val^10+(i.val+i.val^2)^4 < (k+2)^6 ∧
        i.val^10+(i.val+(k+1))^4 ≠ (k+1)^6 := by
    unfold roots
    decide +kernel
  let k := roots[x]?.getD 0
  obtain ⟨low, high, bad⟩ :
      k^6 ≤ x^10 ∧ x^10+(x+x^2)^4 < (k+2)^6 ∧
        x^10+(x+(k+1))^4 ≠ (k+1)^6 := table ⟨x, hx⟩ h4
  have hp : 0 < (x+z)^4 := by positivity
  have a := Nat.pow_le_pow_left (Nat.add_le_add_left hz x) 4
  have e1 := (Nat.pow_lt_pow_iff_left (by decide : 6 ≠ 0)).mp (show k^6 < z^6 by omega)
  have e2 := (Nat.pow_lt_pow_iff_left (by decide : 6 ≠ 0)).mp (show z^6 < (k+2)^6 by omega)
  exact bad (by rwa [show k+1 = z by omega])

theorem Reduced.no_four_six {x z : ℕ} (R : Reduced x z 4 6)
    (eqn : x^10 + (x+z)^4 = z^6) : False := by
  have eg : R.g = R.w^2 := R.eg
  have ed : x+z = R.w^3 * R.D := R.sum_power
  have hw := R.hw
  have h4 : 4 ≤ x := R.exponent_sizes.1
  have hz0 : 0 < z := by
    have : 0 < R.Z := R.hX.trans R.hXZ
    exact (Nat.mul_pos (show 0 < R.g by have := R.hg; omega) this).trans_eq R.ez.symm
  rcases lt_or_ge x 64 with hx | hx
  · exact small_four_six h4 hx R.z_bound eqn
  · exact large_four_six hw hx hz0 R.z_bound
      (R.ex.trans (congrArg (· * R.X) eg)) (R.ez.trans (congrArg (· * R.Z) eg)) ed eqn

theorem Reduced.four_coprime {x z c : ℕ} (R : Reduced x z 4 c)
    (eqn : x^(4+c) + (x+z)^4 = z^c) : Nat.Coprime 4 c := by
  have hc := R.hbc
  by_cases h : 8 ≤ c
  · exact far_coprime R.hb h R.gap
  interval_cases c
  · decide
  · exact False.elim (R.no_four_six eqn)
  · decide

theorem unit_gap_coprime {x X Z b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    (hz : 1 < Z) (eqn : x^b * X^c + 1 = Z^c) : b.Coprime c := by
  let d := b.gcd c
  let A := x^(b/d) * X^(c/d)
  let B := Z^(c/d)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left c hb
  have he : A^d + 1 = B^d := by
    dsimp [A,B,d]
    rwa [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left ..),
      Nat.div_mul_cancel (Nat.gcd_dvd_right ..)]
  have hlt := (Nat.pow_lt_pow_iff_left hd.ne').mp (show A^d < B^d by omega)
  have gap := power_gap hlt hd
  have high := Nat.one_lt_pow (show c/d ≠ 0 by
    have h : c/d*d = c := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
    intro hn
    rw [hn, zero_mul] at h
    omega) hz
  change 1 < B at high
  change d = 1
  by_contra ne
  have := Nat.one_lt_pow (show d-1 ≠ 0 by omega) high
  omega

/-- When X = D = 1, the divisor Z-1 must divide a power of 2. -/
theorem difference_divisor {w Z t a c : ℕ} (hz : 1 < Z) (ht : 2 ≤ t)
    (es : Z+1 = w^t) (eqn : w^a+1 = Z^c) : Z ≤ 3 := by
  have mod1 : 1 ≡ Z [MOD Z-1] := (Nat.modEq_iff_dvd' hz.le).mpr (dvd_refl _)
  have div : Z-1 ∣ w^a := by
    have h := mod1.pow c
    rw [one_pow, ← eqn] at h
    exact (by simpa using (Nat.modEq_iff_dvd' (by omega : 1 ≤ w^a+1)).mp h)
  have dv : Z-1 ∣ (Z+1)^a := by
    rw [es]
    exact div.trans (pow_dvd_pow_of_dvd (dvd_pow_self w (by omega : t ≠ 0)) a)
  have h2 : Z-1 ∣ 2^a := ((mod1.add_right 1).pow a).dvd_iff (dvd_refl _) |>.mpr dv
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h2
  by_contra! h4
  have k2 : 2 ≤ k := by
    by_contra! hl
    interval_cases k <;> norm_num at hk <;> omega
  have div4 : 4 ∣ Z-1 := by rw [hk]; exact pow_dvd_pow 2 k2
  have ev : 2 ∣ w := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ w^t by rw [← es]; omega)
  have div4' : 4 ∣ Z+1 := by
    rw [es]
    exact (pow_dvd_pow_of_dvd ev 2).trans (pow_dvd_pow w ht)
  omega

theorem unit_proportional {w Z b c : ℕ} (hw : 1 < w) (hz : 1 < Z) (hb : 2 ≤ b)
    (hc : b < c) (cop : b.Coprime c) (es : Z+1 = w^(c-b))
    (eqn : w^(b*b)+1 = Z^c) : False := by
  have ht : 2 ≤ c-b := by
    by_contra! h
    rw [show c-b = 1 by omega, pow_one] at es
    have hb2 : c ≤ b*b := by
      have : c = b+1 := by omega
      nlinarith
    have lt := (Nat.pow_lt_pow_left (show Z < w by omega) (show c ≠ 0 by omega)).trans_le
      (Nat.pow_le_pow_right (by omega) hb2)
    omega
  have h3 := difference_divisor hz ht es eqn
  have low := (Nat.pow_le_pow_left (show 2 ≤ w from hw) 2).trans
    (Nat.pow_le_pow_right (by omega) ht)
  rw [← es] at low
  have w2 : w = 2 := by
    by_contra h
    have a := (Nat.pow_le_pow_left (show 3 ≤ w by omega) 2).trans
      (Nat.pow_le_pow_right (by omega) ht)
    rw [← es] at a
    omega
  subst w
  have z3 : Z = 3 := by omega
  subst Z
  have ct : c-b = 2 := Nat.pow_right_injective (by decide : 1 < 2) es.symm
  have odd : Odd c := by
    rcases Nat.even_or_odd c with ⟨k,hk⟩|h
    · have h2 : 2 ∣ b.gcd c := Nat.dvd_gcd (by omega) (by omega)
      rw [cop.gcd_eq_one] at h2
      omega
    exact h
  have h4 : 4 ∣ 2^(b*b) := pow_dvd_pow 2 (show 2 ≤ b*b by nlinarith)
  have hm := (Nat.modEq_zero_iff_dvd.mpr h4).add_right 1
  rw [eqn] at hm
  obtain ⟨k,hk⟩ := odd
  have hpow : 3^c ≡ 3 [MOD 4] := by
    rw [hk, pow_succ, pow_mul]
    simpa using (((by decide : 3^2 ≡ 1 [MOD 4]).pow k).mul_right 3)
  exact (by decide : ¬ 3 ≡ 1 [MOD 4]) (hpow.symm.trans hm)

theorem Reduced.proportional_bound {x z b c : ℕ} (R : Reduced x z b c)
    (h1 : b = 1 → ¬ x ∣ z) (one : R.X = 1) :
    2 ≤ R.D ∧ c*(c-b) < b^2 := by
  have hb := R.hb
  have hc := R.hbc
  have hz : 1 < R.Z := by have := R.hXZ; omega
  have ex := R.ex
  rw [one, mul_one] at ex
  have b2 : 2 ≤ b := by
    by_contra! h
    exact h1 (by omega) ⟨R.Z, R.ez.trans (congrArg (· * R.Z) ex.symm)⟩
  have es := R.sum
  rw [one, add_comm] at es
  have hD : 2 ≤ R.D := by
    by_contra! h
    have hd : R.D = 1 := by have := R.hD; omega
    have eqn := R.eqn
    rw [hd, one_pow] at eqn
    have cop := unit_gap_coprime hb (hb.trans hc) hz eqn
    rw [cop.gcd_eq_one, Nat.div_one, Nat.div_one, hd, mul_one] at es
    have eg := R.eg
    rw [cop.gcd_eq_one, Nat.div_one] at eg
    rw [one, one_pow, mul_one] at eqn
    apply unit_proportional R.hw hz b2 hc cop es
    rw [pow_mul, ← eg]
    exact (congrArg (fun n => n^b+1) ex.symm).trans eqn
  refine ⟨hD, ?_⟩
  let d := b.gcd c
  let r := b/d
  let s := c/d
  have hpow : R.w^(s-r) ≤ R.Z-1 := by
    change R.Z + 1 = R.w^(s-r)*R.D at es
    have h := Nat.mul_le_mul_left (R.w^(s-r)) hD
    omega
  have low := (Nat.pow_le_pow_left hpow c).trans_lt
    (root_interval R.hb R.hbc R.hD R.hDZ R.eqn).1
  rw [one, one_pow, mul_one, ← pow_mul] at low
  have ew : x = R.w^r := ex.trans R.eg
  have high := low.trans_eq (congrArg (· ^ b) ew)
  rw [← pow_mul] at high
  have lt := (Nat.pow_lt_pow_iff_right R.hw).mp high
  have h := Nat.mul_lt_mul_of_pos_left lt (show 0 < d from Nat.gcd_pos_of_pos_left c hb)
  have ds : d*s = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have dr : d*r = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  rwa [← mul_assoc, ← mul_assoc, Nat.mul_sub, ds, dr, mul_comm (c-b), ← sq] at h

theorem exp_dominates {n : ℕ} (h : 5 ≤ n) : n^2+n < 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [pow_succ 2]
    nlinarith

/-- For a common exponent d ≥ 2 the gap implies c ≤ r^2 + r. -/
theorem scaled_bound {d r s : ℕ} (hd : 2 ≤ d) (hrs : r < s)
    (gap : d*s - d*r < s) : d*s ≤ r^2+r := by
  have rpos : 0 < r := by
    by_contra! he
    have := Nat.le_mul_of_pos_left s (by omega : 0 < d)
    rw [show r = 0 by omega, mul_zero] at gap
    omega
  have dl := Nat.le_mul_of_pos_right d rpos
  have rl := Nat.le_mul_of_pos_left r rpos
  rw [← sq] at rl
  have h : (d-1)*(s-r) < r := by
    rw [Nat.sub_mul, Nat.mul_sub, one_mul]
    omega
  have h1 : d + (s-r) ≤ r+1 := by
    have a := Nat.mul_le_mul_left (d-2) (show 1 ≤ s-r by omega)
    rw [mul_one] at a
    rw [show d-1 = d-2+1 by omega, add_mul, one_mul] at h
    omega
  have hd' : d ≤ r := by omega
  have h2 := Nat.mul_le_mul_right (r-1) hd'
  rw [Nat.mul_sub, Nat.mul_sub, mul_one, mul_one, ← sq] at h2
  omega

theorem scaled_cases {d r s x : ℕ} (hd : 2 ≤ d) (hrs : r < s)
    (gap : d*s - d*r < s) (h3 : ¬3 ∣ d) (h4 : ¬4 ∣ d)
    (low : 2^r ≤ x) (hi : x ≤ d*s) :
    d = 2 ∧ ((r = 2 ∧ s = 3) ∨ (r = 3 ∧ (s = 4 ∨ s = 5))) := by
  have lim := scaled_bound hd hrs gap
  have hr4 : r ≤ 4 := by
    by_contra! hh
    have := exp_dominates hh
    omega
  have hr : d ≤ r := by
    have rpos : 0 < r := by
      by_contra! he
      have := Nat.le_mul_of_pos_left s (by omega : 0 < d)
      rw [show r = 0 by omega, mul_zero] at gap
      omega
    have dl := Nat.le_mul_of_pos_right d rpos
    have sl := Nat.le_mul_of_pos_left s (by omega : 0 < d)
    have a := Nat.mul_le_mul_left (d-1) (show r+1 ≤ s from hrs)
    rw [Nat.sub_mul, Nat.sub_mul, one_mul, one_mul, mul_add, mul_one] at a
    omega
  have de : d = 2 := by omega
  subst d
  interval_cases r <;> norm_num at low <;> omega

theorem tiny_proportional {g X x : ℕ} (hg : 1 < g) (hx : 0 < X) (ex : x = g*X)
    (cop : g.Coprime X) (h : x ≤ 4) : X = 1 := by
  by_contra hn
  have h2 : 2 ≤ X := by omega
  have ge : g = 2 := by nlinarith
  have xe : X = 2 := by nlinarith
  rw [ge, xe] at cop
  exact (by decide : ¬ Nat.Coprime 2 2) cop

theorem Reduced.small_coprime_impossible {x z b c : ℕ} (R : Reduced x z b c)
    (cop : b.Coprime c) (h1 : b = 1 → ¬x ∣ z) (h : x ≤ 4) : False := by
  have he := tiny_proportional R.hg R.hX R.ex R.cgx h
  have le := R.exponent_sizes.1
  rw [cop.gcd_eq_one, Nat.div_one] at le
  have b2 := (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
    (show 2^b ≤ 2^2 from le.trans h)
  have hb := R.hb
  rcases (show b = 1 ∨ b = 2 by omega) with e|e
  · apply h1 e
    have ex := R.ex
    rw [he, mul_one] at ex
    exact ⟨R.Z, R.ez.trans (congrArg (· * R.Z) ex.symm)⟩
  · subst b
    have := R.not_proportional_two
    omega

theorem Reduced.c_lt_x {x z b c : ℕ} (R : Reduced x z b c)
    (h1 : b = 1 → ¬x ∣ z) (h3 : ¬3 ∣ b.gcd c) (h4 : ¬4 ∣ b.gcd c)
    (eqn : x^(b+c)+(x+z)^b = z^c) : c < x := by
  by_contra! h
  by_cases cop : b.Coprime c
  · have hx : 5 ≤ x := by
      by_contra! hh
      exact R.small_coprime_impossible cop h1 (by omega)
    have he := R.exponent_sizes.2.1
    rw [cop.gcd_eq_one, Nat.div_one] at he
    have e := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have := exp_dominates hx
    omega
  let d := b.gcd c
  let r := b/d
  let s := c/d
  have hd : 2 ≤ d := by
    have : d ≠ 1 := cop
    have : 0 < d := Nat.gcd_pos_of_pos_left c R.hb
    omega
  have er : d*r = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left b c)
  have es : d*s = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right b c)
  have hrs : r < s := Nat.lt_of_mul_lt_mul_left (a := d) (by rw [er, es]; exact R.hbc)
  have gap : d*s - d*r < s := by rw [es, er]; exact R.gap
  obtain ⟨ed, cases'⟩ := scaled_cases hd hrs gap h3 h4 R.exponent_sizes.1 (h.trans_eq es.symm)
  rcases cases' with ⟨r2, s3⟩ | ⟨r3, ss⟩
  · have eb : b = 4 := by rw [ed, r2] at er; omega
    have ec : c = 6 := by rw [ed, s3] at es; omega
    rw [eb, ec] at R eqn
    exact R.no_four_six eqn
  have eb : b = 6 := by rw [ed, r3] at er; omega
  have c810 : c = 8 ∨ c = 10 := by rw [ed] at es; omega
  have eg := R.eg
  change R.g = R.w^r at eg
  rw [r3] at eg
  have g8 : 8 ≤ R.g := by rw [eg]; exact Nat.pow_le_pow_left (show 2 ≤ R.w from R.hw) 3
  have one : R.X = 1 := by
    have hx := R.hX
    have low := Nat.mul_le_mul_right R.X g8
    rw [← R.ex] at low
    omega
  have bound := (R.proportional_bound h1 one).2
  have ec : c = 8 := by
    rcases c810 with e|e
    · exact e
    · rw [e, eb] at bound
      norm_num at bound
  have ex := R.ex
  rw [one, mul_one] at ex
  have e8 : x = 8 := by omega
  have hz := R.z_bound
  rw [e8] at hz
  rw [e8, eb, ec] at eqn
  have table : ∀ k : Fin 65, 8^(6+8)+(8+k.val)^6 ≠ k.val^8 := by decide +kernel
  exact table ⟨z, by omega⟩ eqn


theorem three_growth (c : ℕ) : (c+2)*2^c ≤ 3^(c+1) := by
  induction c with
  | zero => decide
  | succ c ih =>
    rw [pow_succ 2, pow_succ 3 (c+1)]
    linarith only [Nat.mul_le_mul_right 3 ih, Nat.zero_le (c * 2^c)]

theorem odd_factor {m : ℕ} (hm : 2 < m) (h4 : ¬4 ∣ m) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ m := by
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  by_cases h : p = 2
  · subst p
    obtain ⟨k,rfl⟩ := hpm
    obtain ⟨q,hq,hqk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
    exact ⟨q,hq,by intro e; subst q; omega,dvd_mul_of_dvd_right hqk _⟩
  exact ⟨p,hp,h,hpm⟩

/-- Lifting the exponent would force p^(c+1) to divide (Z-1)c. -/
theorem odd_power_obstruction {Z c p : ℕ} (hz1 : 1 < Z) (hc : 0 < c)
    (hz : Z ≤ 2^c) (hp : p.Prime) (hne : p ≠ 2) (hpz : p ∣ Z-1)
    (pp : p^(c+1) ∣ Z^c-1) : False := by
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  have hn : ¬p ∣ Z := by
    intro h
    have h1 := Nat.dvd_sub h hpz
    rw [show Z-(Z-1) = 1 by omega] at h1
    exact hp.not_dvd_one h1
  let : Fact p.Prime := ⟨hp⟩
  have lte := padicValNat.pow_sub_pow (hp.odd_of_ne_two hne) hz1 hpz hn hc.ne'
  rw [one_pow] at lte
  have bound := (padicValNat_dvd_iff_le (show Z^c-1 ≠ 0 by
    have := Nat.one_lt_pow hc.ne' hz1
    omega)).mp pp
  rw [lte, ← padicValNat.mul (by omega : Z-1 ≠ 0) hc.ne'] at bound
  have low := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < Z-1) hc)
    ((padicValNat_dvd_iff_le (by have : 0 < Z-1 := by omega
                                 positivity : (Z-1)*c ≠ 0)).mpr bound)
  have upper := (three_growth c).trans ((Nat.pow_le_pow_left h3 _).trans low)
  nlinarith only [upper, Nat.mul_le_mul_right c (show Z-1 ≤ 2^c by omega),
    show 0 < 2^c by positivity]

theorem two_unit_exclusion {X Z c : ℕ} (hx : 1 < X) (hxz : X < Z)
    (hodd : Nat.Coprime 2 X) (hc : 0 < c) (hz : Z ≤ 2^c)
    (eqn : 2 * X^(c+1) + 1 = Z^c) : False := by
  have hx3 : 3 ≤ X := by
    by_contra! h
    rw [show X = 2 by omega] at hodd
    exact (by decide : ¬ Nat.Coprime 2 2) hodd
  have hz1 : 1 < Z := by omega
  have dvd : Z-1 ∣ 2*X^(c+1) := by
    have hm := ((Nat.modEq_iff_dvd' hz1.le).mpr (dvd_refl (Z-1))).pow c
    rw [one_pow, ← eqn] at hm
    simpa using (Nat.modEq_iff_dvd' (by omega : 1 ≤ 2*X^(c+1)+1)).mp hm
  have not4 : ¬4 ∣ Z-1 := by
    intro h
    have he : 2 ∣ X^(c+1) := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (h.trans dvd)
    exact Nat.prime_two.ne_one (Nat.eq_one_of_dvd_coprimes hodd (dvd_refl _) (Nat.prime_two.dvd_of_dvd_pow he))
  obtain ⟨p,hp,hne,hpz⟩ := odd_factor (by omega : 2 < Z-1) not4
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  have hpx : p ∣ X := by
    have h := hp.dvd_mul.mp (hpz.trans dvd)
    exact hp.dvd_of_dvd_pow (h.resolve_left (by
      intro hd
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega))
  apply odd_power_obstruction hz1 hc hz hp hne hpz
  rw [← eqn, Nat.add_sub_cancel]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpx _) _

theorem Reduced.ratio_estimate {x z b c : ℕ} (R : Reduced x z b c)
    (eqn : x^(b+c)+(x+z)^b = z^c) (le : z ≤ 2*x) :
    x^(b / b.gcd c) < 2^(c / b.gcd c) := by
  have hx := R.x_large
  have x0 : 0 < x := by omega
  have e := Nat.pow_le_pow_left le c
  rw [mul_pow] at e
  rw [pow_add] at eqn
  have lt : x^b < 2^c := Nat.lt_of_mul_lt_mul_right (a := x^c)
    (by have : 0 < (x+z)^b := by positivity
        omega)
  apply (Nat.pow_lt_pow_iff_left (Nat.gcd_pos_of_pos_left c R.hb).ne').mp
  rwa [← pow_mul, ← pow_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left ..),
    Nat.div_mul_cancel (Nat.gcd_dvd_right ..)]

theorem Reduced.one_separation {x z c : ℕ} (R : Reduced x z 1 c)
    (h1 : ¬ x ∣ z) (hxc : x < 2^c) (le : z ≤ 2*x) : False := by
  have hc := R.hbc
  have hx := R.wide_nonproportional (by omega) (fun _ => h1)
  have h4 := (Nat.mul_le_mul (show 2 ≤ R.g from R.hg) (show 2 ≤ R.X from hx)).trans R.ex.ge
  have c3 : 3 ≤ c := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show c ≤ 2 by omega)
    omega
  have eg := R.eg
  have es := R.sum_power
  simp only [Nat.gcd_one_left, Nat.div_one, pow_one] at eg es
  rw [← eg] at es
  have ylt : R.g^c*R.D < 3*2^c := by omega
  have g2 : R.g = 2 := by
    by_contra h
    have hg := R.hg
    have h3 : 3 ≤ R.g := by omega
    have hcg : 3*2^c ≤ 3^c := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le c3
      rw [pow_add, pow_add]
      have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) k
      norm_num
      omega
    have := (hcg.trans (Nat.pow_le_pow_left h3 c)).trans (Nat.le_mul_of_pos_right _ R.hD)
    omega
  rw [g2] at es ylt
  have hd : R.D = 1 := by
    have d3 := Nat.lt_of_mul_lt_mul_left (a := 2^c) (show 2^c*R.D < 2^c*3 by
      rwa [mul_comm (2^c) 3])
    have pos := R.hD
    by_contra h
    have cop := R.cgd
    rw [g2, show R.D = 2 by omega] at cop
    exact (by decide : ¬Nat.Coprime 2 2) cop
  have eqn := R.eqn
  have ex := R.ex
  have ez := R.ez
  have odd := R.cgx
  rw [g2] at ex ez odd
  rw [hd, mul_one] at es
  rw [hd, one_pow, pow_one] at eqn
  apply two_unit_exclusion hx R.hXZ odd (by omega : 0 < c) (by omega)
  rw [pow_succ, mul_left_comm, mul_comm (R.X^c)]
  exact (congrArg (fun n => n * R.X^c + 1) ex.symm).trans eqn

/-- If z ≤ 2x then x^r < 2^s ≤ 3x, forcing r = d = 1. -/
theorem Reduced.separation {x z b c : ℕ} (R : Reduced x z b c) (h1 : b = 1 → ¬x ∣ z)
    (hcx : c < x) (eqn : x^(b+c)+(x+z)^b = z^c) : 2*x < z := by
  by_contra! le
  have lt := R.ratio_estimate eqn le
  have h := Nat.pow_le_pow_left (show 2 ≤ R.w from R.hw) (c / b.gcd c)
  have he := h.trans (Nat.le_mul_of_pos_right _ R.hD)
  rw [← R.sum_power] at he
  have hb := R.hb
  have hc := R.hbc
  have hx : 3 ≤ x := by omega
  have r2 : b / b.gcd c < 2 := by
    by_contra! r
    have := (Nat.pow_le_pow_right (show 0 < x by omega) r).trans_lt (lt.trans_le he)
    nlinarith
  have hd := R.exponent_sizes.2.2
  have e := Nat.mul_div_cancel' (Nat.gcd_dvd_left b c)
  have dg := Nat.gcd_pos_of_pos_left c hb
  have eq : b = 1 := by
    rw [show b / b.gcd c = 1 by omega, mul_one] at e
    omega
  subst b
  simp only [Nat.gcd_one_left, Nat.div_one, pow_one] at lt
  exact R.one_separation (h1 rfl) lt le

theorem Reduced.double_ratio {x z b c : ℕ} (R : Reduced x z b c)
    (h : 2*x < z) : 2*R.X < R.Z ∧ 2^c < x^b := by
  have h2 : 2*R.X < R.Z := by
    apply Nat.lt_of_mul_lt_mul_left (a := R.g)
    rw [mul_left_comm, ← R.ex, ← R.ez]
    exact h
  refine ⟨h2, Nat.lt_of_mul_lt_mul_right (a := R.X^c) ?_⟩
  rw [← mul_pow]
  exact (Nat.pow_le_pow_left (show 2*R.X ≤ R.Z-1 by omega) c).trans_lt
    (root_interval R.hb R.hbc R.hD R.hDZ R.eqn).1

theorem Reduced.not_power_two_sum {x z b c : ℕ} (R : Reduced x z b c)
    (h1 : b = 1 → ¬x ∣ z) (sep : 2*x < z) (hw : R.w = 2) : 1 < R.D := by
  by_contra! h
  have hd : R.D = 1 := by have := R.hD; omega
  have hx : 1 < R.X := by
    by_contra! h'
    have := R.hX
    have := (R.proportional_bound h1 (by omega)).1
    omega
  have eqn := R.eqn
  rw [hd, one_pow] at eqn
  have h2 := (R.double_ratio sep).1
  have hz : 1 < R.Z := by omega
  have hc := R.hb.trans R.hbc
  have cop := unit_gap_coprime R.hb hc hz eqn
  have es := R.sum
  have eg := R.eg
  rw [hw, cop.gcd_eq_one, Nat.div_one, Nat.div_one, hd, mul_one] at es
  rw [hw, cop.gcd_eq_one, Nat.div_one] at eg
  have hz2 : R.Z ≤ 2^c := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le c b)
    omega
  obtain ⟨k,m,hm,ek⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : R.Z-1 ≠ 0)
    2 (by decide)
  have mne : m ≠ 1 := by
    intro e
    rw [e, mul_one] at ek
    have e1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (show 2^k < 2^(c-b) by omega)
    have e2 := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ c-b from e1)
    rw [pow_succ] at e2
    omega
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd mne
  have hpz : p ∣ R.Z-1 := by rw [ek]; exact dvd_mul_of_dvd_right hpm _
  have hne : p ≠ 2 := by intro e; exact hm (e ▸ hpm)
  have hm1 := ((Nat.modEq_iff_dvd' hz.le).mpr hpz).pow c
  rw [one_pow, ← eqn] at hm1
  have div : p ∣ x^b * R.X^c := by
    simpa using (Nat.modEq_iff_dvd' (by omega : 1 ≤ x^b * R.X^c+1)).mp hm1
  have hex := R.ex.trans (congrArg (· * R.X) eg)
  have hpx : p ∣ R.X := by
    rcases hp.dvd_mul.mp div with a|a
    · have e := hp.dvd_of_dvd_pow a
      rw [hex] at e
      rcases hp.dvd_mul.mp e with h'|h'
      · exact False.elim (hne ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow h')).symm)
      exact h'
    exact hp.dvd_of_dvd_pow a
  have divx : p ∣ x := hpx.trans ⟨R.g, R.ex.trans (mul_comm ..)⟩
  apply odd_power_obstruction hz hc hz2 hp hne hpz
  rw [← eqn, Nat.add_sub_cancel, pow_succ, mul_comm]
  exact mul_dvd_mul (divx.trans (dvd_pow_self _ R.hb.ne')) (pow_dvd_pow_of_dvd hpx _)

theorem Reduced.perfect_power_restriction {x z b c n m : ℕ} (R : Reduced x z b c)
    (ex : x = m^n) : c-b < c / Nat.gcd (n*b) c := by
  let d := Nat.gcd (n*b) c
  have hd : 0 < d := Nat.gcd_pos_of_pos_right _ (R.hb.trans R.hbc)
  apply root_gap (A := m^(n*b/d)*R.X^(c/d)) R.hb R.hbc hd R.hD R.hDZ
    (Nat.div_mul_cancel (Nat.gcd_dvd_right (n*b) c)).symm
  dsimp [d]
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left ..),
    Nat.div_mul_cancel (Nat.gcd_dvd_right ..), pow_mul m n b]
  exact (congrArg (fun k => k^b * R.X^c + R.D^b) ex.symm).trans R.eqn

theorem Reduced.not_c_power {x z b c : ℕ} (R : Reduced x z b c)
    (m : ℕ) : x^b ≠ m^c := by
  intro h
  have bounds := root_interval R.hb R.hbc R.hD R.hDZ R.eqn
  rw [h, ← mul_pow] at bounds
  have hc := (R.hb.trans R.hbc).ne'
  have := (Nat.pow_lt_pow_iff_left hc).mp bounds.1
  have := (Nat.pow_lt_pow_iff_left hc).mp bounds.2
  omega

theorem Reduced.residues {x z b c : ℕ} (R : Reduced x z b c)
    (eqn : x^(b+c)+(x+z)^b = z^c) :
    R.Z ∣ x^c+1 ∧ R.X ∣ z^(c-b)-1 ∧ (x : ZMod R.D)^b = (-1 : ZMod R.D)^c := by
  have hbase (m : ℕ) : (x:ZMod m)^(b+c)+((x:ZMod m)+z)^b=(z:ZMod m)^c := by
    exact_mod_cast congrArg (fun k : ℕ => (k:ZMod m)) eqn
  have hb := R.hb
  have hc := R.hbc
  have cz : z.Coprime R.X :=
    (congrArg (fun m => Nat.Coprime m R.X) R.ez).mpr (R.cgx.mul_left R.cop.symm)
  have cx : x.Coprime R.Z :=
    (congrArg (fun m => Nat.Coprime m R.Z) R.ex).mpr (R.cgz.mul_left R.cop)
  refine ⟨?_, ?_, ?_⟩
  · have ze : (z:ZMod R.Z) = 0 :=
      (ZMod.natCast_eq_zero_iff ..).mpr ⟨R.g,R.ez.trans (mul_comm ..)⟩
    have xu := (ZMod.isUnit_iff_coprime _ _).mpr cx
    have h := hbase R.Z
    rw [ze, add_zero, zero_pow (hb.trans hc).ne', pow_add] at h
    apply (ZMod.natCast_eq_zero_iff ..).mp
    push_cast
    apply (xu.pow b).mul_left_cancel
    rwa [mul_add, mul_one, mul_zero]
  · have xe : (x:ZMod R.X) = 0 :=
      (ZMod.natCast_eq_zero_iff ..).mpr ⟨R.g,R.ex.trans (mul_comm ..)⟩
    have zu := (ZMod.isUnit_iff_coprime _ _).mpr cz
    have h := hbase R.X
    rw [xe, zero_pow (by omega : b+c ≠ 0), zero_add, zero_add] at h
    have z0 : 0 < z := by
      exact (Nat.mul_pos (by have := R.hg; omega) (R.hX.trans R.hXZ)).trans_eq R.ez.symm
    apply (ZMod.natCast_eq_zero_iff ..).mp
    rw [Nat.cast_sub (show 1 ≤ z^(c-b) from Nat.pow_pos z0), Nat.cast_pow, Nat.cast_one]
    apply (zu.pow b).mul_left_cancel
    rw [mul_sub, ← pow_add, Nat.add_sub_of_le hc.le, mul_one, mul_zero, h, sub_self]
  · have div : R.D ∣ R.X+R.Z := ⟨_, R.sum.trans (mul_comm ..)⟩
    have cop := (Nat.coprime_self_add_right.mpr R.cop).of_dvd_right div
    have unit := (ZMod.isUnit_iff_coprime _ _).mpr cop
    have h : (x:ZMod R.D)^b*R.X^c + (R.D:ZMod R.D)^b = (R.Z:ZMod R.D)^c := by
      exact_mod_cast congrArg (fun k : ℕ => (k:ZMod R.D)) R.eqn
    have zero : (R.D:ZMod R.D) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr (dvd_refl _)
    have es : (R.X:ZMod R.D)+R.Z = 0 := by
      rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      exact div
    have ez : (R.Z:ZMod R.D) = -1 * R.X := by linear_combination es
    rw [zero, zero_pow hb.ne', add_zero, ez, mul_pow] at h
    exact (unit.pow c).mul_right_cancel h

/-- Otherwise x+z ≤ x^2, while g^c divides (x+z)^b and is greater than x^(2b). -/
theorem Reduced.square_separation {x z b c : ℕ} (R : Reduced x z b c)
    (hx : 3 ≤ x) (eqn : x^(b+c)+(x+z)^b = z^c) : R.g*x^2 < z^2 := by
  by_contra! h
  have hg := (Nat.le_mul_of_pos_right R.g R.hX).trans R.ex.ge
  have hu : z ≤ x*(x-1) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow, mul_comm (x^2)]
    apply h.trans (Nat.mul_le_mul_right _ (hg.trans ?_))
    have e : x = (x-1)+1 := by omega
    have he : 2 ≤ x-1 := by omega
    nlinarith only [e, he]
  have y : x+z ≤ x^2 := by
    rw [Nat.mul_sub, mul_one, ← sq] at hu
    have : x ≤ x^2 := by nlinarith
    omega
  obtain ⟨H, D, eh, ed, _, _⟩ := cancel_common R.hg R.ex R.ez R.cgz R.hb eqn
  have hD : 0 < D := by
    by_contra! h'
    rw [show D = 0 by omega, mul_zero] at ed
    omega
  have hH := ((Nat.le_mul_of_pos_right H hD).trans ed.ge).trans y
  have hle := Nat.pow_le_pow_left hH b
  rw [← eh] at hle
  have hz2 := Nat.pow_le_pow_left h c
  rw [mul_pow] at hz2
  have e := hz2.trans (Nat.mul_le_mul_right _ hle)
  rw [← pow_add, pow_right_comm z, pow_right_comm x] at e
  have he := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp e
  have pos : 0 < (x+z)^b := by positivity
  omega

theorem Reduced.one_bound {x z c : ℕ} (R : Reduced x z 1 c)
    (eqn : x^(1+c)+(x+z)^1 = z^c) : x < R.g^(c^2) := by
  have modD := (R.residues eqn).2.2
  rw [pow_one] at modD
  have hx := R.x_large
  have dsmall : R.D ≤ x+1 := by
    rcases Nat.even_or_odd c with ev|od
    · rw [ev.neg_pow, one_pow] at modD
      have he : (x : ZMod R.D) = ((1:ℕ) : ZMod R.D) := by simpa
      have hm := (ZMod.natCast_eq_natCast_iff x 1 R.D).mp he
      by_contra! h
      have := hm.eq_of_lt_of_lt (by omega) (by omega)
      omega
    · rw [od.neg_pow, one_pow] at modD
      apply Nat.le_of_dvd (by omega)
      apply (ZMod.natCast_eq_zero_iff ..).mp
      push_cast
      rw [modD]
      ring
  have eg := R.eg
  have es := R.sum_power
  simp only [Nat.gcd_one_left, Nat.div_one, pow_one] at eg es
  rw [← eg] at es
  by_contra! high
  have hc := R.hbc
  have gg := R.hg
  have gl := (Nat.pow_le_pow_right (show 0 < R.g by omega) (show c ≤ c^2 by nlinarith)).trans high
  have le := Nat.mul_le_mul_left (R.g^c) dsmall
  rw [← es, mul_add, mul_one] at le
  have zle := Nat.pow_le_pow_left (show z ≤ R.g^c*x by omega) c
  rw [mul_pow, ← pow_mul, ← sq] at zle
  have hle := zle.trans (Nat.mul_le_mul_right _ high)
  rw [pow_add, pow_one, pow_one] at eqn
  omega


theorem signed_power_bound {X z k G n : ℕ} (hn : 0 < n) (hk : k < G)
    (hz : (z : ZMod X)^n = 1)
    (h : (k : ZMod X)*z = G ∨ (k : ZMod X)*z = -(G : ZMod X)) :
    X < 2 * G^n := by
  have cmp := Nat.pow_lt_pow_left hk hn.ne'
  have e : ((k^n:ℕ) : ZMod X) = ((G^n:ℕ) : ZMod X) ∨
      ((k^n:ℕ) : ZMod X) = -((G^n:ℕ) : ZMod X) := by
    push_cast
    have m : (k:ZMod X)^n = ((k:ZMod X)*z)^n := by rw [mul_pow,hz,mul_one]
    rw [m]
    rcases h with h|h
    · exact Or.inl (by rw [h])
    rw [h]
    rcases Nat.even_or_odd n with ev|od
    · exact Or.inl (ev.neg_pow _)
    · exact Or.inr (od.neg_pow _)
  rcases e with a|a
  · have he := (ZMod.natCast_eq_natCast_iff ..).mp a
    by_contra! high
    have := he.eq_of_lt_of_lt (by omega) (by omega)
    omega
  · have div : X ∣ k^n+G^n := (ZMod.natCast_eq_zero_iff ..).mp (by
      rw [Nat.cast_add, a, neg_add_cancel])
    have := Nat.le_of_dvd (by omega) div
    omega

theorem Reduced.one_sharp {x z c : ℕ} (R : Reduced x z 1 c)
    (eqn : x^(1+c)+(x+z)^1 = z^c) (sep : 2*x < z) :
    R.X < 2 * R.g^(c*(c-1)) := by
  have hx := R.x_large
  have hc := R.hbc
  obtain ⟨_, div, modD⟩ := R.residues eqn
  have eg := R.eg
  have es := R.sum_power
  simp only [Nat.gcd_one_left, Nat.div_one, pow_one] at eg es
  rw [← eg] at es
  rw [pow_one] at modD
  have hz : (z:ZMod R.X)^(c-1) = 1 := by
    have h := (ZMod.natCast_eq_zero_iff ..).mpr div
    rw [Nat.cast_sub (show 1 ≤ z^(c-1) from Nat.pow_pos (by omega)), Nat.cast_pow,
      Nat.cast_one, sub_eq_zero] at h
    exact h
  have xe : (x:ZMod R.X) = 0 :=
    (ZMod.natCast_eq_zero_iff ..).mpr ⟨R.g, R.ex.trans (mul_comm ..)⟩
  have ze : (z:ZMod R.X) = ((R.g^c:ℕ):ZMod R.X)*R.D := by
    have h := congrArg (fun k : ℕ => (k:ZMod R.X)) es
    simpa only [Nat.cast_add, Nat.cast_mul, xe, zero_add] using h
  have small (k : ℕ) (hk : R.D*k ≤ x+1) : k < R.g^c := by
    apply Nat.lt_of_mul_lt_mul_left (a := R.D)
    rw [mul_comm R.D (R.g^c), ← es]
    omega
  rw [pow_mul]
  rcases Nat.even_or_odd c with ev|od
  · rw [ev.neg_pow, one_pow] at modD
    have hd : R.D ∣ x-1 := (ZMod.natCast_eq_zero_iff ..).mp (by
      rw [Nat.cast_sub hx.le, modD, Nat.cast_one, sub_self])
    obtain ⟨k,hk⟩ := hd
    apply signed_power_bound (by omega) (small k (by omega)) hz
    have hh : (R.D:ZMod R.X)*k = -1 := by
      have he := congrArg (fun a : ℕ => (a:ZMod R.X)) (show R.D*k+1=x by omega)
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, xe] at he
      exact eq_neg_of_add_eq_zero_left he
    right
    rw [ze, mul_comm (k:ZMod R.X), mul_assoc, hh, mul_neg_one]
  · rw [od.neg_pow, one_pow] at modD
    have hd : R.D ∣ x+1 := (ZMod.natCast_eq_zero_iff ..).mp (by
      rw [Nat.cast_add, modD, Nat.cast_one, neg_add_cancel])
    obtain ⟨k,hk⟩ := hd
    apply signed_power_bound (by omega) (small k (by omega)) hz
    have hh : (R.D:ZMod R.X)*k = 1 := by
      rw [← Nat.cast_mul, ← hk, Nat.cast_add, xe, zero_add, Nat.cast_one]
    left
    rw [ze, mul_comm (k:ZMod R.X), mul_assoc, hh, mul_one]

end Nonprimitive262802

theorem OMA.solution : OMA.R_mo_262802_R1.H2 := by
  intro x z b c hx hxz hb hbc hn h3 h4 h1 h2 hv eqn
  obtain ⟨R⟩ := Nonprimitive262802.normalize_solution hx hxz hb hbc hn
    (fun p hp px pz => (hv p hp px pz).1) eqn
  have hcx := R.c_lt_x h1 h3 h4 eqn
  have hz := R.z_bound
  have hgap := R.gap
  have hsizes := R.exponent_sizes
  have sep := R.separation h1 hcx eqn
  have sep2 := R.square_separation (by omega) eqn
  have hpow := R.double_ratio sep
  have hres := R.residues eqn
  have hn2 := R.not_power_two_sum h1 sep
  have hprop := R.proportional_bound h1
