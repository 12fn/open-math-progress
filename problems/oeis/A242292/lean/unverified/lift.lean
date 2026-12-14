theorem square_zero_expansion {R : Type*} [CommRing R] {x : R} (h : x*x = 0)
    (a : ℕ) : (1-x)^a = 1 - (a:R)*x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ,ih,Nat.cast_succ]
    linear_combination (a:R)*h

theorem Rows.lift_linear {R : Type*} [CommRing R] {n k a b c d r s : ℕ}
    (w : Rows n k a b c d r s) (hn : IsUnit (n:R)) (hk : IsUnit (k:R))
    {x y : R} (hx : (1-x)*(k:R)^a = 2^r*(n:R)^b)
    (hy : (1-y)*(n:R)^d = 2^s*(k:R)^c)
    (hxx : x*x = 0) (hyy : y*y = 0) (hxy : x*y = 0) :
    (2:R)^n = (n:R) ↔ (c:R)*x + (a:R)*y = 0 := by
  have hpow : (1-x)^c*(1-y)^a*(n:R) = (2:R)^n := by
    apply ((hk.pow (a*c)).mul (hn.pow (b*c))).mul_right_cancel
    calc
      _ = ((1-x)*(k:R)^a)^c * ((1-y)*(n:R)^d)^a := by
        rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_comm d a,w.det,pow_succ]
        ring
      _ = _ := by
        rw [hx,hy,mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
          mul_comm c a, show (2:R)^n = 2^(s*a+r*c) from congrArg (fun i => (2:R)^i) w.swap.linear,
          pow_add]
        ring
  rw [square_zero_expansion hxx,square_zero_expansion hyy] at hpow
  have he : (1-(c:R)*x)*(1-(a:R)*y) = 1-((c:R)*x+(a:R)*y) := by
    linear_combination (c:R)*(a:R)*hxy
  rw [he] at hpow
  rw [← hpow]
  constructor
  · intro hh
    have h1 : 1-((c:R)*x+(a:R)*y) = 1 := hn.mul_right_cancel (by simpa using hh)
    exact sub_eq_self.mp h1
  · intro hh; rw [hh,sub_zero,one_mul]

theorem mod_multiple {M u v : ℕ} (h : M ∣ diffNat u v) :
    (M : ZMod (M^2)) ∣ (u : ZMod (M^2)) - v := by
  have hm := Nat.modEq_iff_dvd.mp (diffNat_mod.mp h).symm
  obtain ⟨z,hz⟩ := hm
  refine ⟨(z : ZMod (M^2)),?_⟩
  have hc := congrArg (fun a : ℤ => (a : ZMod (M^2))) hz
  push_cast at hc
  exact hc

theorem mod_product_zero {M : ℕ} {x y : ZMod (M^2)} (hx : (M : ZMod (M^2)) ∣ x)
    (hy : (M : ZMod (M^2)) ∣ y) : x*y = 0 := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  rw [mul_mul_mul_comm, ← sq, ← Nat.cast_pow, ZMod.natCast_self,zero_mul]

theorem Rows.double {n k a b c d r s M : ℕ} (w : Rows n k a b c d r s)
    (hn : M.Coprime n) (hk : M.Coprime k)
    (hg : M ∣ pairedGcd n k a b c d r s) :
    let A : ZMod (M^2) := (k:ZMod (M^2))^a - 2^r*(n:ZMod (M^2))^b
    let B : ZMod (M^2) := (n:ZMod (M^2))^d - 2^s*(k:ZMod (M^2))^c
    M^2 ∣ 2^n-n ↔ c*A*(n:ZMod (M^2))^d + a*B*(k:ZMod (M^2))^a = 0 := by
  intro A B
  let R := ZMod (M^2)
  have hu : IsUnit (n:R) := (ZMod.isUnit_iff_coprime _ _).mpr (hn.symm.pow_right _)
  have hv : IsUnit (k:R) := (ZMod.isUnit_iff_coprime _ _).mpr (hk.symm.pow_right _)
  obtain ⟨x,hx⟩ := (hv.pow a).exists_right_inv
  obtain ⟨y,hy⟩ := (hu.pow d).exists_right_inv
  have hA : (M:R) ∣ A := by
    have h := mod_multiple (hg.trans (Nat.gcd_dvd_left _ _))
    push_cast at h
    exact h
  have hB : (M:R) ∣ B := by
    have h := mod_multiple (hg.trans (Nat.gcd_dvd_right _ _))
    push_cast at h
    exact h
  have hx' : (1-A*x)*(k:R)^a = 2^r*(n:R)^b := by
    rw [sub_mul,one_mul,mul_assoc,mul_comm x,hx,mul_one]
    unfold A R; ring
  have hy' : (1-B*y)*(n:R)^d = 2^s*(k:R)^c := by
    rw [sub_mul,one_mul,mul_assoc,mul_comm y,hy,mul_one]
    unfold B R; ring
  have hax := dvd_mul_of_dvd_left hA x
  have hby := dvd_mul_of_dvd_left hB y
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.lt_two_pow_self.le,
    Nat.cast_pow,Nat.cast_ofNat,sub_eq_zero,w.lift_linear hu hv hx' hy'
      (mod_product_zero hax hax) (mod_product_zero hby hby) (mod_product_zero hax hby)]
  let z : R := (k:R)^a * (n:R)^d
  have hz : IsUnit z := (hv.pow a).mul (hu.pow d)
  have he : ((c:R)*(A*x) + (a:R)*(B*y))*z =
      (c:R)*A*(n:R)^d + (a:R)*B*(k:R)^a := by
    unfold z
    linear_combination ((c:R)*A*(n:R)^d)*hx + ((a:R)*B*(k:R)^a)*hy
  rw [← he]
  exact ⟨fun h => by rw [h,zero_mul],fun h => hz.mul_right_cancel (by simpa using h)⟩
