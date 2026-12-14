import Lists

namespace PiPrefix.Coeffs

def atInt (b : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: as => a + b * atInt b as

theorem int_value (b : ℤ) (l : List ℤ) : ((atInt b l : ℤ) : ℂ) = value b l := by
  induction l with
  | nil => simp [atInt, value]
  | cons x xs ih => simp [atInt, value, ih]

theorem mass_cons (x : ℤ) (xs : List ℤ) : mass (x :: xs) = x.natAbs + mass xs := by
  simp [mass]

theorem mass_add_le (a b : List ℤ) : mass (add a b) ≤ mass a + mass b := by
  induction a generalizing b with
  | nil => simp [mass, add]
  | cons x xs ih =>
    cases b with
    | nil => simp [mass, add]
    | cons y ys =>
      simp only [add, mass_cons]
      have := Int.natAbs_add_le x y
      have := ih ys
      omega

theorem mass_scale (c : ℤ) (a : List ℤ) : mass (a.map (c*·)) = c.natAbs * mass a := by
  induction a with
  | nil => simp [mass]
  | cons x xs ih => simp [mass_cons, ih, Int.natAbs_mul, Nat.mul_add]

theorem mass_mul_le (a b : List ℤ) : mass (mul a b) ≤ mass a * mass b := by
  induction a with
  | nil => simp [mass, mul]
  | cons x xs ih =>
    calc
      _ ≤ _ := mass_add_le (b.map (x*·)) (0 :: mul xs b)
      _ ≤ _ := by rw [mass_scale, mass_cons, Int.natAbs_zero, zero_add, mass_cons, Nat.add_mul]; omega

theorem vanishes_of_packed_zero {b : ℕ} (l : List ℤ) (hb : mass l < b)
    (hv : atInt (b : ℤ) l = 0) (z : ℂ) : value z l = 0 := by
  induction l with
  | nil => simp [value]
  | cons x xs ih =>
    rw [mass_cons] at hb
    have hsmall : x.natAbs < b := by omega
    change x + (b : ℤ) * atInt b xs = 0 at hv
    have hd : (b : ℤ) ∣ x := ⟨-atInt b xs, by linarith⟩
    have hx : x = 0 := by
      by_contra h
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr h) (Int.natCast_dvd.mp hd)
      omega
    have hb0 : (b : ℤ) ≠ 0 := by omega
    have ht := ih (by omega) (by rw [hx, zero_add] at hv; exact (mul_eq_zero.mp hv).resolve_left hb0)
    simp [value, hx, ht]

theorem packed_identity {b : ℕ} (A B U V C : List ℤ)
    (hb : mass A * mass U + mass B * mass V + mass C < b)
    (hc : atInt b A * atInt b U + atInt b B * atInt b V = atInt b C) (z : ℂ) :
    value z A * value z U + value z B * value z V = value z C := by
  let l := add (add (mul A U) (mul B V)) (C.map ((-1 : ℤ)*·))
  have hm : mass l < b := by
    apply lt_of_le_of_lt (mass_add_le ..)
    have h1 := mass_add_le (mul A U) (mul B V)
    have h2 := mass_mul_le A U
    have h3 := mass_mul_le B V
    rw [mass_scale]
    simp only [Int.natAbs_neg, Int.natAbs_one, one_mul]
    omega
  have hval (w : ℂ) : value w l =
      value w A * value w U + value w B * value w V - value w C := by
    simp only [l, value_add, value_mul, value_scale]
    push_cast; ring
  have hz : atInt b l = 0 := by
    apply Int.cast_injective (α := ℂ)
    rw [int_value, hval, ← int_value, ← int_value, ← int_value, ← int_value, ← int_value]
    exact_mod_cast sub_eq_zero.mpr hc
  exact sub_eq_zero.mp ((hval z).symm.trans (vanishes_of_packed_zero l hm hz z))

def unpack (b : ℕ) : ℕ → ℤ → List ℤ
  | 0, _ => []
  | n+1, v =>
    let half := (b/2 : ℕ)
    let digit := (v + half) % (b : ℤ) - half
    digit :: unpack b n ((v - digit) / (b : ℤ))

end PiPrefix.Coeffs
