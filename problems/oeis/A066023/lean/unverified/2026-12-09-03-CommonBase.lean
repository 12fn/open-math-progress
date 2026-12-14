import Mathlib
namespace A066023Investigation

/-- The next exponent giving a multiple of b^d+1 is at least 3d. -/
lemma exponent_gap {b : ℤ} {d e : ℕ} (hb : 1 < b) (hd : 0 < d)
    (hde : d < e) (he : e < 3*d) : ¬ b^d+1 ∣ b^e+1 := by
  intro hdiv
  have hb0 : 0 < b := by omega
  have hbD : 1 < b^d := one_lt_pow₀ hb (by omega)
  by_cases he2 : e < 2*d
  · let r := e-d
    have hr0 : 0 < r := by dsimp [r]; omega
    have hrd : r < d := by dsimp [r]; omega
    have her : e=d+r := by dsimp [r]; omega
    have hsmall : b^r < b^d := pow_lt_pow_right₀ hb hrd
    have hpos : 1 < b^r := one_lt_pow₀ hb (by omega)
    have hdv : b^d+1 ∣ b^r-1 := by
      have hmul : b^d+1 ∣ b^r*(b^d+1) := dvd_mul_left _ _
      have ht := dvd_sub hmul hdiv
      have hh : b^r*(b^d+1)-(b^e+1)=b^r-1 := by rw [her,pow_add]; ring
      rwa [hh] at ht
    have := Int.le_of_dvd (by omega : 0 < b^r-1) hdv
    omega
  · let r := e-2*d
    have hrd : r < d := by dsimp [r]; omega
    have her : e=2*d+r := by dsimp [r]; omega
    have hsmall : b^r < b^d := pow_lt_pow_right₀ hb hrd
    have hpos : 0 < b^r := pow_pos hb0 _
    have hdv : b^d+1 ∣ b^r+1 := by
      have hmul : b^d+1 ∣ b^r*(b^d-1)*(b^d+1) := dvd_mul_left _ _
      have ht := dvd_sub hdiv hmul
      have hh : b^e+1-b^r*(b^d-1)*(b^d+1)=b^r+1 := by
        rw [her,pow_add, mul_comm 2 d,pow_mul]; ring
      rwa [hh] at ht
    have := Int.le_of_dvd (by omega : 0 < b^r+1) hdv
    omega

lemma common_base_exclusion {b d e : ℕ} (hb : 1 < b) (hd : 0 < d)
    (hde : d < e) (he : e < 3*d) : ¬ (b^d)^7+1 ∣ (b^e)^7+1 := by
  intro h
  have hh : (b:ℤ)^(7*d)+1 ∣ (b:ℤ)^(7*e)+1 := by
    norm_cast
    simpa [pow_mul,mul_comm] using h
  exact exponent_gap (by exact_mod_cast hb) (by omega) (by omega) (by omega) hh


lemma interior_multiplicatively_independent {n m : ℕ} (hn : 1 < n)
    (hl : n < m) (hu : m < n^3) (hroot : n^7+1 ∣ m^7+1)
    {r s : ℕ} (hr : 0 < r) (_hs : 0 < s) : n^r ≠ m^s := by
  intro heq
  obtain ⟨b,hbN,hbM⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl (Nat.ne_of_gt hr)) heq
  let d := s / r.gcd s
  let e := r / r.gcd s
  change n = b^d at hbN
  change m = b^e at hbM
  have hb : 1 < b := by
    by_contra! hh
    have hp := Nat.pow_le_pow_left hh d
    simp only [one_pow,← hbN] at hp
    omega
  have hb0 : 0 < b := by omega
  have hd : 0 < d := by
    by_contra! hh
    have hz : d=0 := Nat.eq_zero_of_le_zero hh
    simp [hz] at hbN
    omega
  have hde : d < e := by
    by_contra! hh
    have hp := Nat.pow_le_pow_right hb0 hh
    rw [← hbM,← hbN] at hp
    omega
  have he3 : e < 3*d := by
    by_contra! hh
    have hp := Nat.pow_le_pow_right hb0 hh
    have heN : b^(3*d) = n^3 := by rw [mul_comm 3 d,pow_mul,← hbN]
    rw [heN,← hbM] at hp
    omega
  apply common_base_exclusion hb hd hde he3
  simpa [hbN,hbM] using hroot

end A066023Investigation
#print axioms A066023Investigation.interior_multiplicatively_independent
