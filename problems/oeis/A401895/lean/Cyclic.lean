import Mathlib

namespace A401895

/-- The decimal value in little-endian order, viewed as an integer. -/
def value (s : List ℕ) : ℤ := (Nat.ofDigits 10 s : ℕ)

theorem value_append (u v : List ℕ) :
    value (u ++ v) = value u + 10 ^ u.length * value v := by
  simp [value, Nat.ofDigits_append]

theorem rotation_mod (a b : List ℕ) :
    value (b ++ a) ≡ 10 ^ b.length * value (a ++ b)
      [ZMOD (10 : ℤ) ^ (a.length + b.length) - 1] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨value b, ?_⟩
  rw [value_append, value_append, pow_add]
  ring

theorem rotated_multiple {s t : List ℕ} (h : s.IsRotated t) :
    ∃ m : ℤ, value t ≡ m * value s [ZMOD (10 : ℤ) ^ s.length - 1] := by
  obtain ⟨k, hk, rfl⟩ := List.isRotated_iff_mod.mp h
  refine ⟨10 ^ (s.drop k).length, ?_⟩
  rw [List.rotate_eq_drop_append_take hk]
  have e : (s.take k).length + (s.drop k).length = s.length := by simp; omega
  simpa only [List.take_append_drop, e] using rotation_mod (s.take k) (s.drop k)

theorem product_mod {s : List ℕ}
    (h : 3 * value s * value s.reverse + 2 = 2 * 10 ^ (2 * s.length)) :
    3 * value s * value s.reverse ≡ 0 [ZMOD (10 : ℤ) ^ s.length - 1] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-2 * (10 ^ s.length + 1), ?_⟩
  rw [two_mul s.length, pow_add] at h
  linear_combination -h

theorem rotated_product_mod {s u v : List ℕ}
    (hw : 3 * value s * value s.reverse + 2 = 2 * 10 ^ (2 * s.length))
    (hu : s.IsRotated u) (hv : s.reverse.IsRotated v) :
    3 * value u * value v ≡ 0 [ZMOD (10 : ℤ) ^ s.length - 1] := by
  obtain ⟨a, ha⟩ := rotated_multiple hu
  obtain ⟨b, hb⟩ := rotated_multiple hv
  rw [List.length_reverse] at hb
  calc
    3 * value u * value v ≡ 3 * (a * value s) * (b * value s.reverse) [ZMOD _] :=
      ((Int.ModEq.refl (3 : ℤ)).mul ha).mul hb
    _ = (a*b) * (3 * value s * value s.reverse) := by ring
    _ ≡ (a*b) * 0 [ZMOD _] := (product_mod hw).mul_left _
    _ = 0 := by ring


/-- If two rotations share a block, the remaining two blocks obey this
divisibility condition, irrespective of the position of the common block. -/
theorem common_block_dvd {s u v c : List ℕ}
    (hw : 3 * value s * value s.reverse + 2 = 2 * 10 ^ (2 * s.length))
    (hu : s.IsRotated (u ++ c)) (hv : s.IsRotated (v ++ c)) :
    (10 : ℤ) ^ s.length - 1 ∣
      3 * (value u - value v) * (value u.reverse - value v.reverse) := by
  have hr {a : List ℕ} (ha : s.IsRotated (a ++ c)) :
      s.reverse.IsRotated (a.reverse ++ c.reverse) := by
    apply List.IsRotated.trans _ List.isRotated_append
    simpa only [List.reverse_append] using ha.reverse
  have hlen : u.length = v.length := by
    have e := hu.symm.trans hv
    simpa using e.perm.length_eq
  have h₁ := (rotated_product_mod hw hu (hr hu)).sub (rotated_product_mod hw hu (hr hv))
  have h₂ := (rotated_product_mod hw hv (hr hu)).sub (rotated_product_mod hw hv (hr hv))
  have h := Int.modEq_iff_dvd.mp (h₂.sub h₁)
  simp only [value_append, List.length_reverse, hlen] at h
  convert h using 1
  ring

theorem abs_value_sub_lt {u v : List ℕ} (hlen : u.length = v.length)
    (hu : ∀ d ∈ u, d < 10) (hv : ∀ d ∈ v, d < 10) :
    |value u - value v| < (10 : ℤ) ^ u.length := by
  have up (a : List ℕ) (ha : ∀ d ∈ a, d < 10) : value a < 10 ^ a.length := by
    unfold value
    exact_mod_cast Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) ha
  have u0 : 0 ≤ value u := by unfold value; positivity
  have v0 : 0 ≤ value v := by unfold value; positivity
  have uu := up u hu
  have vv := up v hv
  rw [← hlen] at vv
  exact abs_lt.mpr (by constructor <;> omega)

/-- A strict-majority common cyclic block determines the rest of its rotation. -/
theorem majority_block_unique {s u v c : List ℕ}
    (small : ∀ d ∈ s, d < 10)
    (hw : 3 * value s * value s.reverse + 2 = 2 * 10 ^ (2 * s.length))
    (hu : s.IsRotated (u ++ c)) (hv : s.IsRotated (v ++ c))
    (large : u.length < c.length) : u = v := by
  have len := hu.perm.length_eq
  have len' := hv.perm.length_eq
  simp only [List.length_append] at len len'
  have uv : u.length = v.length := by omega
  have ok {a : List ℕ} (h : s.IsRotated (a ++ c)) : ∀ d ∈ a, d < 10 :=
    fun d hd => small d (h.mem_iff.mpr (List.mem_append_left _ hd))
  have revok {a : List ℕ} (h : s.IsRotated (a ++ c)) : ∀ d ∈ a.reverse, d < 10 :=
    fun d hd => ok h d (List.mem_reverse.mp hd)
  have hb := abs_value_sub_lt uv (ok hu) (ok hv)
  have hb' := abs_value_sub_lt (by simpa using uv : u.reverse.length = v.reverse.length)
    (revok hu) (revok hv)
  rw [List.length_reverse] at hb'
  have lower : (10 : ℤ) ^ (2*u.length+1) ≤ 10 ^ s.length :=
    pow_le_pow_right₀ (by decide) (by omega)
  rw [pow_succ, two_mul u.length, pow_add] at lower
  have bound : |3*(value u-value v)*(value u.reverse-value v.reverse)| <
      (10 : ℤ)^s.length - 1 := by
    rw [abs_mul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 3)]
    have hprod := mul_lt_mul_of_nonneg_of_pos hb hb' (abs_nonneg _) (by positivity)
    have pos : 0 < (10 : ℤ)^u.length := by positivity
    nlinarith only [hprod, lower, abs_nonneg (value u - value v), sq_nonneg ((10 : ℤ)^u.length)]
  have zero : 3*(value u-value v)*(value u.reverse-value v.reverse) = 0 := by
    by_contra h
    have dvd := (dvd_abs _ _).mpr (common_block_dvd hw hu hv)
    exact (not_le_of_gt bound) (Int.le_of_dvd (abs_pos.mpr h) dvd)
  rcases mul_eq_zero.mp zero with h | h
  · have hval : value u = value v := by rcases mul_eq_zero.mp h with h | h <;> omega
    exact Nat.ofDigits_inj_of_len_eq (by decide : 1 < 10) uv (ok hu) (ok hv) (by unfold value at hval; exact_mod_cast hval)
  · have hval : value u.reverse = value v.reverse := sub_eq_zero.mp h
    have he := Nat.ofDigits_inj_of_len_eq (by decide : 1 < 10)
      (by simpa using uv : u.reverse.length = v.reverse.length)
      (revok hu) (revok hv) (by unfold value at hval; exact_mod_cast hval)
    simpa using congrArg List.reverse he


/-- The least positive rotation fixing a nonempty word divides its length. -/
theorem period_of_fixed_rotation {s : List ℕ} {k : ℕ}
    (hk : 0 < k) (hk' : k < s.length) (fix : s.rotate k = s) :
    ∃ p, 0 < p ∧ p < s.length ∧ p ∣ s.length ∧ s.rotate p = s := by
  have ex : ∃ p : ℕ, 0 < p ∧ s.rotate p = s := ⟨k, hk, fix⟩
  let p := Nat.find ex
  have hp := Nat.find_spec ex
  change 0 < p ∧ s.rotate p = s at hp
  refine ⟨p, hp.1, lt_of_le_of_lt (Nat.find_min' ex ⟨hk, fix⟩) hk', ?_, hp.2⟩
  have multiples (i : ℕ) : s.rotate (p*i) = s := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.mul_succ, ← List.rotate_rotate, ih, hp.2]
  apply Nat.dvd_of_mod_eq_zero
  by_contra hn
  have split : p*(s.length/p) + s.length%p = s.length := by
    rw [Nat.add_comm, Nat.mod_add_div]
  have rem : s.rotate (s.length % p) = s := by
    conv_lhs => arg 1; rw [← multiples (s.length/p)]
    rw [List.rotate_rotate, split, List.rotate_length]
  have ge := Nat.find_min' ex ⟨Nat.pos_of_ne_zero hn, rem⟩
  exact (Nat.not_le.mpr (Nat.mod_lt _ hp.1)) ge

theorem fixed_rotation_dvd {s : List ℕ} {k : ℕ} (hk : k ≤ s.length) (fix : s.rotate k = s) :
    (10 : ℤ)^s.length - 1 ∣ (10^k-1) * value s := by
  let a := s.take k
  let b := s.drop k
  have split : a ++ b = s := List.take_append_drop .. 
  have flip : b ++ a = s := (List.rotate_eq_drop_append_take hk).symm.trans fix
  have h := Int.modEq_iff_dvd.mp (rotation_mod b a)
  have len : b.length + a.length = s.length := by simp [a, b]; omega
  have ak : a.length = k := List.length_take_of_le hk
  rw [len, ak, flip, split] at h
  convert h using 1
  ring

theorem reverse_fixed_rotation {s : List ℕ} {k : ℕ} (hk : k ≤ s.length) (fix : s.rotate k = s) :
    s.reverse.rotate k = s.reverse := by
  let a := s.take k
  let b := s.drop k
  have split : a ++ b = s := List.take_append_drop ..
  have flip : b ++ a = s := (List.rotate_eq_drop_append_take hk).symm.trans fix
  have e : a.reverse ++ b.reverse = s.reverse := by simpa using congrArg List.reverse flip
  have e' : b.reverse ++ a.reverse = s.reverse := by simpa using congrArg List.reverse split
  have ak : a.reverse.length = k := by simp [a, hk]
  calc
    s.reverse.rotate k = (a.reverse ++ b.reverse).rotate a.reverse.length := by rw [e, ak]
    _ = b.reverse ++ a.reverse := List.rotate_append_length_eq _ _
    _ = s.reverse := e'


/-- Repetition of a block would force both factors to be divisible by a
geometric sum that is too large to divide twice the neighboring factor. -/
theorem no_common_geometric_factor {B x y : ℤ} {m : ℕ} (hB : 10 ≤ B) (hm : 2 ≤ m)
    (hx : B^m-1 ∣ (B-1)*x) (hy : B^m-1 ∣ (B-1)*y) :
    3*x*y+2 ≠ 2*(B^m)^2 := by
  intro prod
  let S := ∑ i ∈ Finset.range m, B^i
  have geom : S*(B-1) = B^m-1 := geom_sum_mul _ _
  have pos : 0 < S := by
    dsimp [S]
    apply Finset.sum_pos
    · intro i hi
      exact pow_pos (by omega) _
    · exact Finset.nonempty_range_iff.mpr (by omega)
  have cancel {z : ℤ} (h : B^m-1 ∣ (B-1)*z) : S ∣ z := by
    obtain ⟨t, ht⟩ := h
    refine ⟨t, ?_⟩
    apply mul_left_cancel₀ (show B-1 ≠ 0 by omega)
    rw [ht, ← geom]
    ring
  obtain ⟨a, rfl⟩ := cancel hx
  obtain ⟨b, rfl⟩ := cancel hy
  have qeq : B^m = S*(B-1)+1 := by omega
  rw [qeq] at prod
  have large : S ∣ 4*(B-1) := by
    refine ⟨3*a*b - 2*(B-1)^2, ?_⟩
    apply mul_left_cancel₀ (ne_of_gt pos)
    linear_combination -prod
  have upper := Int.le_of_dvd (by omega : 0 < 4*(B-1)) large
  by_cases hm2 : m = 2
  · subst m
    have S2 : S = 1+B := by simp [S, Finset.sum_range_succ]
    have d8 : S ∣ 8 := by
      obtain ⟨w, hw⟩ := large
      exact ⟨4-w, by rw [mul_sub, ← hw]; omega⟩
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 8) d8
    omega
  · have two : 2 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    have low : B^2 ≤ S := Finset.single_le_sum
      (f := fun i => B^i) (fun i _ => pow_nonneg (by omega) i) two
    nlinarith [sq_nonneg (B-10)]

/-- Every nontrivial decimal rotation changes a word satisfying the sixes equation. -/
theorem no_fixed_rotation {s : List ℕ}
    (hw : 3 * value s * value s.reverse + 2 = 2 * 10 ^ (2 * s.length))
    {k : ℕ} (hk : 0 < k) (hk' : k < s.length) : s.rotate k ≠ s := by
  intro fixed
  obtain ⟨p, pp, pl, ⟨m, hm⟩, hp⟩ := period_of_fixed_rotation hk hk' fixed
  have mm : 2 ≤ m := by
    by_contra! h
    interval_cases m <;> simp_all
  have big : (10 : ℤ) ≤ 10^p := by
    simpa using pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 10) (show 1 ≤ p by omega)
  have one := fixed_rotation_dvd pl.le hp
  have two := fixed_rotation_dvd (by simpa using pl.le) (reverse_fixed_rotation pl.le hp)
  rw [List.length_reverse] at two
  rw [hm, pow_mul] at one two
  apply no_common_geometric_factor big mm one two
  rw [← pow_mul (10 : ℤ) p m, ← hm, pow_two, ← pow_add, ← two_mul]
  exact hw


/-- Distinct rotations have distinct high substrings once the high part
contains a strict majority of the digits. -/
theorem injective_majority_suffix {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (hw : 3 * value s * value s.reverse + 2 = 2 * 10 ^ (2 * s.length))
    {j : ℕ} (hj : 2*j < s.length) :
    Function.Injective (fun i : Fin s.length => (s.rotate i.val).drop j) := by
  have ordered {a b : ℕ} (ab : a < b) (bl : b < s.length)
      (eq : (s.rotate a).drop j = (s.rotate b).drop j) : False := by
    let c := (s.rotate a).drop j
    let u := (s.rotate a).take j
    let v := (s.rotate b).take j
    have au : u ++ c = s.rotate a := List.take_append_drop .. 
    have bv : v ++ c = s.rotate b := by simp only [v, c, eq, List.take_append_drop]
    have common := majority_block_unique small hw
      (show s.IsRotated (u++c) from ⟨a,au.symm⟩)
      (show s.IsRotated (v++c) from ⟨b,bv.symm⟩)
      (show u.length < c.length by simp [u, c]; omega)
    have same : s.rotate a = s.rotate b := by rw [← au, ← bv, common]
    have fixed : s.rotate (b-a) = s := by
      apply List.rotate_injective a
      change (s.rotate (b-a)).rotate a = s.rotate a
      rw [List.rotate_rotate, Nat.sub_add_cancel ab.le, same]
    exact no_fixed_rotation hw (by omega : 0 < b-a) (by omega) fixed
  intro i k h
  apply Fin.ext
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ordered lt k.isLt h
  · exact ordered gt i.isLt h.symm

theorem sixes_equation_of_digits (s : List ℕ)
    (h : Nat.digits 10 (Nat.ofDigits 10 s * Nat.ofDigits 10 s.reverse) =
      List.replicate (2*s.length) 6) :
    3 * value s * value s.reverse + 2 = 2 * 10 ^ (2 * s.length) := by
  have expand (k : ℕ) : 3 * Nat.ofDigits 10 (List.replicate k 6) + 2 = 2*10^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
      omega
  have hval := congrArg (Nat.ofDigits (10 : ℕ)) h
  rw [Nat.ofDigits_digits] at hval
  have hh := expand (2*s.length)
  rw [← hval, ← Nat.mul_assoc] at hh
  unfold value
  exact_mod_cast hh

theorem all_sixes_distinct_substrings (n : ℕ)
    (h : Nat.digits 10 (n * Nat.ofDigits 10 (Nat.digits 10 n).reverse) =
      List.replicate (2*(Nat.digits 10 n).length) 6)
    (j : ℕ) (short : 2*j < (Nat.digits 10 n).length) :
    Function.Injective (fun i : Fin (Nat.digits 10 n).length =>
      ((Nat.digits 10 n).rotate i.val).drop j) := by
  apply injective_majority_suffix (fun _ hd => Nat.digits_lt_base (by decide) hd) _ short
  exact sixes_equation_of_digits _ (by simpa only [Nat.ofDigits_digits] using h)

end A401895
