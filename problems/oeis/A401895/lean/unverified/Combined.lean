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

namespace A401895

theorem value_nonneg (s : List ℕ) : 0 ≤ value s := by unfold value; positivity

theorem value_lt_pow {s : List ℕ} (ok : ∀ d ∈ s, d < 10) : value s < (10 : ℤ)^s.length := by
  unfold value
  exact_mod_cast Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) ok

/-- A rotation congruence of a nonconstant word survives digit reversal. -/
theorem reverse_rotation_dvd {s : List ℕ} {k : ℕ} (hk : k ≤ s.length)
    (ok : ∀ d ∈ s, d < 10) (low : 0 < value s) (high : value s < (10 : ℤ)^s.length-1)
    (dvd : (10 : ℤ)^s.length-1 ∣ (10^k-1)*value s) :
    (10 : ℤ)^s.length-1 ∣ (10^k-1)*value s.reverse := by
  let a := s.take (s.length-k)
  let b := s.drop (s.length-k)
  have ab : a ++ b = s := List.take_append_drop .. 
  have len : a.length+b.length = s.length := by rw [← List.length_append,ab]
  have bk : b.length = k := by simp [b]; omega
  have h := rotation_mod a b
  rw [len,bk,ab] at h
  have kmod : 10^k*value s ≡ value s [ZMOD (10 : ℤ)^s.length-1] := by
    apply Int.modEq_iff_dvd.mpr
    obtain ⟨c,hc⟩ := dvd
    exact ⟨-c, by linear_combination -hc⟩
  have rot := h.trans kmod
  have perm : (b++a).Perm s := ab ▸ List.perm_append_comm
  have rl := perm.length_eq
  have bl := value_nonneg (b++a)
  have bh := value_lt_pow (fun d hd => ok d (perm.mem_iff.mp hd))
  rw [rl] at bh
  have same : value (b++a) = value s := by
    apply sub_eq_zero.mp
    by_contra hn
    have bound : |value (b++a) - value s| < (10 : ℤ)^s.length-1 := abs_lt.mpr (by omega)
    have dv := (dvd_abs _ _).mpr (Int.modEq_iff_dvd.mp rot.symm)
    exact (not_le_of_gt bound) (Int.le_of_dvd (abs_pos.mpr hn) dv)
  have ba := Nat.ofDigits_inj_of_len_eq (by decide : 1 < 10) rl
      (fun d hd => ok d (perm.mem_iff.mp hd)) ok (by unfold value at same; exact_mod_cast same)
  have r := rotation_mod a.reverse b.reverse
  have r1 : a.reverse ++ b.reverse = s.reverse := by simpa using congrArg List.reverse ba
  have r2 : b.reverse ++ a.reverse = s.reverse := by simpa using congrArg List.reverse ab
  rw [List.length_reverse, List.length_reverse, len, bk, r1, r2] at r
  convert Int.modEq_iff_dvd.mp r using 1
  ring

def nines (s : List ℕ) : List ℕ := s.map (fun d => 9-d)

theorem value_nines {s : List ℕ} (ok : ∀ d ∈ s, d < 10) :
    value (nines s) = (10 : ℤ)^s.length-1-value s := by
  induction s with
  | nil => simp [nines,value]
  | cons d t ih =>
    have hd := ok d (by simp)
    have ht := ih (fun z hz => ok z (by simp [hz]))
    have d9 : ((9-d : ℕ):ℤ) = 9-d := by omega
    simp only [nines, List.map_cons, value, Nat.ofDigits_cons, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, List.length_cons, pow_succ, d9] at ht ⊢
    linear_combination 10*ht

theorem nines_reverse (s : List ℕ) : (nines s).reverse = nines s.reverse := by
  simp [nines]

theorem nines_ok {s : List ℕ} : ∀ d ∈ nines s, d < 10 := by
  intro d hd
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hd
  omega

private theorem value_cons (d : ℕ) (s : List ℕ) : value (d::s) = d+10*value s := by
  simp [value, Nat.ofDigits_cons]

private theorem value_reverse_cons (d : ℕ) (s : List ℕ) :
    value (d::s).reverse = value s.reverse + 10^s.length*d := by
  rw [List.reverse_cons, value_append]
  simp [value]

/-- A period modulo 10^L+1 transfers to a shifted mirror. -/
theorem plus_period_transfer {s : List ℕ} (ok : ∀ d ∈ s, d < 10)
    (unit : value s % 10 ≠ 0)
    {k : ℕ} (hk : k ≤ 2*s.length)
    (dvd : (10 : ℤ)^s.length+1 ∣ (10^k-1)*value s) :
    (10 : ℤ)^s.length+1 ∣ (10^k-1)*(10*value s.reverse+11) := by
  cases s with
  | nil => simp [value] at unit
  | cons d s =>
    let Q : ℤ := 10^(d::s).length
    let P : ℤ := 10^s.length
    let x := value (d::s)
    let y := value (d::s).reverse
    have qp : Q = 10*P := by dsimp [Q,P]; ring
    have ppos : 0 < P := by dsimp [P]; positivity
    have qpos : 1 < Q := by omega
    have dp : 0 < d := by
      by_contra! he
      have hd : d = 0 := by omega
      rw [value_cons] at unit
      simp [hd] at unit
    let a := (d-1)::s
    have aok : ∀ z ∈ a, z < 10 := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · have := ok d (by simp)
        omega
      · exact ok z (by simp [hz])
    have alen : a.length = (d::s).length := rfl
    have ca : ((d-1:ℕ):ℤ) = (d:ℤ)-1 := by omega
    have av : value a = x-1 := by
      dsimp only [a,x]
      rw [value_cons, value_cons, ca]
      ring
    have ar : value a.reverse = y-P := by
      dsimp only [a,y,P]
      rw [value_reverse_cons, value_reverse_cons, ca]
      ring
    let w := nines a ++ a
    have wl : w.length = 2*(d::s).length := by simp [w, nines, alen, two_mul]
    have small : ∀ z ∈ w, z < 10 := by
      intro z hz
      rcases List.mem_append.mp hz with h | h
      · exact nines_ok z h
      · exact aok z h
    have wv : value w = (Q-1)*x := by
      dsimp only [w]
      rw [value_append, value_nines aok, av]
      simp only [nines, List.length_map, alen]
      change Q-1-(x-1)+Q*(x-1) = _
      ring
    have wr : value w.reverse = (Q-1)*(Q+P-y) := by
      dsimp only [w]
      rw [List.reverse_append, nines_reverse, value_append,
        value_nines (fun z hz => aok z (List.mem_reverse.mp hz)), ar, List.length_reverse,alen]
      change y-P+Q*(Q-1-(y-P)) = _
      ring
    have wp : (10:ℤ)^w.length = Q^2 := by rw [wl, Nat.mul_comm 2, pow_mul]
    have xpos : 0 < x := by
      dsimp only [x]
      rw [value_cons]
      have := value_nonneg s
      omega
    have xhi : x < Q := value_lt_pow ok
    obtain ⟨t,ht⟩ := dvd
    change (10^k-1)*x = (Q+1)*t at ht
    have wd : (10:ℤ)^w.length-1 ∣ (10^k-1)*value w := by
      refine ⟨t,?_⟩
      rw [wp,wv]
      linear_combination (Q-1)*ht
    have pos : 0 < value w := by rw [wv]; exact mul_pos (by omega) xpos
    have high : value w < (10:ℤ)^w.length-1 := by
      rw [wp,wv]
      nlinarith only [mul_lt_mul_of_pos_left xhi (sub_pos.mpr qpos), qpos]
    obtain ⟨i,hi⟩ := reverse_rotation_dvd (wl ▸ hk) small pos high wd
    rw [wp,wr] at hi
    have cancel : (10^k-1)*(Q+P-y) = (Q+1)*i := by
      apply mul_left_cancel₀ (show Q-1 ≠ 0 by omega)
      linear_combination hi
    change Q+1 ∣ (10^k-1)*(10*y+11)
    refine ⟨11*(10^k-1)-10*i,?_⟩
    linear_combination -10*cancel - (10^k-1)*qp

/-- If a full factor of Q+1 divides both x and 10y+11 then its
complementary divisor cannot be small. -/
theorem plus_factor_bound {Q F g x y : ℤ} (hf : 0 < F) (hg : 0 < g)
    (factor : Q+1 = g*F) (pos : 0 < x) (lt : x < Q+1)
    (prod : 3*x*y+2 = 2*Q^2) (dx : F ∣ x) (dy : F ∣ 10*y+11) :
    F < 40*g := by
  obtain ⟨m,hm⟩ := dx
  obtain ⟨n,hn⟩ := dy
  have mpos : 0 < m := pos_of_mul_pos_right (hm ▸ pos) hf.le
  have mlt : m < g := by
    apply lt_of_mul_lt_mul_left (a:=F) _ hf.le
    rw [← hm,mul_comm F g,← factor]
    exact lt
  have cancel : 3*m*y = 2*(Q-1)*g := by
    apply mul_left_cancel₀ (ne_of_gt hf)
    linear_combination prod - 3*y*hm + 2*(Q-1)*factor
  have divi : F ∣ 40*g-33*m := by
    refine ⟨20*g^2-3*m*n,?_⟩
    linear_combination 10*cancel - 3*m*hn + 20*g*factor
  have bound := Int.le_of_dvd (by omega : 0 < 40*g-33*m) divi
  omega

end A401895

namespace A401895

private theorem alternating_factor {T : ℤ} (j : ℕ) :
    T^(2*j+1)+1 = (T+1)*(1+(T-1)*T*∑ i ∈ Finset.range j, (T^2)^i) := by
  have sum := geom_sum_mul (T^2) j
  rw [pow_succ,pow_mul]
  linear_combination -T*sum

/-- Cancellation of T²−1 against T^(2j+1)+1 leaves the alternating
geometric sum. It is 1 modulo T−1. -/
private theorem alternating_dvd {T z : ℤ} (ht : 0 < T) (j : ℕ)
    (h : T^(2*j+1)+1 ∣ (T^2-1)*z) :
    (1+(T-1)*T*∑ i ∈ Finset.range j, (T^2)^i) ∣ z := by
  let S := ∑ i ∈ Finset.range j, (T^2)^i
  let F := 1+(T-1)*T*S
  obtain ⟨v,hv⟩ := h
  rw [alternating_factor j] at hv
  have hc : (T-1)*z=F*v := by
    apply mul_left_cancel₀ (show T+1 ≠ 0 by omega)
    dsimp only [F,S]
    linear_combination hv
  refine ⟨z-T*S*v,?_⟩
  change z=F*(z-T*S*v)
  calc
    z = F*z-T*S*((T-1)*z) := by dsimp only [F]; ring
    _ = F*(z-T*S*v) := by rw [hc]; ring

/-- For a decimal solution of length L ≥ 6, the multiplier 10^(2r)−1
cannot yield a period modulo 10^L+1 if L/r is an odd integer ≥ 3. -/
theorem no_odd_quotient_period {s : List ℕ} (ok : ∀ d ∈ s, d < 10)
    (unit : value s % 10 ≠ 0) (leng : 6 ≤ s.length)
    (prod : 3*value s*value s.reverse+2 = 2*10^(2*s.length))
    {r j : ℕ} (hr : 0 < r) (hj : 0 < j) (decomp : s.length = r*(2*j+1)) :
    ¬ ((10 : ℤ)^s.length+1 ∣ (10^(2*r)-1)*value s) := by
  intro hx
  have le : 2*r ≤ 2*s.length := by rw [decomp]; nlinarith
  have hy := plus_period_transfer ok unit le hx
  let T : ℤ := 10^r
  let S := ∑ i ∈ Finset.range j, (T^2)^i
  let F := 1+(T-1)*T*S
  have tp : 10 ≤ T := by
    simpa [T] using pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 10) hr
  have qidentity : (10:ℤ)^s.length = T^(2*j+1) := by rw [decomp,pow_mul]
  have t2 : (10:ℤ)^(2*r) = T^2 := by rw [mul_comm 2 r,pow_mul]
  rw [qidentity,t2] at hx hy
  have sx := alternating_dvd (by omega : 0 < T) j hx
  have sy := alternating_dvd (by omega : 0 < T) j hy
  have S1 : 1 ≤ S := by
    have h := Finset.single_le_sum (f := fun i => (T^2)^i)
      (fun i (_: i ∈ Finset.range j) => by positivity) (Finset.mem_range.mpr hj)
    simpa [S] using h
  have tprod : 0 ≤ (T-1)*T := mul_nonneg (by omega) (by omega)
  have fp : 0 < F := by
    dsimp only [F]
    have h := mul_nonneg tprod (by omega : 0 ≤ S)
    omega
  have xp : 0 < value s := by
    have hx0 := value_nonneg s
    by_contra! hn
    have hz : value s = 0 := by omega
    exact unit (by rw [hz]; decide)
  have xh : value s < T^(2*j+1)+1 := by have := value_lt_pow ok; rw [qidentity] at this; omega
  have hp : 3*value s*value s.reverse+2 = 2*(T^(2*j+1))^2 := by
    rwa [mul_comm 2 s.length,pow_mul,qidentity] at prod
  have fb : F < 40*(T+1) := plus_factor_bound fp (by omega) (alternating_factor j) xp xh hp sx sy
  have need : 40*(T+1) ≤ F := by
    by_cases j1 : j=1
    · have lr : 2 ≤ r := by subst j; omega
      have big : 100 ≤ T := by
        exact pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 10) lr
      have h := mul_le_mul_of_nonneg_left S1 tprod
      dsimp only [F]
      nlinarith only [h, (mul_nonneg (show 0 ≤ T-100 by omega) (show 0 ≤ T by omega)),big]
    · have j2 : 1 < j := by omega
      have h := Finset.single_le_sum (f := fun i => (T^2)^i)
        (fun i (_: i ∈ Finset.range j) => by positivity) (Finset.mem_range.mpr j2)
      have s100 : 100 ≤ S := by simp only [pow_one] at h; change 100 ≤ ∑ i ∈ _, _; nlinarith
      have b := mul_le_mul_of_nonneg_left s100 tprod
      dsimp only [F]
      nlinarith only [b, (mul_nonneg (show 0 ≤ T-10 by omega) (show 0 ≤ T by omega)), tp]
  omega

end A401895

namespace A401895

private theorem linear_period_gcd {M x : ℤ} {a b : ℕ}
    (ha : M ∣ ((10:ℤ)^a-1)*x) (hb : M ∣ ((10:ℤ)^b-1)*x) :
    M ∣ ((10:ℤ)^(a.gcd b)-1)*x := by
  have cast (k : ℕ) : ((10^k-1:ℕ):ℤ) = (10:ℤ)^k-1 := by
    rw [Int.natCast_sub (Nat.one_le_pow k 10 (by decide))]
    norm_cast
  let A : ℕ := 10^a-1
  let B : ℕ := 10^b-1
  have bez := Nat.gcd_eq_gcd_ab A B
  have g : A.gcd B = 10^(a.gcd b)-1 := Nat.pow_sub_one_gcd_pow_sub_one .. 
  rw [g,cast,show (A:ℤ) = 10^a-1 from cast a,show (B:ℤ) = 10^b-1 from cast b] at bez
  rw [bez,add_mul]
  simpa only [mul_right_comm _ _ x] using dvd_add (ha.mul_right (A.gcdA B)) (hb.mul_right (A.gcdB B))

private theorem no_half_period {s : List ℕ} (ok : ∀ d ∈ s, d < 10)
    (unit : value s % 10 ≠ 0) (pos : 0 < s.length) :
    ¬ ((10 : ℤ)^s.length+1 ∣ (10^s.length-1)*value s) := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  let t := (5:ℤ)*10^r
  have Q : (10:ℤ)^s.length = 2*t := by rw [hr,pow_succ]; dsimp only [t]; ring
  intro h
  rw [Q] at h
  obtain ⟨k,hk⟩ := h
  have d : 2*t+1 ∣ value s := by
    refine ⟨value s-t*(value s-k),?_⟩
    linear_combination t*hk
  have vx := value_nonneg s
  have xp : 0 < value s := by
    by_contra! hn
    have zero : value s = 0 := by omega
    exact unit (by rw [zero]; decide)
  have hle := Int.le_of_dvd xp d
  have lt := value_lt_pow ok
  omega

private theorem no_proper_divisor_period {s : List ℕ} (ok : ∀ d ∈ s, d < 10)
    (unit : value s % 10 ≠ 0) (leng : 6 ≤ s.length)
    (prod : 3*value s*value s.reverse+2 = 2*10^(2*s.length))
    {k : ℕ} (kp : 0 < k) (lt : k < 2*s.length) (div : k ∣ 2*s.length) :
    ¬ ((10 : ℤ)^s.length+1 ∣ (10^k-1)*value s) := by
  intro period
  obtain ⟨c,hc⟩ := div
  have c2 : 2 ≤ c := by
    by_contra! h
    interval_cases c <;> simp_all
  rcases Nat.even_or_odd c with even | odd
  · obtain ⟨u,hu⟩ := even
    have decomp : s.length = k*u := by
      rw [hu,Nat.mul_add] at hc
      omega
    have fact := geom_sum_mul ((10:ℤ)^k) u
    apply no_half_period ok unit (by omega)
    have e : (10:ℤ)^s.length-1 = ((10:ℤ)^k)^u-1 := by rw [decomp,pow_mul]
    rw [e,←fact,mul_assoc,mul_comm]
    exact period.mul_right _
  · obtain ⟨j,hj⟩ := odd
    have ke : Even k := by
      have e : Even (k*c) := hc ▸ even_two_mul s.length
      rcases Nat.even_mul.mp e with h | h
      · exact h
      · obtain ⟨a,ha⟩ := h; omega
    obtain ⟨r,hr⟩ := ke
    have decomp : s.length = r*(2*j+1) := by
      rw [hr,hj,Nat.add_mul] at hc
      omega
    rw [show k=2*r by omega] at period
    exact no_odd_quotient_period ok unit leng prod (by omega) (by omega) decomp period

/-- The rational value x/(10^L+1) of either decimal factor has full
multiplicative period 2L. -/
theorem plus_full_period {s : List ℕ} (ok : ∀ d ∈ s, d < 10)
    (unit : value s % 10 ≠ 0) (leng : 6 ≤ s.length)
    (prod : 3*value s*value s.reverse+2 = 2*10^(2*s.length))
    {k : ℕ} (kp : 0 < k) (lt : k < 2*s.length) :
    ¬ ((10 : ℤ)^s.length+1 ∣ (10^k-1)*value s) := by
  intro per
  have all : (10 : ℤ)^s.length+1 ∣ (10^(2*s.length)-1)*value s := by
    refine ⟨(10^s.length-1)*value s,?_⟩
    rw [Nat.mul_comm 2,pow_mul]; ring
  exact no_proper_divisor_period ok unit leng prod (Nat.gcd_pos_of_pos_left _ kp)
    (lt_of_le_of_lt (Nat.gcd_le_left _ kp) lt) (Nat.gcd_dvd_right ..) (linear_period_gcd per all)

end A401895

namespace A401895

/-- Three exact factor pairs cannot share both outer thirds if the first
factor exceeds half the full scale and is coprime to the block radix. -/
theorem no_three_completions {q x₁ x₂ x₃ y₁ y₂ y₃ a b c d : ℤ}
    (qpos : 0 < q) (ap : 0 < a) (bp : 0 < b) (width : a+b < q)
    (xlarge : q^3 ≤ 2*x₂) (ypos : 0 < y₁) (ysmall : y₁ < q^3)
    (cop : IsCoprime q (x₂*x₃))
    (g1 : x₂ = x₁+q*a) (g2 : x₃ = x₂+q*b)
    (g3 : y₁ = y₂+q*c) (g4 : y₂ = y₃+q*d)
    (h12 : x₁*y₁ = x₂*y₂) (h23 : x₂*y₂ = x₃*y₃) : False := by
  have ac : x₂*c = y₁*a := by
    apply mul_left_cancel₀ qpos.ne'
    linear_combination h12 + y₁*g1 - x₂*g3
  have bd : x₃*d = y₂*b := by
    apply mul_left_cancel₀ qpos.ne'
    linear_combination h23 + y₂*g2 - x₃*g4
  have rel : x₂*x₃*(b*c-a*d) = q*y₁*a*b*(a+b) := by
    linear_combination (x₃*b+q*a*b)*ac - x₂*a*bd + y₁*a*b*g2 + x₂*a*b*g3
  have dvd : q ∣ b*c-a*d := by
    apply cop.dvd_of_dvd_mul_left
    exact ⟨y₁*a*b*(a+b),by rw [rel];ring⟩
  have x₂p : 0 < x₂ := by
    have : 0 < q^3 := by positivity
    omega
  have x₃p : 0 < x₃ := by rw [g2]; positivity
  have dp : 0 < b*c-a*d := by
    apply pos_of_mul_pos_right (a:=x₂*x₃) _ (by positivity)
    rw [rel]; positivity
  have bigger := Int.le_of_dvd dp dvd
  have low : x₂*x₃ ≤ y₁*a*b*(a+b) := by
    apply le_of_mul_le_mul_left (a:=q) _ qpos
    calc
      q*(x₂*x₃) ≤ (b*c-a*d)*(x₂*x₃) := mul_le_mul_of_nonneg_right bigger (by positivity)
      _ = q*(y₁*a*b*(a+b)) := by linear_combination rel
  have ab : 4*a*b ≤ (a+b)^2 := by nlinarith only [sq_nonneg (a-b)]
  have bs : 4*a*b*(a+b) ≤ (a+b)^3 := by
    have := mul_le_mul_of_nonneg_right ab (show 0 ≤ a+b by omega)
    linarith only [this]
  have bs2 : 4*a*b*(a+b) < q^3 := bs.trans_lt (pow_lt_pow_left₀ width (by omega) (by decide))
  have ub := (mul_lt_mul_of_pos_right bs2 ypos).trans (mul_lt_mul_of_pos_left ysmall (by positivity : 0 < q^3))
  have x3large : q^3 ≤ 2*x₃ := by
    have : 0 < q*b := by positivity
    omega
  have lb := mul_le_mul xlarge x3large (by positivity) (by positivity)
  nlinarith only [lb,ub,low]

end A401895


namespace A401895.Prefix

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ab3c0e38b9ca5763f4f08210db83dd76c86b73a5/reductions/oeis-a401895.R1.H3.R1.lean#L31 (via LTS Wiki)
lemma ends (s : List ℕ) (small : ∀ x ∈ s, x < 10) (k : ℕ) (hk : k ≤ s.length) :
    let a := Nat.ofDigits 10 (s.take k)
    let A := Nat.ofDigits 10 (s.take k).reverse
    let P := 10 ^ (s.length - k)
    Nat.ofDigits 10 s ≡ a [MOD 10^k] ∧
      A * P ≤ Nat.ofDigits 10 s.reverse ∧ Nat.ofDigits 10 s.reverse < (A+1)*P := by
  dsimp only
  let u := s.take k
  let v := s.drop k
  have hu : u.length = k := List.length_take_of_le hk
  have hv : v.length = s.length - k := List.length_drop
  have split : s = u ++ v := (List.take_append_drop k s).symm
  have forward := congrArg (Nat.ofDigits (10 : ℕ)) split
  rw [Nat.ofDigits_append, hu] at forward
  have backward := congrArg (fun w : List ℕ => Nat.ofDigits 10 w.reverse) split
  rw [List.reverse_append, Nat.ofDigits_append, List.length_reverse, hv] at backward
  have tail := Nat.ofDigits_lt_base_pow_length (b := 10) (l := v.reverse) (by decide)
    (fun x hx => small x (List.mem_of_mem_drop (List.mem_reverse.mp hx)))
  rw [List.length_reverse, hv] at tail
  constructor
  · change Nat.ofDigits 10 s % 10^k = Nat.ofDigits 10 u % 10^k
    rw [forward, Nat.add_mul_mod_self_left]
  · change Nat.ofDigits 10 u.reverse * _ ≤ _ ∧ _ < (Nat.ofDigits 10 u.reverse + 1) * _
    rw [backward, Nat.add_mul, one_mul, Nat.mul_comm (Nat.ofDigits 10 u.reverse)]
    omega


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ab3c0e38b9ca5763f4f08210db83dd76c86b73a5/reductions/oeis-a401895.R1.H3.R1.lean#L57 (via LTS Wiki)
lemma prefix_tests (B P x y u v a b : ℕ) (hp : 0 < P) (eqn : 3*x*y+2 = 2*(B*P)^2)
    (hx : u*P ≤ x) (hx' : x < (u+1)*P) (hy : v*P ≤ y) (hy' : y < (v+1)*P)
    (ha : y ≡ a [MOD B]) (hb : x ≡ b [MOD B]) :
    3*u*v < 2*B^2 ∧ 2*B^2 ≤ 3*(u+1)*(v+1) ∧ (3*a*b+2) % B = 0 := by
  have h₁ := Nat.mul_le_mul hx hy
  have h₂ := Nat.mul_lt_mul_of_lt_of_lt hx' hy'
  have lower : (3*u*v)*P^2 < (2*B^2)*P^2 := by nlinarith only [h₁, eqn]
  have upper : (2*B^2)*P^2 ≤ (3*(u+1)*(v+1))*P^2 := by nlinarith only [h₂, eqn]
  refine ⟨Nat.lt_of_mul_lt_mul_right lower, Nat.le_of_mul_le_mul_right upper (by positivity : 0 < P^2), ?_⟩
  have hc : 3*x*y+2 ≡ 3*a*b+2 [MOD B] := by
    simpa only [Nat.mul_right_comm 3 y x] using (((ha.mul_left 3).mul hb).add_right 2)
  rw [eqn] at hc
  apply Nat.mod_eq_zero_of_dvd
  apply Nat.modEq_zero_iff_dvd.mp
  apply hc.symm.trans
  apply Nat.modEq_zero_iff_dvd.mpr
  exact dvd_mul_of_dvd_right ((dvd_mul_right B P).trans (dvd_pow_self _ (by decide : 2 ≠ 0))) 2


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ab3c0e38b9ca5763f4f08210db83dd76c86b73a5/reductions/oeis-a401895.R1.H3.R1.lean#L75 (via LTS Wiki)
lemma prefix_extend (s : List ℕ) (k : ℕ) (hk : k < s.length) :
    Nat.ofDigits 10 (s.take (k+1)).reverse = 10*Nat.ofDigits 10 (s.take k).reverse + s[k] ∧
    Nat.ofDigits 10 (s.take (k+1)) = Nat.ofDigits 10 (s.take k) + 10^k*s[k] := by
  rw [List.take_succ_eq_append_getElem hk, List.reverse_append]
  constructor
  · simp [Nat.ofDigits_cons, Nat.add_comm]
  · rw [Nat.ofDigits_append, List.length_take_of_le hk.le, Nat.ofDigits_singleton]


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ab3c0e38b9ca5763f4f08210db83dd76c86b73a5/reductions/oeis-a401895.R1.H3.R1.lean#L101 (via LTS Wiki)
lemma forced_digit {B a b c d : ℕ} (hB : 0 < B) (h10 : 10 ∣ B)
    (ha : a % 10 = 7) (hb : b % 10 = 8) (hd : d < 10)
    (fine : (3*(a+B*c)*(b+B*d)+2) % (10*B) = 0) :
    d = (9*((3*a*b+2)/B+4*c)) % 10 := by
  let t := (3*a*b+2)/B
  have fine' : 10*B ∣ 3*(a+B*c)*(b+B*d)+2 := Nat.dvd_of_mod_eq_zero fine
  have expand : 3*(a+B*c)*(b+B*d)+2 =
      (3*a*b+2) + B*(3*b*c+3*a*d+3*B*c*d) := by ring
  rw [expand] at fine'
  have coarse : B ∣ 3*a*b+2 :=
    (Nat.dvd_add_iff_left (dvd_mul_right B _)).mpr ((dvd_mul_left B 10).trans fine')
  have ht : B*t = 3*a*b+2 := Nat.mul_div_cancel' coarse
  have hsum : 10 ∣ t+3*b*c+3*a*d+3*B*c*d := by
    apply Nat.dvd_of_mul_dvd_mul_left hB
    convert fine' using 1
    · ring
    · rw [← ht]; ring
  obtain ⟨w, hw⟩ := h10
  let i := a/10
  let j := b/10
  have hai : a = 10*i+7 := by dsimp [i]; omega
  have hbj : b = 10*j+8 := by dsimp [j]; omega
  have split : t+3*b*c+3*a*d+3*B*c*d =
      t+4*c+d+10*(3*j*c+2*c+3*i*d+2*d+3*w*c*d) := by rw [hai,hbj,hw]; ring
  rw [split] at hsum
  change d = 9*(t+4*c)%10
  omega


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ab3c0e38b9ca5763f4f08210db83dd76c86b73a5/reductions/oeis-a401895.R1.H3.R1.lean#L129 (via LTS Wiki)
lemma first_digit {s : List ℕ} {d : ℕ} (small : ∀ z ∈ s, z < 10)
    (hd : 0 < d) (he : Nat.ofDigits 10 s % 10 = d) : s.take 1 = [d] := by
  cases s with
  | nil => simp at he; omega
  | cons c t =>
    have hc := small c (by simp)
    rw [Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc] at he
    simp [he]



structure Edge where
  u : ℕ
  v : ℕ
  a : ℕ
  b : ℕ
deriving DecidableEq, Repr

def edge (s : List ℕ) (k : ℕ) : Edge :=
  ⟨Nat.ofDigits 10 (s.take k).reverse, Nat.ofDigits 10 (s.reverse.take k).reverse,
   Nat.ofDigits 10 (s.take k), Nat.ofDigits 10 (s.reverse.take k)⟩

def next (q : ℕ) (p : Edge) : List Edge :=
  let cap := 2*(10*q)^2
  let carry := (3*p.a*p.b+2)/q
  (List.range 10).filterMap fun c =>
    let d := 9*(carry+4*c)%10
    let u := 10*p.u+c
    let v := 10*p.v+d
    if 3*u*v < cap && cap ≤ 3*(u+1)*(v+1) then
      some ⟨u,v,p.a+q*c,p.b+q*d⟩ else none

theorem edge_ok {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    (k : ℕ) (hk : k ≤ s.length) :
    let p := edge s k
    3*p.u*p.v < 2*(10^k)^2 ∧ 2*(10^k)^2 ≤ 3*(p.u+1)*(p.v+1) ∧
      (3*p.a*p.b+2)%(10^k) = 0 := by
  obtain ⟨ha,hu,hu'⟩ := ends s small k hk
  have back := ends s.reverse (fun d hd => small d (List.mem_reverse.mp hd)) k (by simpa using hk)
  simp only [List.reverse_reverse, List.length_reverse] at back
  obtain ⟨hb,hv,hv'⟩ := back
  apply prefix_tests (10^k) (10^(s.length-k)) _ _ _ _ _ _ (by positivity) _ hu hu' hv hv' ha hb
  rwa [← pow_add, Nat.add_sub_of_le hk, ← pow_mul, Nat.mul_comm s.length 2]

theorem edge_mem_next {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    {k : ℕ} (positive : 0 < k) (hk : k < s.length) :
    edge s (k+1) ∈ next (10^k) (edge s k) := by
  have hkr : k < s.reverse.length := by simpa using hk
  let c := s[k]
  let d := s.reverse[k]
  let q := 10^k
  let p := edge s k
  have hc : c < 10 := small c (List.getElem_mem ..)
  have hd : d < 10 := small d (List.mem_reverse.mp (List.getElem_mem ..))
  have extn : edge s (k+1) = ⟨10*p.u+c,10*p.v+d,p.a+q*c,p.b+q*d⟩ := by
    obtain ⟨h₁,h₂⟩ := prefix_extend s k hk
    obtain ⟨h₃,h₄⟩ := prefix_extend s.reverse k hkr
    simp [edge, p, q, c, d, h₁, h₂, h₃, h₄]
  have valid := edge_ok small product (k+1) hk
  rw [extn] at valid
  simp only [pow_succ' (10 : ℕ) k] at valid
  have dq : 10 ∣ q := dvd_pow_self _ positive.ne'
  have a7 : p.a % 10 = 7 := Eq.trans ((ends s small k hk.le).1.of_dvd dq).symm h7
  have b8 : p.b % 10 = 8 :=
    Eq.trans ((ends s.reverse (fun z hz => small z (List.mem_reverse.mp hz)) k hkr.le).1.of_dvd dq).symm h8
  have forced := forced_digit (by positivity : 0 < (10:ℕ)^k) dq a7 b8 hd valid.2.2
  rw [extn]
  apply List.mem_filterMap.mpr
  refine ⟨c, List.mem_range.mpr hc, ?_⟩
  change (if decide (3*(10*p.u+c)*(10*p.v+_) < _) && decide (_ ≤ 3*(10*p.u+c+1)*(10*p.v+_+1))
    then some _ else none) = some _
  rw [← forced]
  simp only [valid.1, valid.2.1, decide_true, Bool.and_self, if_true]
  rfl


def seed : Edge := ⟨7,8,7,8⟩

def frontier : ℕ → List Edge
  | 0 => [seed]
  | j+1 => (frontier j).flatMap (next (10^(j+1)))

theorem edge_mem {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length)) :
    ∀ j, j+1 ≤ s.length → edge s (j+1) ∈ frontier j := by
  intro j
  induction j with
  | zero =>
    intro _
    have x := first_digit small (by decide) h7
    have y := first_digit (fun d hd => small d (List.mem_reverse.mp hd)) (by decide) h8
    simp [frontier, seed, edge, x, y]
  | succ j ih =>
    intro hj
    exact List.mem_flatMap.mpr ⟨_, ih (by omega), edge_mem_next small h7 h8 product (by omega) hj⟩

def terminal (q : ℕ) (p : Edge) : Bool :=
  p.u == p.b && 3*p.u*p.v+2 == 2*q^2

/-- This test also detects a solution whose width ends inside the search. -/
def alive : ℕ → ℕ → Edge → Bool
  | 0, _, _ => true
  | fuel+1, q, p => terminal q p || (next q p).any (alive fuel (10*q))

theorem alive_of_solution {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    (fuel k : ℕ) (hk : 0 < k) (len : k ≤ s.length) :
    alive fuel (10^k) (edge s k) = true := by
  induction fuel generalizing k with
  | zero => rfl
  | succ f ih =>
    simp only [alive, Bool.or_eq_true]
    rcases len.eq_or_lt with eq | lt
    · left
      subst k
      have tk : s.reverse.take s.length = s.reverse := List.take_of_length_le (by simp)
      simp only [terminal, edge, List.take_length, tk,
        List.reverse_reverse, beq_self_eq_true, Bool.true_and, beq_iff_eq]
      simpa only [List.length_reverse, ← pow_mul, mul_comm s.length 2] using product
    · right
      apply List.any_eq_true.mpr
      refine ⟨_, edge_mem_next small h7 h8 product hk lt, ?_⟩
      simpa only [pow_succ' (10 : ℕ)] using ih (k+1) (by omega) lt

def pureBlocks : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | r+1, u, v =>
    ((u%1000000 == 0 || u%1000000 == 777000) &&
     (v%1000000 == 0 || v%1000000 == 858000)) &&
      pureBlocks r (u/1000000) (v/1000000)

/-- A finite certificate can be used at any longer input width. -/
theorem pure_of_certificate {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    (j r fuel : ℕ) (len : j+1 ≤ s.length)
    (cert : ∀ p ∈ frontier j, pureBlocks r p.u p.v = false →
      alive fuel (10^(j+1)) p = false) :
    pureBlocks r (edge s (j+1)).u (edge s (j+1)).v = true := by
  cases h : pureBlocks r (edge s (j+1)).u (edge s (j+1)).v with
  | true => rfl
  | false =>
    have no := cert _ (edge_mem small h7 h8 product j len) h
    exact Bool.noConfusion (no.symm.trans (alive_of_solution small h7 h8 product fuel _ (by omega) len))


structure Frame where
  depth : ℕ
  edges : List Edge
deriving DecidableEq, Repr

def advance (f : Frame) : Option Frame :=
  let q := 10^f.depth
  if f.edges.any (terminal q) then none
  else some ⟨f.depth+1,f.edges.flatMap (next q)⟩

def runSteps : ℕ → Option Frame → Option Frame
  | 0, f => f
  | n+1, f => runSteps n (f.bind advance)

theorem runSteps_add (a b : ℕ) (f : Option Frame) :
    runSteps (a+b) f = runSteps b (runSteps a f) := by
  induction a generalizing f with
  | zero => simp [runSteps]
  | succ a ih => rw [Nat.succ_add, runSteps, runSteps, ih]

def badFrame (j r : ℕ) : Frame :=
  ⟨j+1,(frontier j).filter fun p => !(pureBlocks r p.u p.v)⟩

theorem pure_of_run {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    (j r fuel k : ℕ) (len : j+1 ≤ s.length)
    (check : runSteps fuel (some (badFrame j r)) = some ⟨k, []⟩) :
    pureBlocks r (edge s (j+1)).u (edge s (j+1)).v = true := by
  let valid (g : Option Frame) := ∀ f, g = some f →
    0 < f.depth ∧ f.depth ≤ s.length ∧ edge s f.depth ∈ f.edges
  have step {g} (h : valid g) : valid (g.bind advance) := by
    intro t ht
    cases g with
    | none => simp at ht
    | some f =>
      obtain ⟨pos, le, mem⟩ := h f rfl
      simp only [Option.bind_some, advance] at ht
      split at ht
      · contradiction
      · rename_i miss
        cases ht
        have lt : f.depth < s.length := by
          by_contra hn
          have eq : f.depth = s.length := by omega
          have end_hit : terminal (10^f.depth) (edge s f.depth) = true := by
            rw [eq]
            have tk : s.reverse.take s.length = s.reverse := List.take_of_length_le (by simp)
            simp only [terminal, edge, List.take_length, tk, List.reverse_reverse,
              beq_self_eq_true, Bool.true_and, beq_iff_eq]
            simpa only [← pow_mul, Nat.mul_comm s.length 2] using product
          exact miss (List.any_eq_true.mpr ⟨_,mem,end_hit⟩)
        exact ⟨by simp, lt, List.mem_flatMap.mpr
          ⟨_, mem, edge_mem_next small h7 h8 product pos lt⟩⟩
  have many (n) {g} (h : valid g) : valid (runSteps n g) := by
    induction n generalizing g with
    | zero => exact h
    | succ n ih => exact ih (step h)
  by_contra! hn
  have start : valid (some (badFrame j r)) := by
    intro f eq
    cases eq
    exact ⟨by simp [badFrame], len, List.mem_filter.mpr
      ⟨edge_mem small h7 h8 product j len, by simpa [badFrame] using hn⟩⟩
  have last := many fuel start _ check
  exact List.not_mem_nil last.2.2

end A401895.Prefix


namespace A401895.Prefix

structure Interval where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving Repr, DecidableEq

/-- Find two adjacent Farey fractions strictly bracketing the closed interval
[(center-2)/scale, (center+2)/scale]. Each jump takes all available mediants
on the same side. The return value is checked by integer comparisons. -/
def bracket (center scale : ℤ) : ℕ → Interval → Interval
  | 0, e => e
  | steps+1, e =>
    let p := (e.a+e.c)*scale
    if p < (center-2)*(e.b+e.d) then
      let j := ((center-2)*e.b-e.a*scale-1)/(e.c*scale-(center-2)*e.d)
      bracket center scale steps ⟨e.a+j*e.c,e.b+j*e.d,e.c,e.d⟩
    else if (center+2)*(e.b+e.d) < p then
      let j := (e.c*scale-(center+2)*e.d-1)/((center+2)*e.b-e.a*scale)
      bracket center scale steps ⟨e.a,e.b,e.c+j*e.a,e.d+j*e.b⟩
    else e

def separated (center scale bound : ℤ) (e : Interval) : Bool :=
  decide (0 < e.b ∧ 0 < e.d ∧ e.c*e.b-e.a*e.d = 1 ∧
    e.a*scale < (center-2)*e.b ∧ (center+2)*e.d < e.c*scale ∧ bound ≤ e.b+e.d)

theorem denominator_bound {center scale bound num den : ℤ} {e : Interval}
    (check : separated center scale bound e = true)
    (pos : 0 < den) (scalePos : 0 < scale)
    (lo : (center-2)*den ≤ scale*num) (hi : scale*num ≤ (center+2)*den) :
    bound ≤ den := by
  obtain ⟨hb,hd,unimod,left,right,large⟩ := of_decide_eq_true check
  have l : e.a*den < e.b*num := by
    apply lt_of_mul_lt_mul_left (a := scale)
    · calc
        scale*(e.a*den) = (e.a*scale)*den := by ring
        _ < ((center-2)*e.b)*den := mul_lt_mul_of_pos_right left pos
        _ = ((center-2)*den)*e.b := by ring
        _ ≤ (scale*num)*e.b := mul_le_mul_of_nonneg_right lo hb.le
        _ = scale*(e.b*num) := by ring
    · exact scalePos.le
  have r : e.d*num < e.c*den := by
    apply lt_of_mul_lt_mul_left (a := scale)
    · calc
        scale*(e.d*num) = (scale*num)*e.d := by ring
        _ ≤ ((center+2)*den)*e.d := mul_le_mul_of_nonneg_right hi hd.le
        _ = ((center+2)*e.d)*den := by ring
        _ < (e.c*scale)*den := mul_lt_mul_of_pos_right right pos
        _ = scale*(e.c*den) := by ring
    · exact scalePos.le
  have l1 : 1 ≤ e.b*num-e.a*den := by omega
  have r1 : 1 ≤ e.c*den-e.d*num := by omega
  have l2 := mul_le_mul_of_nonneg_right l1 hd.le
  have r2 := mul_le_mul_of_nonneg_right r1 hb.le
  have det := congrArg (· * den) unimod
  nlinarith only [large,l2,r2,det]

/-- Leading and trailing digits simultaneously approximate the same rational
number when the denominator is a divisor of a neighboring power of ten. -/
theorem two_ends_ratio {q p x u z a b sign : ℤ}
    (hp : 1 ≤ p) (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
    (sg : sign = 1 ∨ sign = -1)
    (low : x ≡ z [ZMOD q]) (left : u*p ≤ x) (right : x < (u+1)*p)
    (ratio : b*x = a*(q*p-sign)) :
    ∃ t : ℤ, (q*z+sign*u-2)*b ≤ q^2*t ∧ q^2*t ≤ (q*z+sign*u+2)*b := by
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp low
  refine ⟨a*p+b*v, ?_⟩
  have hs : -b ≤ sign*a ∧ sign*a ≤ b := by rcases sg with rfl | rfl <;> constructor <;> linarith
  have l0 := mul_le_mul_of_nonneg_left left hb.le
  have r0 := mul_lt_mul_of_pos_left right hb
  have l1 : -(2*b) ≤ q*a-u*b := by
    by_contra! neg
    have n := mul_lt_mul_of_pos_right neg (show 0 < p by omega)
    nlinarith only [n, hb, ratio,l0,hs.1,mul_le_mul_of_nonneg_left hp hb.le]
  have r1 : q*a-u*b ≤ 2*b := by
    by_contra! pos
    have n := mul_lt_mul_of_pos_right pos (show 0 < p by omega)
    nlinarith only [n,hb,ratio,r0,hs.2,mul_le_mul_of_nonneg_left hp hb.le]
  have he : q^2*(a*p+b*v)-(q*z+sign*u)*b = sign*(q*a-u*b) := by
    linear_combination -q*ratio - q*b*hv
  rcases sg with rfl | rfl <;> constructor <;> linarith only [he,l1,r1]


def pairChecks (q bound : ℤ) (u z : ℕ) : Bool :=
  ([1,-1] : List ℤ).all fun sign =>
    let center := q*z+sign*u
    separated center (q^2) bound (bracket center (q^2) 1200 ⟨0,1,1,1⟩)

def edgeChecks (q bound : ℤ) (p : Edge) : Bool :=
  pairChecks q bound p.u p.b && pairChecks q bound p.v p.a

theorem pairChecks_sound {q p x a b bound sign : ℤ} {u z : ℕ}
    (checked : pairChecks q bound u z = true)
    (qpos : 0 < q) (ppos : 1 ≤ p)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) (sg : sign = 1 ∨ sign = -1)
    (low : x ≡ z [ZMOD q]) (left : u*p ≤ x) (right : x < (u+1)*p)
    (ratio : b*x = a*(q*p-sign)) : bound ≤ b := by
  have mem : sign ∈ ([1,-1] : List ℤ) := by simpa using sg
  have proof := List.all_eq_true.mp checked sign mem
  obtain ⟨t,lo,hi⟩ := two_ends_ratio ppos ha hab hb sg low left right ratio
  exact denominator_bound proof hb (by positivity) lo hi

theorem denominator_from_edges {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    {j : ℕ} (len : j+1 ≤ s.length) {bound : ℤ}
    (check : (frontier j).all (edgeChecks (10^(j+1)) bound) = true)
    (x a b sign : ℤ)
    (orientation : x = (Nat.ofDigits 10 s : ℕ) ∨ x = (Nat.ofDigits 10 s.reverse : ℕ))
    (hb : 0 < b) (ha : 0 ≤ a) (sg : sign = 1 ∨ sign = -1)
    (ratio : b*x = a*(10^s.length-sign)) : bound ≤ b := by
  let k := j+1
  let f := edge s k
  let P : ℕ := 10^(s.length-k)
  let Q : ℕ := 10^k
  have Qpos : 0 < (Q : ℤ) := by dsimp [Q]; positivity
  have Ppos : 1 ≤ (P : ℤ) := by
    have h : 0 < P := by dsimp [P]; positivity
    omega
  have pwr : (Q : ℤ)*P = (10 : ℤ)^s.length := by
    dsimp [Q, P]
    rw [← pow_add, Nat.add_sub_of_le len]
  have xlt (w : List ℕ) (sz : w.length = s.length) (ok : ∀ d ∈ w, d < 10) :
      ((Nat.ofDigits 10 w : ℕ) : ℤ) < 10^s.length := by
    rw [← sz]
    exact_mod_cast Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) ok
  have small' : ∀ d ∈ s.reverse, d < 10 := fun d hd => small d (List.mem_reverse.mp hd)
  have xBound : x < 10^s.length := by
    rcases orientation with rfl | rfl
    · exact xlt _ rfl small
    · exact xlt _ List.length_reverse small'
  have lenpos : 0 < s.length := by omega
  have qp : 10 ≤ (10 : ℤ)^s.length := by
    simpa using pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 10) lenpos
  have hab : a ≤ b := by
    by_contra! h
    have bd : x ≤ 10^s.length-sign := by rcases sg with rfl | rfl <;> omega
    have positive : 0 < (10 : ℤ)^s.length-sign := by rcases sg with rfl | rfl <;> omega
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left bd hb.le))
      ((mul_lt_mul_of_pos_right h positive).trans_eq ratio.symm)
  rw [← pwr] at ratio
  have seen := List.all_eq_true.mp check f (edge_mem small h7 h8 product j len)
  have both := Bool.and_eq_true_iff.mp seen
  obtain ⟨lo1,lb1,ub1⟩ := ends s small k len
  have ends' := ends s.reverse small' k (by simpa only [List.length_reverse] using len)
  simp only [List.reverse_reverse, List.length_reverse] at ends'
  obtain ⟨lo2,lb2,ub2⟩ := ends'
  have cv (a z : ℕ) (hz : a ≡ z [MOD Q]) : (a : ℤ) ≡ z [ZMOD (Q : ℤ)] :=
    Int.natCast_modEq_iff.mpr hz
  rcases orientation with rfl | rfl
  · apply pairChecks_sound both.2 Qpos Ppos ha hab hb sg (cv _ _ lo1) _ _ ratio
    · exact_mod_cast lb2
    · exact_mod_cast ub2
  · apply pairChecks_sound both.1 Qpos Ppos ha hab hb sg (cv _ _ lo2) _ _ ratio
    · exact_mod_cast lb1
    · exact_mod_cast ub1

end A401895.Prefix

namespace A401895.Prefix
open Lean Elab Command

private def edgeTerm (p : Edge) : CommandElabM (TSyntax `term) :=
  `(Edge.mk $(quote p.u) $(quote p.v) $(quote p.a) $(quote p.b))

private def frameTerm (f : Frame) : CommandElabM (TSyntax `term) := do
  let entries ← f.edges.toArray.mapM edgeTerm
  `(Frame.mk $(quote f.depth) [$[$entries],*])

/-- Evaluate the proposed intermediate frames, then have the kernel check
each transition. The final equality follows by transitivity. -/
private def certifyRun (width blocks maxNodes : Nat) : CommandElabM Unit := do
  let name (stem : String) (i : Nat) := mkIdent (.mkSimple (stem ++ toString width ++ "_" ++ toString i))
  let j := width-1
  let mut current := badFrame j blocks
  let mut counter := 0
  let mut state := name "prefixFrame" counter
  let mut chain := name "prefixChain" counter
  let initial ← frameTerm current
  elabCommand (← `(private def $state : Frame := $initial))
  elabCommand (← `(private theorem $chain :
    runSteps 0 (some (badFrame $(quote j) $(quote blocks))) = some $state := by decide +kernel))
  let mut total := 0
  while !current.edges.isEmpty do
    let mut step := 0
    let mut cost := 0
    while step == 0 || (cost + current.edges.length ≤ maxNodes && !current.edges.isEmpty) do
      cost := cost + current.edges.length
      let some child := advance current | throwError "a terminal state was reached at {current.depth}"
      current := child
      step := step+1
    counter := counter+1
    let childName := name "prefixFrame" counter
    let stepName := name "prefixStep" counter
    let nextChain := name "prefixChain" counter
    let record ← frameTerm current
    elabCommand (← `(private def $childName : Frame := $record))
    elabCommand (← `(private theorem $stepName :
      runSteps $(quote step) (some $state) = some $childName := by decide +kernel))
    elabCommand (← `(private theorem $nextChain :
      runSteps $(quote (total+step)) (some (badFrame $(quote j) $(quote blocks))) = some $childName := by
        rw [show $(quote (total+step)) = $(quote total) + $(quote step) by decide,
          runSteps_add, ($chain:term), ($stepName:term)]))
    state := childName
    chain := nextChain
    total := total+step
  let result := mkIdent (.mkSimple ("purityCheck" ++ toString width))
  elabCommand (← `(theorem $result :
    runSteps $(quote total) (some (badFrame $(quote j) $(quote blocks))) =
      some ⟨$(quote current.depth), []⟩ := $chain))

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
run_cmd certifyRun 120 20 1200

end A401895.Prefix
#print axioms A401895.Prefix.purityCheck120

namespace A401895.Prefix
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
theorem denominatorCheck120 : (frontier 119).all (edgeChecks (10^120) (10^118)) = true := by
  decide +kernel
end A401895.Prefix
#print axioms A401895.Prefix.denominatorCheck120

namespace A401895.Prefix

/-- In any candidate of at least 120 digits, the initial twenty fixed-width
blocks of either factor belong to its corresponding two-element alphabet. -/
theorem pure120 {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (prod : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    (len : 120 ≤ s.length) :
    pureBlocks 20 (edge s 120).u (edge s 120).v = true :=
  pure_of_run small h7 h8 prod 119 20 1032 1152 len purityCheck120

/-- For either factor, each denominator relative to 10^L−1 or 10^L+1
must contain at least 119 decimal digits. -/
theorem denominator120 {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (prod : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    (len : 120 ≤ s.length) (x a b sign : ℤ)
    (orientation : x = (Nat.ofDigits 10 s : ℕ) ∨ x = (Nat.ofDigits 10 s.reverse : ℕ))
    (hb : 0 < b) (ha : 0 ≤ a) (sg : sign = 1 ∨ sign = -1)
    (ratio : b*x = a*(10^s.length-sign)) : 10^118 ≤ b :=
  denominator_from_edges small h7 h8 prod (j := 119) len denominatorCheck120 x a b sign
    orientation hb ha sg ratio

end A401895.Prefix

#print axioms A401895.all_sixes_distinct_substrings
#print axioms A401895.plus_full_period
#print axioms A401895.no_three_completions
#print axioms A401895.Prefix.pure120
#print axioms A401895.Prefix.denominator120
