import Mathlib

namespace FourSquares13

section Field
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

lemma square_factor_of_product_neg_one (hn : ¬IsSquare (-1 : K))
    {x y : K} (h : x * y = -1) : IsSquare x ∨ IsSquare y := by
  by_contra! hb
  have a := quadraticChar_neg_one_iff_not_isSquare.mpr hb.1
  have b := quadraticChar_neg_one_iff_not_isSquare.mpr hb.2
  have c := quadraticChar_neg_one_iff_not_isSquare.mpr hn
  rw [← h, map_mul, a, b] at c
  norm_num at c

lemma square_or_neg_square (hn : ¬IsSquare (-1 : K)) (x : K) :
    IsSquare x ∨ IsSquare (-x) := by
  by_cases hx : x = 0
  · simp [hx]
  exact (square_factor_of_product_neg_one hn (x := x) (y := (-x)⁻¹)
    (by rw [inv_neg, mul_neg, mul_inv_cancel₀ hx])).imp_right (fun h => by simpa only [inv_inv] using h.inv)

lemma square_parameter (hn : ¬IsSquare (-1 : K)) (h2 : (2 : K) ≠ 0)
    (c : K) (hc : c ≠ 0) : ∃ a : K, (IsSquare (2:K) → a ≠ 0) ∧ ¬IsSquare (1 + (c * (a ^ 2 - 1)) ^ 2) := by
  classical
  by_contra! h
  let S := Finset.univ.image (fun x : K => x ^ 2)
  have hz : 0 ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
  let f := fun t : K => 1 + (t - t⁻¹) / (2 * c)
  have cover : ∀ a ∈ S, (IsSquare (2:K) → a ≠ 0) → a ∈ (S.erase 0).image f := by
    intro a ha ha0
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
    let b := c * (x ^ 2 - 1)
    obtain ⟨r, hr⟩ := h x (fun h2' hx => ha0 h2' (by rw [hx]; simp))
    change 1 + b ^ 2 = r * r at hr
    have hm : (b + r) * (b - r) = -1 := by linear_combination hr
    have ht : ∃ t u : K, IsSquare t ∧ t * u = -1 ∧ t + u = 2 * b := by
      rcases square_factor_of_product_neg_one hn hm with hp | hp
      · exact ⟨_, _, hp, hm, by ring⟩
      · exact ⟨_, _, hp, (mul_comm _ _).trans hm, by ring⟩
    obtain ⟨t, u, ⟨y, hy⟩, hmul, hadd⟩ := ht
    have ht0 : t ≠ 0 := left_ne_zero_of_mul (hmul ▸ neg_ne_zero.mpr one_ne_zero : t * u ≠ 0)
    have hi : t⁻¹ = -u := by
      apply inv_eq_of_mul_eq_one_right
      rw [mul_neg, hmul, neg_neg]
    refine Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr ⟨ht0, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨y, Finset.mem_univ _, by rw [hy, sq]⟩
    · unfold f
      rw [hi, sub_neg_eq_add, hadd]
      dsimp [b]
      field_simp
      ring
  have sub : S ⊆ (S.erase 0).image f := by
    intro a ha
    by_cases ha0 : IsSquare (2:K) → a ≠ 0
    · exact cover a ha ha0
    push Not at ha0
    obtain ⟨⟨x,hx⟩,rfl⟩ := ha0
    have hmem : (2:K) ∈ S := Finset.mem_image.mpr
      ⟨x, Finset.mem_univ _, by rw [sq]; exact hx.symm⟩
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp (cover 2 hmem (fun _ => h2))
    obtain ⟨ht0,hts⟩ := Finset.mem_erase.mp ht
    obtain ⟨y,-,hy⟩ := Finset.mem_image.mp hts
    refine Finset.mem_image.mpr ⟨t⁻¹, Finset.mem_erase.mpr ⟨inv_ne_zero ht0, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨y⁻¹, Finset.mem_univ _, by rw [inv_pow, hy]⟩
    · unfold f at he ⊢
      rw [inv_inv]
      linear_combination -he
  exact (Finset.card_erase_lt_of_mem hz).not_ge
    ((Finset.card_le_card sub).trans Finset.card_image_le)
end Field

def dir {R : Type*} [CommSemiring R] (u s : R) := (2 * u ^ 2) ^ 2 + 2 * (s * (u + 2 * s)) ^ 2

lemma prime_direction {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ u s r : ZMod p, r ≠ 0 ∧ u+4*s ≠ 0 ∧ r ^ 2 + dir u s = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    have hlt : 2 < p := lt_of_le_of_ne hp.out.two_le hp2.symm
    exact_mod_cast (show ((2 : ℕ) : ZMod p) ≠ 0 by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) hlt)
  by_cases h4 : p % 4 ≠ 3
  · obtain ⟨a, ha⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr h4
    have ha0 : a ≠ 0 := by intro e; simp [e] at ha
    refine ⟨1, 0, 2*a, mul_ne_zero h2 ha0, by simp, ?_⟩
    unfold dir
    linear_combination -4 * ha
  push Not at h4
  by_cases h3 : p % 8 = 3
  · obtain ⟨a, ha⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).mpr (.inr h3)
    have ha0 : a ≠ 0 := by intro e; simp [e, h2] at ha
    refine ⟨0, 1, 2*a, mul_ne_zero h2 ha0, ?_, ?_⟩
    · rw [zero_add, mul_one, show (4:ZMod p) = 2^2 by norm_num]; exact pow_ne_zero _ h2
    unfold dir
    linear_combination -4 * ha
  obtain ⟨a, ha⟩ := (ZMod.exists_sq_eq_two_iff hp2).mpr (.inr (by omega))
  have ha0 : a ≠ 0 := by intro e; simp [e, h2] at ha
  have hn : ¬IsSquare (-1 : ZMod p) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  have h16 : (16 : ZMod p) ≠ 0 := by
    rw [show (16 : ZMod p) = 2 ^ 4 by norm_num]; exact pow_ne_zero _ h2
  have h4' : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 ^ 2 by norm_num]; exact pow_ne_zero _ h2
  obtain ⟨x, hx0, hx⟩ := square_parameter hn h2 (a/16) (div_ne_zero ha0 h16)
  obtain ⟨y, hy⟩ := (square_or_neg_square hn _).resolve_left hx
  have hy0 : y ≠ 0 := by
    intro e
    rw [e, zero_mul, neg_eq_zero] at hy
    exact hx ⟨0, by rw [hy, zero_mul]⟩
  refine ⟨1, (x-1)/4, 2*y, mul_ne_zero h2 hy0, ?_, ?_⟩
  · rw [mul_div_cancel₀ _ h4', add_sub_cancel]
    exact hx0 ⟨a,ha⟩
  unfold dir
  field_simp at hy ⊢
  linear_combination -4 * hy + 4 * (x^2-1)^2 * ha

lemma nat_prime_direction {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ u s r : ℕ, ¬ p ∣ r ∧ p ∣ r ^ 2 + dir u s * (u+4*s)^2 := by
  obtain ⟨u,s,r,h0,hu,h⟩ := prime_direction hp2
  refine ⟨u.val, s.val, (r*(u+4*s)).val, ?_, ?_⟩
  · rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
    exact mul_ne_zero h0 hu
  · rw [← ZMod.natCast_eq_zero_iff]
    simp only [dir, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      ZMod.natCast_zmod_val]
    unfold dir at h
    linear_combination (u+4*s)^2 * h

lemma lift_root {p D r : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hr : ¬p ∣ r) (h : p ∣ r ^ 2 + D) (e : ℕ) :
    ∃ t : ℕ, ¬ p ∣ t ∧ p ^ (e + 1) ∣ t ^ 2 + D := by
  induction e with
  | zero => exact ⟨r, hr, by simpa using h⟩
  | succ e ih =>
    obtain ⟨t, ht, q, hq⟩ := ih
    have h2 : (2 : ZMod p) ≠ 0 := by
      exact_mod_cast (show ((2 : ℕ) : ZMod p) ≠ 0 by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by decide) (lt_of_le_of_ne hp.out.two_le hp2.symm))
    have ht' : (t : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    let k := (-(q : ZMod p) / (2 * t)).val
    have hk : p ∣ q + 2 * t * k := by
      rw [← ZMod.natCast_eq_zero_iff]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, k, ZMod.natCast_zmod_val,
        mul_div_cancel₀ _ (mul_ne_zero h2 ht'), add_neg_cancel]
    have hd : p ∣ p ^ (e + 1) := dvd_pow_self _ (by omega)
    refine ⟨t + p^(e+1)*k, fun hh => ht ((Nat.dvd_add_iff_left (hd.mul_right k)).mpr hh), ?_⟩
    rw [show (t + p^(e+1)*k)^2 + D =
        p^(e+1)*(q + 2*t*k + p^(e+1)*k^2) by linear_combination hq, pow_succ p (e+1)]
    exact Nat.mul_dvd_mul_left _ (dvd_add hk (hd.mul_right _))

lemma difference_squares {m : ℕ} {r D : ℕ} (h2 : Nat.Coprime 2 m)
    (hr : Nat.Coprime r m) (hd : m ∣ r ^ 2 + D) (n : ℕ) :
    ∃ v w : ℕ, w^2 + D*v^2 ≡ n [MOD m] := by
  have : NeZero m := ⟨by intro h; simp [h] at h2⟩
  have hu : IsUnit (2 : ZMod m) := by exact_mod_cast (ZMod.isUnit_iff_coprime 2 m).mpr h2
  have ht : IsUnit (r : ZMod m) := (ZMod.isUnit_iff_coprime r m).mpr hr
  obtain ⟨w,hw⟩ : (2 : ZMod m) ∣ (n : ZMod m) + 1 := hu.dvd
  obtain ⟨v,hv⟩ : (2 : ZMod m) * r ∣ (n : ZMod m) - 1 := (hu.mul ht).dvd
  have he : (r : ZMod m)^2 + D = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  refine ⟨v.val, w.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
  apply (hu.pow 2).mul_right_cancel
  linear_combination 4 * v^2 * he - (n + 1 + 2*w) * hw + (n - 1 + 2*r*v) * hv

lemma odd_local {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (n e : ℕ) :
    ∃ u s v w : ℕ, w^2 + dir u s*(u+4*s)^2*v^2 ≡ n [MOD p^e] := by
  obtain ⟨u,s,r,hr,h⟩ := nat_prime_direction hp2
  obtain ⟨t,ht,hd⟩ := lift_root hp2 hr h e
  have h2 : Nat.Coprime 2 p := Nat.coprime_two_left.mpr (hp.out.odd_of_ne_two hp2)
  have ht' := (hp.out.coprime_iff_not_dvd.mpr ht).symm
  exact ⟨u, s, difference_squares (h2.pow_right e) (ht'.pow_right e)
    (dvd_trans (pow_dvd_pow p (Nat.le_succ e)) hd) n⟩

lemma lift_two {n : ℕ} (hn : n % 8 = 7) (e : ℕ) :
    ∃ b q : ℕ, (2*b+1)^2 + 550 = n + 2^(e+3)*q := by
  induction e with
  | zero =>
    obtain ⟨a,ha⟩ : ∃ a : ℕ, n = 8*a+7 := ⟨n/8, by omega⟩
    refine ⟨4*a, 8*a^2+a+68, ?_⟩
    rw [ha]; ring
  | succ e ih =>
    obtain ⟨b,q,h⟩ := ih
    refine ⟨b + 2^(e+1)*q, (1+b)*q + 2^e*q^2, ?_⟩
    linear_combination h

def value (u s v w : ℕ) := w^2 + dir u s*(u+4*s)^2*v^2

lemma value_congr {m u s v w a b c d : ℕ} (hu : u ≡ a [MOD m]) (hs : s ≡ b [MOD m])
    (hv : v ≡ c [MOD m]) (hw : w ≡ d [MOD m]) :
    value u s v w ≡ value a b c d [MOD m] := by
  have hb := hs.mul (hu.add (hs.mul_left 2))
  exact (hw.pow 2).add ((((hu.pow 2).mul_left 2).pow 2 |>.add
    ((hb.pow 2).mul_left 2)).mul ((hu.add (hs.mul_left 4)).pow 2) |>.mul (hv.pow 2))

theorem local_value {n : ℕ} (hn : n % 8 = 7) (m : ℕ) (hm : m ≠ 0) :
    ∃ u s v w : ℕ, value u s v w ≡ n [MOD m] := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => contradiction
  | prime_pow p e hp =>
    by_cases hp2 : p = 2
    · subst p
      obtain ⟨b,q,h⟩ := lift_two hn e
      refine ⟨1, 1, 1, 2*b+1, ?_⟩
      have he : value 1 1 1 (2*b+1) = n + 2^(e+3)*q := by
        simpa [value, dir] using h
      rw [he, add_comm]
      exact Nat.ModEq.of_dvd (pow_dvd_pow 2 (by omega : e ≤ e+3))
        Nat.ModEq.modulus_mul_add
    · have : Fact p.Prime := ⟨hp⟩
      exact odd_local hp2 n e
  | coprime a b ha hb hab iha ihb =>
    obtain ⟨u,s,v,w,h⟩ := iha (by omega)
    obtain ⟨u',s',v',w',h'⟩ := ihb (by omega)
    obtain ⟨U,hu,hu'⟩ := Nat.chineseRemainder hab u u'
    obtain ⟨S,hs,hs'⟩ := Nat.chineseRemainder hab s s'
    obtain ⟨V,hv,hv'⟩ := Nat.chineseRemainder hab v v'
    obtain ⟨W,hw,hw'⟩ := Nat.chineseRemainder hab w w'
    exact ⟨U,S,V,W, (Nat.modEq_and_modEq_iff_modEq_mul hab).mp
      ⟨(value_congr hu hs hv hw).trans h, (value_congr hu' hs' hv' hw').trans h'⟩⟩

lemma dir_square (u s v : ℕ) :
    let x := 2*u^2*v
    let y := s*(u+2*s)*v
    IsSquare ((x+3*y+13*y)*x*y*y) := by
  exact ⟨2*u*(u+4*s)*s*(u+2*s)*v^2, by ring⟩

theorem integral_ratio_congruence {n : ℕ} (hn : n % 8 = 7) (m : ℕ) (hm : m ≠ 0) :
    ∃ x y w : ℕ, 0 < x ∧ 0 < y ∧ 0 < w ∧
      n ≡ x^2 + y^2 + y^2 + w^2 [MOD m] ∧ ∃ a : ℕ, x*y*y = (x+3*y+13*y)*a^2 := by
  obtain ⟨u,s,v,w,h⟩ := local_value hn m hm
  have add : ∀ a : ℕ, m + a ≡ a [MOD m] :=
    fun a => by simp [Nat.ModEq]
  have hv := (value_congr (add u) (add s) (add v) (add w)).trans h
  let U := m+u
  let S := m+s
  let V := m+v
  let t := (U+4*S)*V
  refine ⟨2*U^2*t,S*(U+2*S)*t,m+w,?_,?_,by omega,?_,U*S*(U+2*S)*V,?_⟩
  · positivity
  · positivity
  · apply hv.symm.trans
    unfold Nat.ModEq
    congr 1
    unfold value dir t U S V
    ring
  · unfold t
    ring

theorem simultaneous_congruence {n : ℕ} (hn : n % 8 = 7) (m : ℕ) (hm : m ≠ 0) :
    ∃ x y w : ℕ, 0 < x ∧ 0 < y ∧ 0 < w ∧
      n ≡ x^2 + y^2 + y^2 + w^2 [MOD m] ∧ IsSquare ((x+3*y+13*y)*x*y*y) := by
  obtain ⟨x,y,w,hx,hy,hw,he,a,ha⟩ := integral_ratio_congruence hn m hm
  refine ⟨x,y,w,hx,hy,hw,he,(x+3*y+13*y)*a,?_⟩
  linear_combination (x+3*y+13*y)*ha

lemma sq_mod_eight (x : ℕ) : x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4 := by
  have hm : x^2 % 8 = (x%8)^2 % 8 := Nat.pow_mod x 2 8
  rw [hm]
  have := Nat.mod_lt x (by decide : 0 < 8)
  interval_cases x%8 <;> decide

lemma not_three {n : ℕ} (hn : n % 8 = 7) (a b c : ℕ) :
    n ≠ a^2 + b^2 + c^2 := by
  intro e
  have := sq_mod_eight a
  have := sq_mod_eight b
  have := sq_mod_eight c
  omega

def NeedsLarge (K n : ℕ) : Prop :=
  ∀ w D v : ℕ, n = w^2 + D*v^2 →
    ∃ q : ℕ, q.Prime ∧ K < q ∧ q % 4 = 3 ∧ q ∣ D ∧ ¬Even (padicValNat q D)

theorem forced_factor {K n : ℕ} (hn : n % 8 = 7) (hk : K.factorial ∣ n+1) :
    NeedsLarge K n := by
  intro w D v e
  have hd : ¬∃ a b : ℕ, D = a^2 + b^2 := by
    rintro ⟨a,b,h⟩
    exact not_three hn w (a*v) (b*v) (by rw [e,h]; ring)
  rw [Nat.eq_sq_add_sq_iff] at hd
  push Not at hd
  obtain ⟨q, hq, h4, hodd⟩ := hd
  have hp := Nat.prime_of_mem_primeFactors hq
  have hv := Nat.dvd_of_mem_primeFactors hq
  refine ⟨q,hp,?_,h4,hv,hodd⟩
  by_contra! hle
  have : Fact q.Prime := ⟨hp⟩
  have h₁ : (D : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hv
  have h₂ := (ZMod.natCast_eq_zero_iff _ _).mpr ((Nat.dvd_factorial hp.pos hle).trans hk)
  rw [e] at h₂
  apply ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := (w : ZMod q)) _ h4
  simpa [h₁, eq_neg_iff_add_eq_zero] using h₂

lemma progression {K n : ℕ} (h : 8 * K.factorial ∣ n + 1) :
    n % 8 = 7 ∧ NeedsLarge K n := by
  have h8 : 8 ∣ n + 1 := dvd_trans (dvd_mul_right _ _) h
  have hn : n % 8 = 7 := by omega
  exact ⟨hn, forced_factor hn (dvd_trans (dvd_mul_left _ _) h)⟩

theorem prime_obstruction (K N : ℕ) :
    ∃ p > N, p.Prime ∧ p % 8 = 7 ∧ NeedsLarge K p := by
  let m := 8 * K.factorial
  have : NeZero m := ⟨by unfold m; positivity⟩
  obtain ⟨p,hp,hp',he⟩ := Nat.forall_exists_prime_gt_and_eq_mod (isUnit_one.neg :
    IsUnit (-1 : ZMod m)) N
  refine ⟨p,hp,hp',progression ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  change ((p+1 : ℕ) : ZMod m) = 0
  simp [he]

def Good (n : ℕ) : Prop :=
  ∃ x y z w : ℕ, 0 < x ∧ z ≤ y ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    IsSquare ((x + 3 * y + 13 * z) * x * y * z)

theorem exact_large_factor_examples (K N : ℕ) :
    ∃ n > N, n % 8 = 7 ∧ NeedsLarge K n ∧ Good n := by
  let m := 8 * K.factorial
  have hm : 0 < m := by unfold m; positivity
  have h8 : 8 ∣ m := dvd_mul_right _ _
  obtain ⟨x,y,w,hx,hy,hw,h,hs⟩ :=
    simultaneous_congruence (n:=m-1) (by omega) m hm.ne'
  let W := m*N+w
  have hW : w ≡ W [MOD m] := Nat.ModEq.modulus_mul_add.symm
  let n := x^2 + y^2 + y^2 + W^2
  have he : m-1 ≡ n [MOD m] := h.trans ((hW.pow 2).add_left _)
  have hd : m ∣ n+1 := ((he.add_right 1).dvd_iff (dvd_refl m)).mp
    (by rw [Nat.sub_add_cancel hm])
  obtain ⟨hn,hk⟩ := progression hd
  have hl : N < W := by unfold W; nlinarith
  exact ⟨n, by unfold n; nlinarith, hn,hk,x,y,y,W,hx,le_rfl,rfl,hs⟩

lemma split_square {L H : ℕ} (hL : 0 < L) (hs : IsSquare (L*H)) :
    ∃ g b a : ℕ, 0 < g ∧ Nat.Coprime b a ∧ L = g*b^2 ∧ H = g*a^2 := by
  obtain ⟨g, l, k, hg, hc, hl, hk⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left H hL)
  obtain ⟨r,hr⟩ := hs
  rw [hl,hk] at hr
  have he : g^2 * (l*k) = r^2 := by rw [sq r, ← hr]; ring
  have hd : g ∣ r := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨_,he.symm⟩
  obtain ⟨t,ht⟩ := hd
  rw [ht, mul_pow] at he
  have he' := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < g^2) he
  obtain ⟨b,hb⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc) he'
  obtain ⟨a,ha⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.symm)
    ((mul_comm k l).trans he')
  rw [hb,ha] at hc
  refine ⟨g,b,a, hg, ?_, by rw [hl,hb,mul_comm], by rw [hk,ha,mul_comm]⟩
  exact (hc.of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0))).of_dvd_right
    (dvd_pow_self _ (by decide : 2 ≠ 0))

lemma sharp_linear_bound {x y z w : ℕ} (hzy : z ≤ y) :
    (x + 3*y + 13*z)^2 ≤ 129 * (x^2+y^2+z^2+w^2) := by
  calc
    _ ≤ (x + 8*y + 8*z)^2 := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by
      have a : 0 ≤ ((8:ℤ)*x-y)^2 := sq_nonneg _
      have b : 0 ≤ ((8:ℤ)*x-z)^2 := sq_nonneg _
      have c : 0 ≤ ((y:ℤ)-z)^2 := sq_nonneg _
      zify
      linarith only [a,b,c,sq_nonneg (w : ℤ)]

def DivisorCover (n : ℕ) : Prop :=
  ∃ y z g d b a w : ℕ, 0 < z ∧ z ≤ y ∧ 0 < g ∧
    g*d = y*z*(3*y+13*z) ∧ Nat.Coprime b a ∧ a^2+d = y*z*b^2 ∧
    b^4 ≤ 129*n ∧ 3*y+13*z < g*b^2 ∧
    n = (g*b^2-(3*y+13*z))^2 + y^2 + z^2 + w^2

theorem divisor_criterion {n : ℕ} (hn : n%8 = 7) : Good n ↔ DivisorCover n := by
  constructor
  · rintro ⟨x,y,z,w,hx,hzy,he,hs⟩
    have hz : 0 < z := by
      by_contra! hz
      exact not_three hn x y w (by simpa [show z=0 by omega] using he)
    rw [mul_assoc (_*x) y z, mul_assoc] at hs
    obtain ⟨g,b,a,hg,hba,hL,hH⟩ := split_square (by positivity) hs
    have h1 : g*a^2 + y*z*(3*y+13*z) = g*(y*z*b^2) := by
      rw [← hH]
      linear_combination y*z*hL
    have h2 : g ∣ y*z*(3*y+13*z) :=
      (Nat.dvd_add_iff_right (dvd_mul_right g (a^2))).mpr (h1 ▸ dvd_mul_right _ _)
    obtain ⟨d,hd⟩ := h2
    rw [hd, ← mul_add] at h1
    have h3 := Nat.eq_of_mul_eq_mul_left hg h1
    refine ⟨y,z,g,d,b,a,w,hz,hzy,hg,hd.symm,hba,h3,?_,by omega,?_⟩
    · rw [he, show b^4 = (b^2)^2 by ring]
      apply le_trans _ (sharp_linear_bound hzy)
      apply Nat.pow_le_pow_left
      have := Nat.le_mul_of_pos_left (b^2) hg
      omega
    · rw [show g*b^2 - (3*y+13*z) = x by omega]
      exact he
  · rintro ⟨y,z,g,d,b,a,w,_,hzy,_,hd,_,ha,_,hlt,he⟩
    let x := g*b^2-(3*y+13*z)
    have hL : x+3*y+13*z = g*b^2 := by unfold x; omega
    have hH : x*y*z = g*a^2 := by
      linear_combination y*z*hL + hd - g*ha
    refine ⟨x,y,z,w,Nat.sub_pos_of_lt hlt,hzy,he,g*a*b,?_⟩
    rw [hL, show g*b^2*x*y*z = g*b^2*(x*y*z) by ring, hH]
    ring


lemma Good.scale {n : ℕ} (h : Good n) {k : ℕ} (hk : 0 < k) : Good (k^2*n) := by
  obtain ⟨x,y,z,w,hx,hzy,he,r,hr⟩ := h
  refine ⟨k*x,k*y,k*z,k*w,by positivity,Nat.mul_le_mul_left _ hzy,by rw [he]; ring,
    k^2*r,?_⟩
  linear_combination k^4 * hr

lemma good_of_three {n : ℕ} (hn : 0 < n) {a b c : ℕ} (h : n = a^2+b^2+c^2) :
    Good n := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hc : c ≠ 0 := by intro e; simp [ha,hb,e] at h; omega
      exact ⟨c, a, 0, b, by omega, by omega, by rw [h]; ring, 0, by simp⟩
    exact ⟨b,c,0,a,by omega,by omega,by rw [h]; ring,0,by simp⟩
  exact ⟨a,b,0,c,by omega,by omega,by rw [h]; ring,0,by simp⟩

lemma not_equal_39 : ¬ ∃ x y w : ℕ, 39 = x^2 + y^2 + y^2 + w^2 ∧
    IsSquare ((x+3*y+13*y)*x*y*y) := by
  rintro ⟨x,y,w,h,hr⟩
  have hx : x ≤ 6 := by nlinarith
  have hy : y ≤ 4 := by nlinarith
  have hw : w ≤ 6 := by nlinarith
  interval_cases x <;> interval_cases y <;> norm_num at h hr <;>
    interval_cases w <;> norm_num at h

lemma good39 : Good 39 := ⟨2,3,1,5,by decide,by decide,rfl,12,rfl⟩

theorem strict_local_gap :
    (∀ m : ℕ, m ≠ 0 → ∃ x y w : ℕ, 0 < x ∧ 0 < y ∧ 0 < w ∧
      39 ≡ x^2 + y^2 + y^2 + w^2 [MOD m] ∧ ∃ a : ℕ, x*y*y = (x+3*y+13*y)*a^2) ∧
    (¬∃ x y w : ℕ, 39 = x^2 + y^2 + y^2 + w^2 ∧ IsSquare ((x+3*y+13*y)*x*y*y)) ∧
    Good 39 :=
  ⟨integral_ratio_congruence (by decide), not_equal_39, good39⟩

end FourSquares13

namespace FourSquares13
open Finset Filter

lemma sparse_primes {C : ℕ} (hc : 0 < C) :
    ∃ X : ℕ, 4 ≤ X ∧ 4 * (C*X).primeCounting < X := by
  have ht : Tendsto (fun X : ℕ => ((C*X : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (f:=id)
      (fun n => Nat.le_mul_of_pos_left n hc) tendsto_id)
  have hb := ht.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1))
  have hl := (Real.tendsto_log_atTop.comp ht).eventually
    (eventually_gt_atTop (4*(Real.log 4 + 1)*C))
  obtain ⟨X,hX,hb',hl'⟩ := ((eventually_ge_atTop 4).and (hb.and hl)).exists
  refine ⟨X,hX,?_⟩
  simp only [Function.comp_apply, Nat.floor_natCast] at hb' hl'
  have hx : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hpos : 0 < Real.log ((C*X:ℕ):ℝ) := Real.log_pos
    (by exact_mod_cast (show 1 < C*X by nlinarith))
  have hlt : 4 * (((C*X).primeCounting : ℕ) : ℝ) < X := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb' (by norm_num : (0:ℝ) ≤ 4))
    rw [← mul_div_assoc, div_lt_iff₀ hpos]
    rw [Nat.cast_mul] at hl' ⊢
    nlinarith only [mul_lt_mul_of_pos_right hl' hx]
  exact_mod_cast hlt

lemma sum_invsq {s : Finset ℕ} {B : ℕ} (hb : 4 ≤ B)
    (hs : ∀ p ∈ s, 5 ≤ p ∧ p ≤ B) :
    ∑ p ∈ s, (1:ℝ) / (p:ℝ)^2 ≤ 1/4 := by
  let f := fun p : ℕ => (-1:ℝ) / ((p:ℝ)-1)
  calc
    _ ≤ ∑ p ∈ s, (f (p+1) - f p) := by
      apply sum_le_sum
      intro p hp
      have h : (5:ℝ) ≤ p := by exact_mod_cast (hs p hp).1
      have h0 : (0:ℝ) < p := by linarith
      have h1 : (0:ℝ) < p-1 := by linarith
      simp only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      field_simp
      linarith
    _ ≤ ∑ p ∈ Ico 5 (B+1), (f (p+1) - f p) := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun p hp => mem_Ico.mpr ⟨(hs p hp).1, by have := (hs p hp).2; omega⟩
      intro p hp _
      have h : (5:ℝ) ≤ p := by exact_mod_cast (mem_Ico.mp hp).1
      have h0 : (0:ℝ) < p := by linarith
      have h1 : (0:ℝ) < p-1 := by linarith
      simp only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      field_simp
      linarith
    _ ≤ _ := by
      rw [sum_Ico_sub f (by omega)]
      norm_num [f]
      have h0 : (0:ℝ) < B := by exact_mod_cast (show 0<B by omega)
      field_simp
      linarith

def bad (A B D X p : ℕ) : Finset ℕ :=
  (range X).filter (fun t => p^2 ∣ (A*t+B)^2 + D)

lemma small_image {p D : ℕ} [Fact p.Prime] (s : Finset ℕ) (f : ℕ → ZMod p)
    (h : ∀ t ∈ s, (f t)^2 + D = 0) : (s.image f).card ≤ 2 := by
  rcases s.eq_empty_or_nonempty with rfl|⟨t,ht⟩
  · simp
  have sub : s.image f ⊆ {f t, -(f t)} := by
    intro r hr
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hr
    have he : (f u)^2 = (f t)^2 := add_right_cancel ((h u hu).trans (h t ht).symm)
    simpa only [mem_insert,mem_singleton] using sq_eq_sq_iff_eq_or_eq_neg.mp he
  apply le_trans (card_le_card sub)
  exact card_le_two

lemma same_root {x y p D : ℕ} (hp : p.Prime) (hp2 : 2<p) (hD : ¬p ∣ D)
    (hx : p^2 ∣ x^2 + D) (hy : p^2 ∣ y^2 + D) (h : x ≡ y [MOD p]) :
    x ≡ y [MOD p^2] := by
  have hpx : ¬p ∣ x := by
    intro h'
    exact hD ((Nat.dvd_add_iff_right (dvd_pow h' (by decide : 2 ≠ 0))).mpr
      ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hx))
  have hcop : Nat.Coprime p (x+y) := by
    rw [hp.coprime_iff_not_dvd]
    intro h'
    have hd := ((h.symm.add_left x).dvd_iff (dvd_refl p)).mp h'
    rw [← two_mul, hp.dvd_mul] at hd
    exact hd.elim (Nat.not_dvd_of_pos_of_lt (by decide) hp2) hpx
  have he := ((Nat.modEq_zero_iff_dvd.mpr hx).trans
    (Nat.modEq_zero_iff_dvd.mpr hy).symm).add_right_cancel' D
  apply Nat.ModEq.cancel_left_of_coprime (hcop.pow_left 2)
  convert he.add_right (x*y) using 1 <;> ring

theorem bad_bound {A B D X p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (ha : ¬p ∣ A) (hd : ¬p ∣ D) :
    (bad A B D X p).card ≤ (X / p^2+1)*2 := by
  have : Fact p.Prime := ⟨hp⟩
  let f := fun t : ℕ => ((A*t+B:ℕ) : ZMod p)
  let s := bad A B D X p
  have hs : ∀ t ∈ s, t < X ∧ p^2 ∣ (A*t+B)^2+D := by
    simp [s,bad]
  have hi : (s.image f).card ≤ 2 := by
    apply small_image (D:=D)
    intro t ht
    have hh := (dvd_pow_self p (by decide : 2 ≠ 0)).trans (hs t ht).2
    simpa only [f,Nat.cast_add,Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ _).mpr hh
  have hc : s.card ≤ ((range (X/p^2+1)) ×ˢ (s.image f)).card := by
    apply card_le_card_of_injOn (fun t => (t/p^2, f t))
    · intro t ht
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (hs t ht).1.le)), mem_image_of_mem _ ht⟩
    intro t ht u hu heq
    obtain ⟨hdv,hfu⟩ := Prod.mk.inj heq
    have hm := same_root hp hp2 hd (hs t ht).2 (hs u hu).2
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp hfu)
    have hmod := Nat.ModEq.cancel_left_of_coprime
      ((hp.coprime_iff_not_dvd.mpr ha).pow_left 2) (hm.add_right_cancel' B)
    have h1 := Nat.div_add_mod t (p^2)
    rw [hdv, show t%(p^2) = u%(p^2) from hmod, Nat.div_add_mod] at h1
    exact h1.symm
  rw [card_product,card_range] at hc
  exact hc.trans (Nat.mul_le_mul_left _ hi)

lemma sieve_card {A B D X Y : ℕ} (hY : 4 ≤ Y) (hX : 4 * Y.primeCounting < X)
    (s : Finset ℕ) (hs : ∀ p ∈ s, 5 ≤ p ∧ p ≤ Y ∧ p.Prime ∧ ¬p ∣ A ∧ ¬p ∣ D) :
    (s.biUnion (bad A B D X)).card < X := by
  have h₁ : s.card ≤ Y.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact card_le_card (fun p hp => Nat.mem_primesLE.mpr ⟨(hs p hp).2.1,(hs p hp).2.2.1⟩)
  have h₂ : 4 * (s.card : ℝ) < X := by exact_mod_cast (show 4*s.card<X by omega)
  have h₃ := sum_invsq (s:=s) hY (fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩)
  suffices ((s.biUnion (bad A B D X)).card : ℝ) < X by exact_mod_cast this
  calc
    _ ≤ ((∑ p ∈ s, (bad A B D X p).card : ℕ) : ℝ) := by
      exact_mod_cast card_biUnion_le
    _ ≤ ∑ p ∈ s, (((X:ℝ)*(1/(p:ℝ)^2)+1)*2) := by
      rw [Nat.cast_sum]
      apply sum_le_sum
      intro p hp
      obtain ⟨hp5,-,hpr,ha,hd⟩ := hs p hp
      have h4 := bad_bound (B:=B) (X:=X) hpr (by omega) ha hd
      apply le_trans (Nat.cast_le.mpr h4)
      push_cast
      rw [← mul_div_assoc, mul_one]
      gcongr
      rw [← Nat.cast_pow]
      exact Nat.cast_div_le
    _ = ((X:ℝ)*(∑ p ∈ s, 1/(p:ℝ)^2)+s.card)*2 := by
      rw [← sum_mul,sum_add_distrib,← mul_sum]
      simp
    _ < _ := by nlinarith [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) X)]

theorem sieve {A B D : ℕ} (ha : 0 < A) (hd : 0 < D)
    (hgood : ∀ t p : ℕ, p.Prime → p^2 ∣ (A*t+B)^2+D → 5 ≤ p ∧ ¬p ∣ A ∧ ¬p ∣ D) :
    ∃ t : ℕ, Squarefree ((A*t+B)^2+D) := by
  let C := A+B+D+1
  have hc : 0<C := by unfold C; omega
  obtain ⟨X,hX,hcnt⟩ := sparse_primes hc
  let s := (C*X).primesLE.filter (fun p => 5 ≤ p ∧ ¬p ∣ A ∧ ¬p ∣ D)
  have h : (s.biUnion (bad A B D X)).card < X := by
    apply sieve_card (by nlinarith : 4 ≤ C*X) hcnt
    intro p hp
    obtain ⟨hp,h5,hpA,hpD⟩ := mem_filter.mp hp
    exact ⟨h5,(Nat.mem_primesLE.mp hp).1,(Nat.mem_primesLE.mp hp).2,hpA,hpD⟩
  by_contra! hbad
  apply h.not_ge
  conv_lhs => rw [← card_range X]
  apply card_le_card
  intro t ht
  have ht' := mem_range.mp ht
  have hb := hbad t
  rw [Nat.squarefree_iff_prime_squarefree] at hb
  push Not at hb
  obtain ⟨p,hp,hp'⟩ := hb
  rw [← sq] at hp'
  have hle : p ≤ C*X := by
    have h₁ : A*t+B+D ≤ C*X := by unfold C; nlinarith
    have h₂ := Nat.le_of_dvd (by positivity) hp'
    by_contra! hg
    have h₃ := Nat.pow_lt_pow_left (h₁.trans_lt hg) (by decide : 2 ≠ 0)
    nlinarith [mul_nonneg (Nat.zero_le (A*t+B)) (Nat.zero_le D)]
  exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hle,hp⟩,
    hgood t p hp hp'⟩,mem_filter.mpr ⟨ht,hp'⟩⟩

lemma remove_primes {M D : ℕ} (hd : 0 < D) :
    ∃ P : ℕ, 0 < P ∧ Nat.Coprime M P ∧ P ∣ D ∧
      ∀ p : ℕ, p.Prime → ¬p ∣ M → p ∣ D → p ∣ P := by
  let s := D.primeFactors.filter (fun p => ¬p ∣ M)
  have h : (∏ p ∈ s, p) ∣ D := (Finset.prod_dvd_prod_of_subset s D.primeFactors (fun p => p) (filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd D)
  refine ⟨_, Nat.pos_of_dvd_of_pos h hd, ?_, h, ?_⟩
  · rw [Nat.coprime_prod_right_iff]
    intro p hp
    obtain ⟨hp1,hp2⟩ := mem_filter.mp hp
    exact ((Nat.prime_of_mem_primeFactors hp1).coprime_iff_not_dvd.mpr hp2).symm
  · intro p hp hm hpd
    exact dvd_prod_of_mem (fun p => p)
      (show p ∈ s from mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpd,hd.ne'⟩,hm⟩)

lemma squarefree_shift {n M D w : ℕ} (hs : Squarefree n) (hm : 0 < M) (hm6 : 6 ∣ M)
    (hd : 0 < D) (h : n ≡ w^2+D [MOD M^2]) (N : ℕ) :
    ∃ W : ℕ, N < W ∧ W ≡ w [MOD M^2] ∧ Squarefree (W^2+D) := by
  obtain ⟨P,hp,hcop,hpd,hpr⟩ := remove_primes (M:=M) hd
  obtain ⟨b,hb,hb'⟩ := Nat.chineseRemainder (hcop.pow_left 2) w 1
  let A := M^2*P
  let B := A*(N+1)+b
  have ha : 0 < A := by unfold A; positivity
  have congrB (t : ℕ) : A*t+B ≡ b [MOD A] := by
    exact Nat.ModEq.modulus_mul_add.trans Nat.ModEq.modulus_mul_add
  have congrM (t : ℕ) : A*t+B ≡ w [MOD M^2] :=
    ((congrB t).of_dvd (dvd_mul_right _ _)).trans hb
  have congrP (t : ℕ) : A*t+B ≡ 1 [MOD P] :=
    ((congrB t).of_dvd (dvd_mul_left _ _)).trans hb'
  have hgood : ∀ t p : ℕ, p.Prime → p^2 ∣ (A*t+B)^2+D → 5 ≤ p ∧ ¬p ∣ A ∧ ¬p ∣ D := by
    intro t p hq hv
    have hpm : ¬p ∣ M := by
      intro hpm
      have e := (((congrM t).pow 2).add_right D).trans h.symm
      have hh := (e.dvd_iff (pow_dvd_pow_of_dvd hpm 2)).mp hv
      exact Nat.squarefree_iff_prime_squarefree.mp hs p hq (by rwa [← sq])
    have hpn : ¬p ∣ D := by
      intro hpn
      have hh := ((congrP t).dvd_iff (hpr p hq hpm hpn)).mp
      apply hq.not_dvd_one
      apply hh
      apply hq.dvd_of_dvd_pow (n:=2)
      exact (Nat.dvd_add_iff_left hpn).mpr ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hv)
    refine ⟨?_, ?_, hpn⟩
    · by_contra! hlt
      have hh : p ∣ 6 := by
        have h2 := hq.two_le
        interval_cases p <;> first | decide | contradiction
      exact hpm (hh.trans hm6)
    · intro e
      exact (hq.dvd_mul.mp e).elim (fun e' => hpm (hq.dvd_of_dvd_pow e'))
        (fun e' => hpn (e'.trans hpd))
  obtain ⟨t,ht⟩ := sieve ha hd hgood
  exact ⟨_, by unfold B; nlinarith, congrM t, ht⟩


theorem squarefree_progression {n : ℕ} (hs : Squarefree n) (h7 : n%8=7)
    {m : ℕ} (hm : 0 < m) (N : ℕ) :
    ∃ k > N, Squarefree k ∧ k%8=7 ∧ k ≡ n [MOD m] ∧ Good k ∧
      ∃ x y w a : ℕ, 0 < x ∧ 0 < y ∧ k = x^2+y^2+y^2+w^2 ∧ x*y*y = (x+16*y)*a^2 := by
  let M := 24*m
  have hM : 0 < M := by unfold M; positivity
  have h6 : 6 ∣ M := (by decide : 6 ∣ 24).trans (dvd_mul_right _ m)
  have h8 : 8 ∣ M^2 := ((by decide : 8 ∣ 24).trans (dvd_mul_right _ m)).trans
    (dvd_pow_self M (by decide : 2 ≠ 0))
  have hm' : m ∣ M^2 := (dvd_mul_left _ _).trans (dvd_pow_self M (by decide : 2 ≠ 0))
  obtain ⟨x,y,w,hx,hy,_,he,a,ha⟩ :=
    integral_ratio_congruence h7 (M^2) (by positivity)
  let D := x^2+y^2+y^2
  have hd : 0 < D := by unfold D; positivity
  have hw : n ≡ w^2+D [MOD M^2] := by rw [add_comm]; exact he
  obtain ⟨W,hW,hW',hsf⟩ := squarefree_shift hs hM h6 hd hw N
  have e := ((hW'.pow 2).add_right D).trans hw.symm
  have e' : W^2+D = x^2+y^2+y^2+W^2 := add_comm _ _
  refine ⟨W^2+D, by nlinarith, hsf, (show (W^2+D)%8 = n%8 from e.of_dvd h8).trans h7,
    e.of_dvd hm', ⟨x,y,y,W,hx,le_rfl,e',(x+3*y+13*y)*a,?_⟩,
    x,y,W,a,hx,hy,e',?_⟩
  · linear_combination (x+3*y+13*y)*ha
  · linear_combination ha

theorem large_squarefree_solutions (K N : ℕ) :
    ∃ k > N, Squarefree k ∧ k%8=7 ∧ NeedsLarge K k ∧ Good k := by
  let m := 8 * K.factorial
  have hm : 0 < m := by unfold m; positivity
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨p,_,hp,he⟩ := Nat.forall_exists_prime_gt_and_eq_mod (isUnit_one.neg :
    IsUnit (-1 : ZMod m)) N
  have hp1 : m ∣ p+1 := by rw [← ZMod.natCast_eq_zero_iff]; simp [he]
  have h7 := (progression hp1).1
  obtain ⟨k,hk,hks,hk7,hmod,hg,-⟩ :=
    squarefree_progression hp.squarefree h7 hm N
  exact ⟨k,hk,hks,hk7,(progression (((hmod.add_right 1).dvd_iff (dvd_refl m)).mpr hp1)).2,hg⟩

end FourSquares13
#print axioms FourSquares13.squarefree_progression
#print axioms FourSquares13.large_squarefree_solutions

namespace FourSquares13

lemma small_prime_square {p K : ℕ} [hp : Fact p.Prime] (h7 : p % 8 = 7)
    (hk : K.factorial ∣ p+1) {q : ℕ} (hq : q.Prime) (h : q ≤ K) :
    IsSquare (q : ZMod p) := by
  have : Fact q.Prime := ⟨hq⟩
  have hneg : (p : ZMod q) = -1 := by
    have h1 := (ZMod.natCast_eq_zero_iff _ _).mpr ((Nat.dvd_factorial hq.pos h).trans hk)
    simpa [eq_neg_iff_add_eq_zero] using h1
  rcases hq.eq_two_or_odd with rfl | ho
  · simpa using (ZMod.exists_sq_eq_two_iff (show p ≠ 2 by omega)).mpr (Or.inr h7)
  by_cases hq1 : q % 4 = 1
  · rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hq1 (show p ≠ 2 by omega),
      hneg, ZMod.exists_sq_eq_neg_one_iff]
    omega
  have hne : p ≠ q := by
    rintro rfl
    simp at hneg
  rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (show p%4=3 by omega)
    (show q%4=3 by omega) hne, hneg, ZMod.exists_sq_eq_neg_one_iff]
  omega

def Smooth (K D : ℕ) := ∀ q : ℕ, q.Prime → q ∣ D → q ≤ K

lemma smooth_square {p K : ℕ} [hp : Fact p.Prime] (h7 : p%8=7)
    (hk : K.factorial ∣ p+1) (D : ℕ) (h : Smooth K D) :
    IsSquare (D : ZMod p) := by
  induction D using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime q hq => exact small_prime_square h7 hk hq (h q hq (dvd_refl q))
  | mul a b iha ihb =>
    rw [Nat.cast_mul]
    exact (iha (fun q hq hd => h q hq (hd.mul_right b))).mul
      (ihb (fun q hq hd => h q hq (hd.mul_left a)))

lemma excludes_smooth {p K n : ℕ} [hp : Fact p.Prime] (h7 : p%8=7)
    (hk : K.factorial ∣ p+1) (hpk : K < p) (hn : Squarefree n) (hd : p ∣ n)
    {w D v : ℕ} (he : n = w^2 + D*v^2) : ¬Smooth K D := by
  intro hs
  have hD : (D:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]; exact fun h => hpk.not_ge (hs p hp.out h)
  have hz : (w : ZMod p)^2 + D*(v : ZMod p)^2 = 0 := by
    rw [he] at hd
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  obtain ⟨r,hr⟩ := smooth_square h7 hk D hs
  have hr0 : r ≠ 0 := by intro h; simp [h] at hr; exact hD hr
  have hv : (v:ZMod p) = 0 := by
    by_contra h
    apply ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := (w : ZMod p) / (r*(v:ZMod p))) _ (by omega)
    rw [hr] at hz
    field_simp
    linear_combination hz
  have hw : (w:ZMod p) = 0 := by simpa [hv] using hz
  rw [ZMod.natCast_eq_zero_iff] at hw hv
  apply Nat.squarefree_iff_prime_squarefree.mp hn p hp.out
  rw [he,← sq]
  exact dvd_add (pow_dvd_pow_of_dvd hw _) ((pow_dvd_pow_of_dvd hv _).mul_left _)

lemma minus_primes {n m : ℕ} (hs : Squarefree n) (h7 : n%8=7) (hm : 0 < m) (K : ℕ) :
    ∃ p u : ℕ, p.Prime ∧ K < p ∧ p%8=7 ∧ K.factorial ∣ p+1 ∧
      Squarefree u ∧ u%8=7 ∧ u ≡ n [MOD m] ∧ p ∣ u := by
  let L := 8*m*K.factorial
  have hL : 0 < L := by unfold L; positivity
  have : NeZero L := ⟨hL.ne'⟩
  have h8 : 8 ∣ L := (dvd_mul_right _ _).mul_right _
  have hM : m ∣ L := (dvd_mul_left _ _).mul_right _
  obtain ⟨p,hp,hpr,he⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (isUnit_one.neg : IsUnit (-1 : ZMod L)) (n+K)
  obtain ⟨r,hr,hrr,he'⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (isUnit_one.neg : IsUnit (-1 : ZMod L)) (n*p)
  have hpn : 0 < n := by omega
  have hp' : L ∣ p+1 := by rw [← ZMod.natCast_eq_zero_iff]; simp [he]
  have heq : n*p*r ≡ n [MOD L] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp [he,he']
  have hnp : Squarefree (n*p) := (Nat.squarefree_mul
    (hpr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpn (by omega))).symm).mpr
      ⟨hs,hpr.squarefree⟩
  have hnp' : Squarefree (n*p*r) := (Nat.squarefree_mul
    (hrr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hpn hpr.pos) hr)).symm).mpr
      ⟨hnp,hrr.squarefree⟩
  exact ⟨p,n*p*r,hpr,by omega,by have := h8.trans hp'; omega,
    dvd_trans (dvd_mul_left _ _) hp',hnp', (show (n*p*r)%8=n%8 from heq.of_dvd h8).trans h7,
    heq.of_dvd hM, (dvd_mul_left p n).mul_right _⟩

theorem dense_escaping {n : ℕ} (hs : Squarefree n) (h7 : n%8=7)
    {m : ℕ} (hm : 0 < m) (K N : ℕ) :
    ∃ k > N, Squarefree k ∧ k%8=7 ∧ k ≡ n [MOD m] ∧ Good k ∧
      ∀ w D v : ℕ, k = w^2 + D*v^2 → ¬Smooth K D := by
  obtain ⟨p,u,hpr,hp,hp7,hfac,hu,hu7,he,hpu⟩ := minus_primes hs h7 hm K
  have : Fact p.Prime := ⟨hpr⟩
  obtain ⟨k,hk,hks,hk7,hku,hg,-⟩ :=
    squarefree_progression hu hu7 (Nat.mul_pos hm hpr.pos) N
  have hpk := (hku.dvd_iff (dvd_mul_left p m)).mpr hpu
  exact ⟨k,hk,hks,hk7,(hku.of_dvd (dvd_mul_right m p)).trans he,hg,
    fun _ _ _ h => excludes_smooth hp7 hfac hp hks hpk h⟩

end FourSquares13
#print axioms FourSquares13.dense_escaping
