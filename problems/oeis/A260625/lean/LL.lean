import Mathlib
namespace FourSquares13

lemma simple_root {a b c d e f g h : ℕ} (ha : 0 < a)
    (hs : ∀ t : ℕ, IsSquare ((a*t+b)*((c*t+d)*(e*t+f)*(g*t+h)))) :
    a*d = c*b ∨ a*f = e*b ∨ a*h = g*b := by
  by_contra! bad
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (a+a*d+c*b+a*f+e*b+a*h+g*b+1)
  have : Fact p.Prime := ⟨hpr⟩
  have hap : ¬ p ∣ a := Nat.not_dvd_of_pos_of_lt ha (by omega)
  have ha0 : (a : ZMod p) ≠ 0 := by rwa [Ne,ZMod.natCast_eq_zero_iff]
  let t := (-(b : ZMod p) / a).val
  have ht : p ∣ a*t+b := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp [t,mul_div_cancel₀ _ ha0]
  have avoid {s u v : ℕ} (hsu : p ∣ a*s+b)
      (hv : a*v < p) (hu : u*b < p) (hne : a*v ≠ u*b) :
      Nat.Coprime p (u*s+v) := by
    rw [hpr.coprime_iff_not_dvd]
    intro hd
    apply hne
    apply Nat.ModEq.eq_of_lt_of_lt _ hv hu
    rw [← ZMod.natCast_eq_natCast_iff]
    rw [← ZMod.natCast_eq_zero_iff] at hsu hd
    push_cast at *
    linear_combination (a : ZMod p)*hd - (u : ZMod p)*hsu
  have hit (s : ℕ) (hsu : p ∣ a*s+b) : p^2 ∣ a*s+b := by
    have hc := avoid hsu (by omega) (by omega) bad.1
    have he := avoid hsu (by omega) (by omega) bad.2.1
    have hg := avoid hsu (by omega) (by omega) bad.2.2
    obtain ⟨r,hr⟩ := hs s
    have hpr' : p ∣ r := hpr.dvd_of_dvd_pow (n:=2)
      (by rw [sq, ← hr]; exact hsu.mul_right _)
    apply (((hc.mul_right he).mul_right hg).pow_left 2).dvd_of_dvd_mul_right
    rw [hr, ← sq]
    exact pow_dvd_pow_of_dvd hpr' _
  have hs' := hit (t+p) (by rw [show a*(t+p)+b = a*t+b+p*a by ring]
                            exact dvd_add ht (dvd_mul_right p a))
  rw [show a*(t+p)+b = a*t+b+p*a by ring] at hs'
  have hd := (Nat.dvd_add_iff_right (hit t ht)).mpr hs'
  rw [sq] at hd
  exact hap (Nat.dvd_of_mul_dvd_mul_left hpr.pos hd)

lemma affine_pair {a b c d e f i j k : ℕ} (ha : 0 < a) (hc : 0 < c) (he : 0 < e)
    (hi : 0 < i) (hj : 0 < j)
    (hs : ∀ t : ℕ, IsSquare ((a*t+b)*(c*t+d)*(e*t+f)*
      ((i*a+j*c+k*e)*t+(i*b+j*d+k*f)))) :
    a*d = c*b := by
  have hX := simple_root (b:=b) (c:=c) (d:=d) (e:=e) (f:=f)
    (g:=i*a+j*c+k*e) (h:=i*b+j*d+k*f) ha (fun t => by
      simpa only [mul_assoc] using hs t)
  have hY := simple_root (b:=d) (c:=a) (d:=b) (e:=e) (f:=f)
    (g:=i*a+j*c+k*e) (h:=i*b+j*d+k*f) hc (fun t => by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hs t)
  rcases hX with h|h|h
  · exact h
  · rcases hY with g|g|g
    · exact g.symm
    · apply Nat.eq_of_mul_eq_mul_left he
      linear_combination c*h - a*g
    · apply Nat.eq_of_mul_eq_mul_left (show 0 < i*a + k*e by positivity)
      linear_combination c*k*h - a*g
  · rcases hY with g|g|g
    · exact g.symm
    · apply Nat.eq_of_mul_eq_mul_left (show 0 < j*c+k*e by positivity)
      linear_combination c*h - a*k*g
    · apply Nat.eq_of_mul_eq_mul_left (show 0 < i*a+j*c+k*e by positivity)
      linear_combination c*h - a*g

theorem affine_rigidity {a b c d e f : ℕ} (ha : 0 < a) (hc : 0 < c) (he : 0 < e)
    (hs : ∀ t : ℕ, IsSquare (((a*t+b)+3*(c*t+d)+13*(e*t+f))*
      (a*t+b)*(c*t+d)*(e*t+f))) :
    a*d = c*b ∧ a*f = e*b := by
  constructor
  · apply affine_pair (e:=e) (f:=f) (k:=13) ha hc he
      (by decide : 0 < 1) (by decide : 0 < 3)
    intro t
    convert hs t using 1
    ring
  · apply affine_pair (e:=c) (f:=d) (k:=3) ha he hc
      (by decide : 0 < 1) (by decide : 0 < 13)
    intro t
    convert hs t using 1
    ring


lemma normalize_ray {a c e x y z : ℕ} (ha : 0 < a)
    (h1 : a*y=c*x) (h2 : a*z=e*x) :
    ∃ D v : ℕ, D ≤ a^2+c^2+e^2 ∧ x^2+y^2+z^2 = D*v^2 := by
  obtain ⟨g,r,v,hg,hc,hra,hvx⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left x ha)
  have hr : 0 < r := Nat.pos_of_ne_zero (fun he => by simp [he] at hra; omega)
  have h1' : r*y=c*v := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [hra,hvx] at h1
    linear_combination h1
  have h2' : r*z=e*v := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [hra,hvx] at h2
    linear_combination h2
  obtain ⟨C,hC⟩ := hc.dvd_of_dvd_mul_right (show r ∣ c*v from ⟨y,h1'.symm⟩)
  obtain ⟨E,hE⟩ := hc.dvd_of_dvd_mul_right (show r ∣ e*v from ⟨z,h2'.symm⟩)
  rw [hC,mul_assoc] at h1'
  rw [hE,mul_assoc] at h2'
  have hy := Nat.eq_of_mul_eq_mul_left hr h1'
  have hz := Nat.eq_of_mul_eq_mul_left hr h2'
  refine ⟨g^2+C^2+E^2,v,?_,by rw [hvx,hy,hz]; ring⟩
  rw [hra,hC,hE]
  have bound (b : ℕ) : b^2 ≤ (r*b)^2 :=
    Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hr) _
  exact Nat.add_le_add (Nat.add_le_add (bound g) (bound C)) (bound E)

end FourSquares13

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

theorem no_bounded_lines (K N : ℕ) : ∃ p > N, p.Prime ∧ p%8=7 ∧
    ∀ a b c d e f : ℕ, 0 < a → 0 < c → 0 < e → a^2+c^2+e^2 ≤ K →
      (∀ t : ℕ, IsSquare (((a*t+b)+3*(c*t+d)+13*(e*t+f))*(a*t+b)*(c*t+d)*(e*t+f))) →
      ∀ t w : ℕ, p ≠ (a*t+b)^2 + (c*t+d)^2 + (e*t+f)^2 + w^2 := by
  obtain ⟨p,hp,hpr,h7,hlarge⟩ := prime_obstruction K N
  refine ⟨p,hp,hpr,h7,?_⟩
  intro a b c d e f ha hc he hb hs t w hn
  obtain ⟨h1,h2⟩ := affine_rigidity ha hc he hs
  obtain ⟨D,v,hd,hv⟩ := normalize_ray (x:=a*t+b) (y:=c*t+d) (z:=e*t+f) (c:=c) (e:=e)
    ha (by linear_combination h1) (by linear_combination h2)
  rw [hv,add_comm] at hn
  obtain ⟨q,_,hq,_,hdvd,_⟩ := hlarge w D v hn
  have hd0 : D ≠ 0 := by
    intro h
    exact not_three h7 w 0 0 (by simpa [h] using hn)
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hdvd
  omega

end FourSquares13
#print axioms FourSquares13.no_bounded_lines
