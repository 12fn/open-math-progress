import Mathlib

/-!
# A262982: Number of ordered ways to write n as x^4 + phi(y^2) + z*(z+1)/2 with x >= 0, y > 0 and z > 0, where phi(.) is Euler's totient function given by A000010.

Source: https://oeis.org/A262982
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A262982 (Zhi-Wei Sun, Oct 06 2015): a(n) > 0 for all n > 1, and a(n) = 1 only for
n = 2, 6, 20, 26, 40, 82, 89, 105, 305, 416, 470, 725, 6135, 25430, 90285.

Conventions:
* The sequence has offset 1 (data 0, 1, 2, 2, 2, 1, 2, 3, 3, 2, 2, 4, ...). `a n` is the number
  of triples (x, y, z) of natural numbers with x >= 0, y > 0, z > 0 and
  n = x^4 + phi(y^2) + z*(z+1)/2, exactly as in the OEIS name.
* phi is `Nat.totient`; z*(z+1)/2 is natural number division, which is exact since
  z*(z+1) is even.
* The set of such triples is finite for every n, so `Set.ncard` is its number of elements.
* Both parts are stated for every n > 1 (the range of the conjecture; a(1) = 0). The second
  part is rendered literally as an only-if: a(n) = 1 implies n is one of the listed values.
-/

namespace OMA.S_oeis_a262982

/-- A262982: number of triples (x, y, z) with y > 0, z > 0 and
x^4 + phi(y^2) + z*(z+1)/2 = n. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {x : ℕ × ℕ × ℕ | 0 < x.2.1 ∧ 0 < x.2.2 ∧
    x.1 ^ 4 + Nat.totient (x.2.1 ^ 2) + x.2.2 * (x.2.2 + 1) / 2 = n}

end OMA.S_oeis_a262982
open OMA.S_oeis_a262982
namespace Sun262982

def tri (z : ℕ) := z * (z + 1) / 2

lemma tri_twice (z : ℕ) : 2 * tri z = z * (z + 1) := by
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd z with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * (z + 1), by rw [hk]; ring⟩
  · exact ⟨z * (k + 1), by rw [hk]; ring⟩

def reps (n : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {v | 0 < v.2.1 ∧ 0 < v.2.2 ∧ v.1^4 + (v.2.1^2).totient + tri v.2.2 = n}

lemma square_weight (y : ℕ) (hy : 0 < y) : (y^2).totient = y * y.totient := by
  have h := Nat.totient_gcd_mul_totient_mul y y
  rw [Nat.gcd_self, ← pow_two, mul_assoc, mul_comm y.totient y] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hy) h

lemma reps_finite (n : ℕ) : (reps n).Finite := by
  apply ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n))).subset
  rintro ⟨x,y,z⟩ ⟨hy,hz,h⟩
  change 0 < y at hy
  change 0 < z at hz
  change x^4 + (y^2).totient + tri z = n at h
  rw [square_weight y hy] at h
  have hx := Nat.le_self_pow (n := 4) (by decide) x
  have hw := Nat.le_mul_of_pos_right y (Nat.totient_pos.mpr hy)
  have ht : z ≤ tri z := by nlinarith [tri_twice z]
  exact ⟨show x ≤ n by omega, show y ≤ n by omega, show z ≤ n by omega⟩

def form (x b z : ℕ) := 2*x^4 + 2*b*(b+1) + z*(z+1)

def LocalRep (n m : ℕ) : Prop :=
  ∃ x b z, form x b z ≡ 2*n [MOD m] ∧ (b+1).Coprime m ∧ (2*b+1).Coprime m

open Polynomial in
lemma conic {p : ℕ} [hp : Fact p.Prime] (h₂ : (2 : ZMod p) ≠ 0)
    (h₃ : (3 : ZMod p) ≠ 0) (c : ZMod p) (hc : c ≠ 0) :
    ∃ t u : ZMod p, 2*t^2 + u^2 = c ∧ t ≠ 0 ∧ t ≠ -1 := by
  have ho : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with rfl | h
    · exact False.elim (h₂ (by simpa using (ZMod.natCast_eq_zero_iff 2 2).mpr (dvd_refl 2)))
    · exact h
  obtain ⟨t,u,hu⟩ := FiniteField.exists_root_sum_quadratic
    (f := C (2 : ZMod p) * X^2) (g := X^2 - C c)
    (by rw [degree_C_mul h₂, degree_X_pow]; rfl)
    (by rw [degree_X_pow_sub_C (by decide)]; rfl) (by rw [ZMod.card, ho])
  have he : 2*t^2 + u^2 = c := by
    simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, ← add_sub_assoc,
      sub_eq_zero] at hu
    exact hu
  suffices ∃ a b : ZMod p, 2*a^2 + b^2 = c ∧ a ≠ 0 by
    obtain ⟨a,b,hab,ha⟩ := this
    by_cases h : a = -1
    · refine ⟨-a,b,by simpa using hab,neg_ne_zero.mpr ha,?_⟩
      rw [h, neg_neg]
      intro h'
      apply h₂
      linear_combination h'
    · exact ⟨a,b,hab,ha,h⟩
  by_cases ht : t = 0
  · rw [ht, zero_pow (by decide), mul_zero, zero_add] at he
    have hn : u ≠ 0 := by intro h; simp [h, Ne.symm hc] at he
    refine ⟨2*u/3,u/3,?_,div_ne_zero (mul_ne_zero h₂ hn) h₃⟩
    rw [← he]
    field_simp
    ring
  · exact ⟨t,u,he,ht⟩


lemma local_prime (n p : ℕ) (hp : p.Prime) : LocalRep n p := by
  by_cases h2 : p = 2
  · subst p
    exact ⟨0,0,0,(Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 2 n)).symm,
      by decide,by decide⟩
  by_cases h3 : p = 3
  · subst p
    have he : ∀ j : Fin 3, ∃ x z : Fin 2, form x 0 z ≡ 2*j.val [MOD 3] := by decide
    obtain ⟨x,z,h⟩ := he ⟨n%3, Nat.mod_lt _ (by decide)⟩
    exact ⟨x,0,z,h.trans ((Nat.mod_modEq _ _).mul_left 2),by decide,by decide⟩
  have : Fact p.Prime := ⟨hp⟩
  have h₂ : (2 : ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp
      (show ¬p ∣ 2 from fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have h₃ : (3 : ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 3 p).mp
      (show ¬p ∣ 3 from fun h => h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h))
  obtain ⟨x,hx⟩ : ∃ x : ℕ, 8*((n:ZMod p)-x^4)+3 ≠ 0 := by
    by_cases h : 8*((n:ZMod p)-0^4)+3 = 0
    · refine ⟨1,?_⟩
      push_cast
      intro h'
      apply pow_ne_zero 3 h₂
      linear_combination h - h'
    · exact ⟨0, by simpa using h⟩
  obtain ⟨t,u,he,ht,ht'⟩ := conic h₂ h₃ _ hx
  let b := (t-1)/2
  let z := (u-1)/2
  have hb : 2*b+1 = t := by unfold b; field_simp; ring
  have hz : 2*z+1 = u := by unfold z; field_simp; ring
  refine ⟨x,b.val,z.val,?_,?_,?_⟩
  · apply (ZMod.natCast_eq_natCast_iff ..).mp
    unfold form
    push_cast
    simp only [ZMod.natCast_zmod_val]
    rw [← hb, ← hz] at he
    apply mul_left_cancel₀ (pow_ne_zero 2 h₂)
    linear_combination he
  · apply (ZMod.isUnit_iff_coprime ..).mp
    simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, isUnit_iff_ne_zero]
    intro h
    apply ht'
    linear_combination 2*h - hb
  · apply (ZMod.isUnit_iff_coprime ..).mp
    push_cast
    simpa only [ZMod.natCast_zmod_val, hb, isUnit_iff_ne_zero] using
      (show IsUnit (2*b+1) from hb.symm ▸ isUnit_iff_ne_zero.mpr ht)


lemma solve_mod (a b : ℕ) {c p : ℕ} (hp : p ≠ 0) (hc : c.Coprime p) :
    ∃ k : ℕ, a+c*k ≡ b [MOD p] := by
  have : NeZero p := ⟨hp⟩
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime c p).mpr hc
  refine ⟨(↑u⁻¹ * ((b:ZMod p) - a)).val, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ← hu, Units.mul_inv_cancel_left,
    add_sub_cancel]

lemma lift_linear {a b m c p : ℕ} (hp : p ≠ 0) (hc : c.Coprime p)
    (h : a ≡ b [MOD m]) :
    ∃ k : ℕ, a + m*k*c ≡ b [MOD m*p] := by
  obtain ⟨k,hk⟩ := solve_mod (a/m) (b/m) hp hc
  refine ⟨k, ?_⟩
  calc
    a + m*k*c = a%m + m*(a/m+c*k) := by
      rw [mul_add, ← add_assoc, Nat.mod_add_div]
      ring
    _ ≡ b%m + m*(b/m) [MOD m*p] := by
      rw [show a%m = b%m from h]
      exact (hk.mul_left' m).add_left _
    _ = b := Nat.mod_add_div _ _

lemma add_vanish (a m p k : ℕ) (hpm : p ∣ m) :
    a + m^2*k ≡ a [MOD m*p] := by
  have h : m*p ∣ m^2*k := by rw [sq]; exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ hpm) _
  simpa using (Nat.modEq_zero_iff_dvd.mpr h).add_left a

lemma coprime_congr {a b m : ℕ} (h : a ≡ b [MOD m]) (hc : b.Coprime m) : a.Coprime m :=
  h.gcd_eq.trans hc

lemma local_lift {n m p : ℕ} (hp : p.Prime) (hm : p ∣ m)
    (h : LocalRep n m) : LocalRep n (m*p) := by
  obtain ⟨x,b,z,hf,hb,hb'⟩ := h
  have h₁ := hb.of_dvd_right hm
  have h₂ := hb'.of_dvd_right hm
  by_cases hp2 : p = 2
  · subst p
    have hd : (2*z+1).Coprime 2 := by
      rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
      omega
    obtain ⟨k,hk⟩ := lift_linear (by decide) hd hf
    refine ⟨x,b,z+m*k,?_,hb.mul_right h₁,hb'.mul_right h₂⟩
    rw [show form x b (z+m*k) = form x b z + m*k*(2*z+1) + m^2*k^2 by unfold form; ring]
    exact (add_vanish _ _ _ _ hm).trans hk
  · have hd : (2*(2*b+1)).Coprime p :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr
        (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)).mul_left h₂
    obtain ⟨k,hk⟩ := lift_linear hp.ne_zero hd hf
    have hbk : b+m*k ≡ b [MOD m] := by
      simp [Nat.ModEq]
    have h1 := coprime_congr (hbk.add_right 1) hb
    have h2 := coprime_congr ((hbk.mul_left 2).add_right 1) hb'
    refine ⟨x,b+m*k,z,?_,h1.mul_right (h1.of_dvd_right hm),h2.mul_right (h2.of_dvd_right hm)⟩
    rw [show form x (b+m*k) z = form x b z + m*k*(2*(2*b+1)) + m^2*(2*k^2) by
      unfold form; ring]
    exact (add_vanish _ _ _ _ hm).trans hk


lemma form_congr {x b z x' b' z' m : ℕ} (hx : x ≡ x' [MOD m])
    (hb : b ≡ b' [MOD m]) (hz : z ≡ z' [MOD m]) :
    form x b z ≡ form x' b' z' [MOD m] :=
  (((hx.pow 4).mul_left 2).add ((hb.mul_left 2).mul (hb.add_right 1))).add (hz.mul (hz.add_right 1))

lemma local_all (n m : ℕ) (hm : m ≠ 0) : LocalRep n m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact ⟨0,0,0,Nat.modEq_one,by decide,by decide⟩
  | prime_pow p j hp hj =>
    clear hm
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hj' : j = 0
      · simpa [hj'] using local_prime n p hp
      · rw [pow_succ]
        exact local_lift hp (dvd_pow_self p hj') (ih (by omega))
  | coprime a b ha hb hab iha ihb =>
    obtain ⟨x,r,z,hf,hr,hr'⟩ := iha (by omega)
    obtain ⟨y,s,w,hg,hs,hs'⟩ := ihb (by omega)
    obtain ⟨X,hx,hy⟩ := Nat.chineseRemainder hab x y
    obtain ⟨B,hb₁,hb₂⟩ := Nat.chineseRemainder hab r s
    obtain ⟨Z,hz,hw⟩ := Nat.chineseRemainder hab z w
    exact ⟨X,B,Z,(Nat.modEq_and_modEq_iff_modEq_mul hab).mp
      ⟨(form_congr hx hb₁ hz).trans hf,(form_congr hy hb₂ hw).trans hg⟩,
      (coprime_congr (hb₁.add_right 1) hr).mul_right (coprime_congr (hb₂.add_right 1) hs),
      (coprime_congr ((hb₁.mul_left 2).add_right 1) hr').mul_right
        (coprime_congr ((hb₂.mul_left 2).add_right 1) hs')⟩

lemma first_prime (n d : ℕ) (hd : d ≠ 0) :
    ∃ x b z, form x b z ≡ 2*n [MOD d] ∧ (b+1).Prime ∧
      (b+1).Coprime d ∧ (2*b+1).Coprime d := by
  obtain ⟨x,c,z,hf,hc,hc'⟩ := local_all n d hd
  obtain ⟨_ | b, hq, hq', he⟩ := Nat.forall_exists_prime_gt_and_modEq 0 hd hc
  · omega
  have hb : b ≡ c [MOD d] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) he
  exact ⟨x,b,z,(form_congr (.refl _) hb (.refl _)).trans hf,hq',
    coprime_congr he hc,coprime_congr ((hb.mul_left 2).add_right 1) hc'⟩

lemma second_prime (b z d B : ℕ) (hd : d ≠ 0) (hb : (b+1).Coprime d)
    (hb' : (2*b+1).Coprime d) :
    ∃ w, B < w ∧ (b+d*w+1).Prime ∧ w*(2*b+1+d*w) ≡ 2*z+1 [MOD d] := by
  obtain ⟨L,hL⟩ := solve_mod 0 (2*z+1) hd hb'
  rw [zero_add] at hL
  have hres : b+1+d*L ≡ b+1 [MOD d] := by
    simp [Nat.ModEq]
  obtain ⟨P,hP,hprime,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (b+1+d*B)
    (pow_ne_zero 2 hd) ((Nat.coprime_pow_right_iff (by decide : 0 < 2) _ _).mpr
      (coprime_congr hres hb))
  have hq : b+1 ≡ P [MOD d] :=
    (hmod.of_dvd (dvd_pow_self d (by decide)) |>.trans hres).symm
  obtain ⟨w,hw⟩ := (Nat.modEq_iff_dvd' (by omega : b+1 ≤ P)).mp hq
  have he : P = b+1+d*w := by omega
  rw [he, sq] at hmod
  have hew : w ≡ L [MOD d] :=
    Nat.ModEq.mul_left_cancel' hd (Nat.ModEq.add_left_cancel (.refl _) hmod)
  refine ⟨w, ?_, ?_, ?_⟩
  · by_contra! h
    have := Nat.mul_le_mul_left d h
    omega
  · rwa [show b+d*w+1 = P by omega]
  · have h : 2*b+1+d*w ≡ 2*b+1 [MOD d] := by
      simp [Nat.ModEq]
    rw [mul_comm]
    exact (h.mul hew).trans hL


lemma triangular_shift {m z W : ℕ} (hm : 0 < m) (hW : 2*z+1+2*(4*m) < W)
    (he : W ≡ 2*z+1 [MOD 4*m]) :
    ∃ s, 0 < s ∧ W = 2*s + 2*(4*m)+1 ∧ s+2*(4*m) ≡ z [MOD 2*m] := by
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' (show 2*z+1 ≤ W by omega)).mp he.symm
  have h2 : 2 < t := by
    by_contra! h
    have := Nat.mul_le_mul_left (4*m) h
    omega
  refine ⟨z+2*m*(t-2),?_,?_,?_⟩
  · have : 0 < t-2 := by omega
    positivity
  · have ht' : W = 2*z+1+4*m*t := by omega
    conv_lhs => rw [ht', ← Nat.sub_add_cancel h2.le]
    ring
  · rw [add_assoc, show 2*m*(t-2)+2*(4*m) = 2*m*(t-2+4) by ring]
    simp [Nat.ModEq]

lemma collision {b d w s : ℕ} (h : w*(2*b+1+d*w) = 2*s+2*d+1) :
    (b+d*w+1)*(b+d*w)+tri s = (b+1)*b+tri (s+2*d) := by
  have ht := tri_twice (s+2*d)
  have hs := tri_twice s
  have hw := congrArg (fun a => d*a) h
  nlinarith only [ht, hs, hw]

lemma prime_weight {b : ℕ} (hb : (b+1).Prime) :
    ((b+1)^2).totient = (b+1)*b := by
  rw [square_weight _ hb.pos, Nat.totient_prime hb, Nat.add_sub_cancel]

theorem two_in_progression (n m B : ℕ) (hm : 0 < m) :
    ∃ N > B, N ≡ n [MOD m] ∧ 1 < a N := by
  let d := 4*m
  have hd : 0 < d := by unfold d; omega
  obtain ⟨x,b,z,hf,hq,hb,hb'⟩ := first_prime n d hd.ne'
  obtain ⟨w,hw,hP,hmod⟩ := second_prime b z d (2*z+1+2*d+B) hd.ne' hb hb'
  have hw' : 2*z+1+2*d < w*(2*b+1+d*w) :=
    lt_of_lt_of_le (by omega : 2*z+1+2*d < w) (Nat.le_mul_of_pos_right w (by omega))
  obtain ⟨s,hs,hW,hsz⟩ := triangular_shift hm hw' hmod
  let N := x^4 + (b+1)*b + tri (s+2*d)
  have he : x^4 + (b+d*w+1)*(b+d*w) + tri s = N := by
    unfold N
    rw [add_assoc, collision hW, ← add_assoc]
  refine ⟨N,?_,?_,?_⟩
  · have h1 := Nat.le_mul_of_pos_left w hd
    have h2 := Nat.le_mul_of_pos_left (b+d*w) (by omega : 0 < b+d*w+1)
    omega
  · apply Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0)
    rw [show 2*N = form x b (s+2*d) by
      unfold N form
      rw [mul_add, tri_twice]
      ring]
    exact (form_congr (.refl _) (.refl _) hsz).trans
      (hf.of_dvd (show 2*m ∣ d from ⟨2, by unfold d; ring⟩))
  · apply (Set.one_lt_ncard (reps_finite N)).mpr
    refine ⟨(x,b+1,s+2*d),⟨hq.pos,by change 0 < s+2*d; omega,?_⟩,
      (x,b+d*w+1,s),⟨hP.pos,hs,?_⟩,?_⟩
    · change x^4+((b+1)^2).totient+tri (s+2*d) = N
      rw [prime_weight hq]
    · change x^4+((b+d*w+1)^2).totient+tri s = N
      rwa [prime_weight hP]
    · intro h
      have : s+2*d = s := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) h
      omega


lemma floor_aux (f : ℕ → ℕ) (hf : f 0 = 0) (hs : ∀ i, f i < f (i+1))
    (r t : ℕ) (hr : r ≤ f t) :
    ∃ i ≤ t, f i ≤ r ∧ r < f (i+1) := by
  induction t with
  | zero => exact ⟨0,le_rfl, by omega, hr.trans_lt (hs 0)⟩
  | succ t ih =>
    by_cases h : r < f (t+1)
    · by_cases h' : r ≤ f t
      · obtain ⟨i,hi,hi'⟩ := ih h'
        exact ⟨i,by omega,hi'⟩
      · exact ⟨t,by omega,by omega,h⟩
    · exact ⟨t+1, le_rfl, by omega, hr.trans_lt (hs _)⟩

lemma tri_succ (z : ℕ) : tri (z+1) = tri z + z + 1 := by
  nlinarith [tri_twice (z+1), tri_twice z]

lemma fourth_gap {r t : ℕ} (ht : 0 < t) (hr : r ≤ t^4) :
    ∃ x e, x^4 + e = r ∧ e < 4*t^3 := by
  obtain ⟨x,hx,h₁,h₂⟩ := floor_aux (· ^ 4) (by decide)
    (fun i => Nat.pow_lt_pow_left (Nat.lt_succ_self i) (by decide)) r t hr
  refine ⟨x,r-x^4,Nat.add_sub_of_le h₁,?_⟩
  by_cases h : x = t
  · rw [h,Nat.sub_eq_zero_of_le hr]; positivity
  · have hx' : x+1 ≤ t := by omega
    have : (x+1)^4 ≤ x^4 + 4*(x+1)^3 := by nlinarith [Nat.zero_le (x^2)]
    have := Nat.pow_le_pow_left hx' 3
    omega

lemma greedy {n t y : ℕ} (ht : 0 < t) (hn : n ≤ tri (t^4)) (hy : y^2 < n) :
    ∃ x z e, 0 < z ∧ e < 4*t^3 ∧ x^4 + (y^2).totient + tri z + e = n := by
  have h := (Nat.totient_le (y^2)).trans_lt hy
  obtain ⟨z,hz,h₁,h₂⟩ := floor_aux tri (by decide)
    (by intro i; rw [tri_succ]; omega) (n-(y^2).totient) (t^4) (by omega)
  rw [tri_succ] at h₂
  have hz' : 0 < z := by
    by_contra! hz'
    rw [show z = 0 by omega, show tri 0 = 0 by decide] at h₂
    omega
  obtain ⟨x,e,he,he'⟩ := fourth_gap ht
    (show n-(y^2).totient-tri z ≤ t^4 by omega)
  exact ⟨x,z,e,hz',he',by omega⟩

open Finset in
theorem short_interval {n t Y k : ℕ} (ht : 0 < t) (hn : n ≤ tri (t^4))
    (hY : Y^2 < n) (hk : 4*t^3*k < Y) :
    ∃ N ≤ n, n < N + 4*t^3 ∧ k < a N := by
  classical
  have h : ∀ y ∈ Icc 1 Y, ∃ x z e,
      0 < z ∧ e < 4*t^3 ∧ x^4+(y^2).totient+tri z+e = n := by
    intro y hy
    exact greedy ht hn ((Nat.pow_le_pow_left (mem_Icc.mp hy).2 2).trans_lt hY)
  choose! x z e he using h
  obtain ⟨i,hi,hcard⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := Icc 1 Y) (t := range (4*t^3)) (f := e) (n := k)
    (fun y hy => mem_range.mpr (he y hy).2.1) (by simpa using hk)
  have hi' := mem_range.mp hi
  refine ⟨n-i,by omega,by omega,lt_of_lt_of_le hcard ?_⟩
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun y => (x y,y,z y)) ?_ ?_ (reps_finite (n-i))
  · intro y hy
    obtain ⟨hm,hi''⟩ := mem_filter.mp hy
    obtain ⟨hz,_,heq⟩ := he y hm
    exact ⟨(mem_Icc.mp hm).1,hz,show x y ^ 4 + (y ^ 2).totient + tri (z y) = n-i by omega⟩
  · exact fun _ _ _ _ h => congrArg (fun v : ℕ × ℕ × ℕ => v.2.1) h



open Finset

def weight (x y : ℕ) := x^4 + (y^2).totient
abbrev Triple := ℕ × ℕ × ℕ
def value (u : Triple) := weight u.1 u.2.1 + tri u.2.2
def xs (t : ℕ) := Ico t (2*t)
def ys (t : ℕ) := Icc 1 (t^2)
def box (t : ℕ) := xs t ×ˢ ys t ×ˢ ys t
def hits (t : ℕ) := ((box t) ×ˢ (box t)).filter fun uv => value uv.1 = value uv.2
def diagonal (t : ℕ) := (hits t).filter fun uv => uv.1.2.2 = uv.2.2.2
def offdiag (t : ℕ) := (hits t).filter fun uv => uv.1.2.2 ≠ uv.2.2.2

lemma xs_card (t : ℕ) : #(xs t) = t := by simp [xs]; omega
lemma ys_card (t : ℕ) : #(ys t) = t^2 := by simp [ys]
lemma box_card (t : ℕ) : #(box t) = t^5 := by simp [box, xs_card, ys_card]; ring

lemma box_mem {t x y z : ℕ} : (x,y,z) ∈ box t ↔
    (t ≤ x ∧ x < 2*t) ∧ (1 ≤ y ∧ y ≤ t^2) ∧ 1 ≤ z ∧ z ≤ t^2 := by
  simp [box,xs,ys]

lemma weight_le {t x y : ℕ} (hx : x ∈ xs t) (hy : y ∈ ys t) :
    weight x y ≤ 17*t^4 := by
  have h := Nat.pow_le_pow_left (mem_Ico.mp hx).2.le 4
  have h' := (Nat.totient_le _).trans (Nat.pow_le_pow_left (mem_Icc.mp hy).2 2)
  unfold weight
  nlinarith only [h,h']

lemma box_value {t : ℕ} {u : Triple} (h : u ∈ box t) :
    t^4 ≤ value u ∧ value u ≤ 18*t^4 := by
  obtain ⟨x,y,z⟩ := u
  obtain ⟨hx,hy,hz⟩ := box_mem.mp h
  change t^4 ≤ weight x y + tri z ∧ weight x y + tri z ≤ 18*t^4
  constructor
  · unfold weight
    exact le_trans (Nat.pow_le_pow_left hx.1 4) (by omega)
  · have ht : tri z ≤ z^2 := by nlinarith [tri_twice z,hz.1]
    have hw := weight_le (t := t) (x := x) (y := y) (mem_Ico.mpr hx) (mem_Icc.mpr hy)
    nlinarith only [hw, ht, Nat.pow_le_pow_left hz.2 2]

def DivBound (t D : ℕ) := ∀ n ≤ 36*t^4, #n.divisors ≤ D

lemma diag_bound {t D : ℕ} (h : DivBound t D) : #(diagonal t) ≤ D*t^6 := by
  rw [show t^6 = #(box t ×ˢ xs t) by rw [card_product,box_card,xs_card];ring]
  refine card_le_mul_card_image_of_maps_to
    (f := fun uv => (uv.1,uv.2.1)) ?_ D ?_
  · rintro ⟨u,v⟩ huv
    obtain ⟨hm,_⟩ := mem_filter.mp (mem_filter.mp huv).1
    exact mem_product.mpr ⟨(mem_product.mp hm).1, (mem_product.mp (mem_product.mp hm).2).1⟩
  rintro ⟨⟨x,y,z⟩,x'⟩ hu
  have hle : value (x,y,z) ≤ 18*t^4 := (box_value (mem_product.mp hu).1).2
  apply le_trans _ (h (value (x,y,z) - (x'^4+tri z)) (by omega))
  refine card_le_card_of_injOn (fun uv => uv.2.2.1) ?_ ?_
  · rintro ⟨⟨a,b,c⟩,⟨e,f,g⟩⟩ hm
    simp only [mem_coe, mem_filter, hits, diagonal, mem_product,
      Prod.mk.injEq] at hm
    rcases hm with ⟨⟨⟨⟨_,hv⟩,he⟩,rfl⟩,⟨⟨rfl,rfl,rfl⟩,rfl⟩⟩
    have hf : 0 < f := (box_mem.mp hv).2.1.1
    rw [he]
    simp only [value, weight, square_weight f hf]
    rw [show e^4+f*f.totient+tri c-(e^4+tri c) = f*f.totient by omega]
    exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,(Nat.mul_pos hf (Nat.totient_pos.mpr hf)).ne'⟩
  · rintro ⟨⟨a,b,c⟩,⟨e,f,g⟩⟩ h₁ ⟨⟨i,j,k⟩,⟨l,o,p⟩⟩ h₂ he
    simp only [mem_coe, mem_filter, diagonal, Prod.mk.injEq] at h₁ h₂
    change f = o at he
    simp only [Prod.mk.injEq]
    grind


lemma tri_diff {a b z w : ℕ} (he : a+tri z = b+tri w) :
    (z+w+1)*z + 2*a = (z+w+1)*w + 2*b := by
  nlinarith only [tri_twice z, tri_twice w, he]

lemma tri_divisor {a b z w : ℕ} (he : a+tri z = b+tri w) (hne : z ≠ w) :
    z+w+1 ∈ (2*(a-b+(b-a))).divisors := by
  have ht := tri_diff he
  apply Nat.mem_divisors.mpr
  rcases lt_or_gt_of_ne hne with h | h
  · have hp := Nat.mul_lt_mul_of_pos_left h (by omega : 0 < z+w+1)
    refine ⟨⟨w-z, ?_⟩,by omega⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  · have hp := Nat.mul_lt_mul_of_pos_left h (by omega : 0 < z+w+1)
    refine ⟨⟨z-w, ?_⟩,by omega⟩
    rw [Nat.mul_sub_left_distrib]
    omega

lemma tri_unique {a b z w u v : ℕ} (he : a+tri z = b+tri w) (he' : a+tri u = b+tri v)
    (hs : z+w+1 = u+v+1) : z = u ∧ w = v := by
  have h := tri_diff he
  have h' := tri_diff he'
  rw [← hs] at h'
  have heq : (z+w+1)*(z+v) = (z+w+1)*(u+w) := by rw [mul_add,mul_add]; omega
  have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < z+w+1) heq
  omega

lemma off_bound {t D : ℕ} (h : DivBound t D) : #(offdiag t) ≤ D*t^6 := by
  rw [show t^6 = #((xs t ×ˢ ys t) ×ˢ (xs t ×ˢ ys t)) by
    simp only [card_product, xs_card,ys_card]; ring]
  refine card_le_mul_card_image_of_maps_to
    (f := fun uv => ((uv.1.1,uv.1.2.1),(uv.2.1,uv.2.2.1))) ?_ D ?_
  · rintro ⟨u,v⟩ huv
    simp only [offdiag,hits,mem_filter,mem_product,box] at huv ⊢
    tauto
  rintro ⟨⟨x,y⟩,⟨a,b⟩⟩ hu
  simp only [mem_product] at hu
  have h1 := weight_le hu.1.1 hu.1.2
  have h2 := weight_le hu.2.1 hu.2.2
  apply le_trans _ (h (2*(weight x y-weight a b+(weight a b-weight x y))) (by omega))
  refine card_le_card_of_injOn (fun uv => uv.1.2.2+uv.2.2.2+1) ?_ ?_
  · rintro ⟨⟨i,j,z⟩,⟨k,l,w⟩⟩ hm
    simp only [mem_coe,mem_filter,hits,offdiag,Prod.mk.injEq] at hm
    rcases hm with ⟨⟨⟨_,he⟩,hne⟩,⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩⟩
    exact tri_divisor he hne
  · rintro ⟨⟨i,j,z⟩,⟨k,l,w⟩⟩ hm ⟨⟨c,d,u⟩,⟨e,f,v⟩⟩ hn he
    simp only [mem_coe,mem_filter,hits,offdiag,Prod.mk.injEq] at hm hn
    rcases hm with ⟨⟨⟨_,h₁⟩,_⟩,⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩⟩
    rcases hn with ⟨⟨⟨_,h₂⟩,_⟩,⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩⟩
    simp only [value] at h₁ h₂
    obtain ⟨rfl,rfl⟩ := tri_unique h₁ h₂ he
    rfl

lemma hits_bound {t D : ℕ} (h : DivBound t D) : #(hits t) ≤ 2*(D*t^6) := by
  have he : #(diagonal t) + #(offdiag t) = #(hits t) :=
    card_filter_add_card_filter_not ..
  have := diag_bound h
  have := off_bound h
  omega


lemma collision_cs (t : ℕ) (s : Finset ℕ) :
    #{u ∈ box t | value u ∈ s}^2 ≤ #s * #(hits t) := by
  rw [← sum_card_fiberwise_eq_card_filter]
  apply le_trans (b := #s * ∑ i ∈ s, #{u ∈ box t | value u = i}^2)
  · simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) s 1
      (fun i => #{u ∈ box t | value u = i})
  · apply Nat.mul_le_mul_left
    have he (i : ℕ) :
        #{u ∈ box t | value u = i}^2 = #{uv ∈ hits t | value uv.1 = i} := by
      rw [sq, ← card_product]
      congr 1
      ext ⟨u,v⟩
      simp only [hits, mem_product,mem_filter]
      grind
    simp_rw [he]
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le .. 

noncomputable def abundant (t k : ℕ) := (Icc (t^4) (18*t^4)).filter fun i => k < a i

lemma few_small {t k : ℕ} (ht : 0 < t) :
    #{u ∈ box t | value u ∉ abundant t k} ≤ k*(18*t^4) := by
  have he : 18*t^4 = #(Icc 1 (18*t^4)) := by simp
  rw [he]
  refine card_le_mul_card_image_of_maps_to (f := value) ?_ k ?_
  · intro u hu
    obtain ⟨hl,hr⟩ := box_value (mem_filter.mp hu).1
    exact mem_Icc.mpr ⟨le_trans (by positivity : 0 < t^4) hl,hr⟩
  intro i _
  by_cases hi : k < a i
  · rw [filter_eq_empty_iff.mpr ?_,card_empty]
    · exact Nat.zero_le _
    intro u hu hval
    obtain ⟨hm,hne⟩ := mem_filter.mp hu
    apply hne
    exact mem_filter.mpr ⟨mem_Icc.mpr (box_value hm),hval.symm ▸ hi⟩
  · apply le_trans _ (le_of_not_gt hi)
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ (reps_finite i)
    rintro ⟨x,y,z⟩ h
    obtain ⟨hu,hval⟩ := mem_filter.mp h
    obtain ⟨_,hy,hz⟩ := box_mem.mp (mem_filter.mp hu).1
    exact ⟨hy.1,hz.1,hval⟩

theorem abundance {t k D : ℕ} (ht : 0 < t) (hk : 36*k ≤ t) (hD : DivBound t D) :
    t^4 ≤ 8*D*#(abundant t k) := by
  let s := abundant t k
  have h1 : t^5 ≤ 2*#{u ∈ box t | value u ∈ s} := by
    have he : #{u ∈ box t | value u ∈ s} + #{u ∈ box t | value u ∉ s} = t^5 :=
      (card_filter_add_card_filter_not _).trans (box_card t)
    have h' := few_small (k := k) ht
    change #{u ∈ box t | value u ∉ s} ≤ k*(18*t^4) at h'
    nlinarith only [he,h',Nat.mul_le_mul_right (t^4) hk]
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < t^6)
  calc
    t^4 * t^6 = (t^5)^2 := by ring
    _ ≤ (2*#{u ∈ box t | value u ∈ s})^2 := Nat.pow_le_pow_left h1 _
    _ = 4 * #{u ∈ box t | value u ∈ s}^2 := by ring
    _ ≤ 4 * (#s * (2*(D*t^6))) := Nat.mul_le_mul_left _
      ((collision_cs t s).trans (Nat.mul_le_mul_left _ (hits_bound hD)))
    _ = 8*D*#(abundant t k)*t^6 := by unfold s; ring



lemma prime_power_bound (p e j : ℕ) (hp : 2 ≤ p) (hj : 0 < j) :
    (e+1)^j ≤ (if p < 2^j then j^j else 1) * p^e := by
  split_ifs with h
  · have he : e+1 ≤ j*(2^(e/j)) := by
      apply le_trans _ (Nat.mul_le_mul_left j (show e/j+1 ≤ 2^(e/j) from Nat.lt_two_pow_self))
      rw [mul_add, mul_one]
      have := Nat.mod_add_div e j
      have := Nat.mod_lt e hj
      omega
    calc
      (e+1)^j ≤ (j*2^(e/j))^j := Nat.pow_le_pow_left he _
      _ = j^j*2^(e/j*j) := by rw [mul_pow,pow_mul]
      _ ≤ j^j*p^e := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right
        (by decide : 0 < 2) (Nat.div_mul_le_self e j)).trans (Nat.pow_le_pow_left hp _))
  · rw [one_mul]
    calc
      (e+1)^j ≤ (2^e)^j := Nat.pow_le_pow_left Nat.lt_two_pow_self _
      _ = (2^j)^e := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ p^e := Nat.pow_le_pow_left (by omega) _

lemma divisor_power (n j : ℕ) (hj : 0 < j) :
    (#n.divisors)^j ≤ (j^j)^(2^j)*n := by
  by_cases hn : n = 0
  · simp [hn,hj.ne']
  have he : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hn
  have hsmall : #{p ∈ n.primeFactors | p < 2^j} ≤ 2^j := by
    apply le_trans (b := #(range (2^j))) (card_le_card ?_) (by simp)
    intro p hp
    exact mem_range.mpr (mem_filter.mp hp).2
  rw [Nat.card_divisors hn, ← prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < 2^j then j^j else 1)*p^n.factorization p :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp =>
        prime_power_bound p _ _ (Nat.prime_of_mem_primeFactors hp).two_le hj
    _ = (j^j)^#{p ∈ n.primeFactors | p < 2^j}*n := by
      rw [prod_mul_distrib,he,← prod_filter,prod_const]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) hsmall)

theorem abundance_power {t k j : ℕ} (ht : 0 < t) (hk : 36*k ≤ t) (hj : 0 < j) :
    (t^4)^(j-1) ≤ 8^j*(j^j)^(2^j)*36*(#(abundant t k))^j := by
  obtain ⟨n,hn,hmax⟩ := (range (36*t^4+1)).exists_max_image
    (fun i => #i.divisors) (nonempty_range_add_one)
  have hD : DivBound t (#n.divisors) := fun i hi => hmax i (mem_range.mpr (by omega))
  have hdiv := (divisor_power n j hj).trans
    (Nat.mul_le_mul_left _ (show n ≤ 36*t^4 from Nat.le_of_lt_succ (mem_range.mp hn)))
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < t^4)
  calc
    _ = (t^4)^j := by rw [← pow_succ, Nat.sub_add_cancel hj]
    _ ≤ (8 * #n.divisors * #(abundant t k))^j := Nat.pow_le_pow_left (abundance ht hk hD) j
    _ = 8^j * (#n.divisors)^j * (#(abundant t k))^j := by rw [mul_pow,mul_pow]
    _ ≤ 8^j * ((j^j)^(2^j)*(36*t^4)) * (#(abundant t k))^j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdiv)
    _ = _ := by ring


namespace Products


abbrev Quad := ℕ × ℕ × ℕ × ℕ

def block (L r : ℕ) : Finset Quad :=
  (Icc 1 r ×ˢ Icc 1 (L/r) ×ˢ Icc 1 (L/r)).image fun p =>
    (p.2.1*r,p.1*p.2.2,p.2.1*p.1,r*p.2.2)

def models (L : ℕ) := (Icc 1 L).biUnion (block L)
def flip (v : Quad) : Quad := (v.2.2.1,v.2.2.2,v.1,v.2.1)
def allModels (L : ℕ) := models L ∪ (models L).image flip

lemma block_mem {L g r s u : ℕ} (hg : 0 < g) (hs : 0 < s) (hr : 0 < r)
    (hu : 0 < u) (hle : s ≤ r) (ha : g*r ≤ L) (hd : r*u ≤ L) :
    (g*r,s*u,g*s,r*u) ∈ models L := by
  have hr' := (Nat.le_mul_of_pos_left r hg).trans ha
  refine mem_biUnion.mpr ⟨r,mem_Icc.mpr ⟨hr,hr'⟩,mem_image.mpr ⟨(s,g,u),?_,rfl⟩⟩
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨hs,hle⟩,mem_product.mpr
    ⟨mem_Icc.mpr ⟨hg,(Nat.le_div_iff_mul_le hr).mpr ha⟩,
     mem_Icc.mpr ⟨hu,(Nat.le_div_iff_mul_le hr).mpr (by rwa [mul_comm])⟩⟩⟩

lemma parametrize {L a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha' : a ≤ L) (hb' : b ≤ L) (hc' : c ≤ L) (hd' : d ≤ L) (he : a*b = c*d) :
    (a,b,c,d) ∈ allModels L := by
  let g := a.gcd c
  let r := a/g
  let s := c/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left c ha
  have hr : g*r = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a c)
  have hs : g*s = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right a c)
  have h₁ : 0 < r := Nat.pos_of_mul_pos_left (hr.symm ▸ ha : 0 < g*r)
  have h₂ : 0 < s := Nat.pos_of_mul_pos_left (hs.symm ▸ hc : 0 < g*s)
  have hcop : r.Coprime s := Nat.coprime_div_gcd_div_gcd hg
  have hx : r*b = s*d := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rwa [← mul_assoc,← mul_assoc,hr,hs]
  obtain ⟨u,hu⟩ := hcop.symm.dvd_of_dvd_mul_left (show s ∣ r*b from ⟨d,hx⟩)
  have hu' : 0 < u := Nat.pos_of_mul_pos_left (hu ▸ hb : 0 < s*u)
  have hd : d = r*u := by
    apply Nat.eq_of_mul_eq_mul_left h₂
    rw [← hx,hu]; ring
  rw [← hr, ← hs, hu, hd]
  rcases le_total s r with h|h
  · exact mem_union_left _ (block_mem hg h₂ h₁ hu' h (hr.trans_le ha') (hd.symm.trans_le hd'))
  · exact mem_union_right _ (mem_image.mpr ⟨_,
      block_mem hg h₁ h₂ hu' h (hs.trans_le hc') (hu.symm.trans_le hb'),rfl⟩)

lemma model_card (L : ℕ) : (#(models L) : ℝ) ≤ (L:ℝ)^2 * harmonic L := by
  have h : #(models L) ≤ ∑ r ∈ Icc 1 L, r*(L/r)*(L/r) := by
    apply card_biUnion_le.trans
    refine sum_le_sum fun r _ => card_image_le.trans ?_
    simp [mul_assoc]
  apply le_trans (Nat.cast_le.mpr h)
  rw [harmonic_eq_sum_Icc,Rat.cast_sum,mul_sum,Nat.cast_sum]
  refine sum_le_sum fun r hr => ?_
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (mem_Icc.mp hr).1
  have hq : ((L/r:ℕ):ℝ)*r ≤ L := by exact_mod_cast Nat.div_mul_le_self L r
  rw [Rat.cast_inv,Rat.cast_natCast,Nat.cast_mul,Nat.cast_mul,← div_eq_mul_inv]
  apply (le_div_iff₀ hr').mpr
  convert! pow_le_pow_left₀ (by positivity) hq 2 using 1
  ring

lemma all_card (L : ℕ) : (#(allModels L) : ℝ) ≤ 2*(L:ℝ)^2 * harmonic L := by
  have h : #(allModels L) ≤ #(models L) + #(models L) :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  apply le_trans (Nat.cast_le.mpr h)
  rw [Nat.cast_add]
  linarith [model_card L]


abbrev Pair := ℕ × ℕ
def P (m : ℕ) := m.primesLE ×ˢ Icc 1 m
def Q (u : Pair) := (u.1^2).totient + tri u.2
def E (m : ℕ) := (P m ×ˢ P m).filter fun w => Q w.1 = Q w.2
def positive (m : ℕ) := (E m).filter fun w => w.1.1 > w.2.1

lemma pair_mem {m y z : ℕ} :
    (y,z) ∈ P m ↔ (y ≤ m ∧ y.Prime) ∧ 1 ≤ z ∧ z ≤ m := by
  simp [P,Nat.mem_primesLE]

lemma pair_twice {m y z : ℕ} (h : (y,z) ∈ P m) :
    2*Q (y,z)+2*y = 2*y^2 + z^2+z := by
  have hp := (pair_mem.mp h).1.2
  simp only [Q,square_weight _ hp.pos,Nat.totient_prime hp]
  have hy := congrArg (fun a => y*a) (Nat.sub_add_cancel hp.pos)
  nlinarith only [tri_twice z,hy]

lemma positive_facts {m y z p q : ℕ} (h : ((y,z),(p,q)) ∈ positive m) :
    z < q ∧ (q-z)*(q+z+1) = 2*(y-p)*(y+p-1) := by
  obtain ⟨h',hlt⟩ := mem_filter.mp h
  obtain ⟨hm,he⟩ := mem_filter.mp h'
  obtain ⟨h1,h2⟩ := mem_product.mp hm
  have hy := pair_twice h1
  have hp := pair_twice h2
  have hp' := (pair_mem.mp h2).1.2.pos
  change p < y at hlt
  change Q (y,z) = Q (p,q) at he
  have h3 : z < q := by
    by_contra! hq
    nlinarith [Nat.pow_le_pow_left hq 2]
  refine ⟨h3,?_⟩
  have h4 : y+p-1+1 = y+p := by omega
  have h5 : y-p+p = y := by omega
  have h6 : q-z+z = q := by omega
  zify [h3.le,hlt.le,show 1 ≤ y+p by omega] at hy hp he ⊢
  nlinarith only [hy,hp,he]

lemma positive_card (m : ℕ) : #(positive m) ≤ #(allModels (2*m)) := by
  refine card_le_card_of_injOn (fun w =>
    (w.2.2-w.1.2,w.2.2+w.1.2+1,2*(w.1.1-w.2.1),w.1.1+w.2.1-1)) ?_ ?_
  · rintro ⟨⟨y,z⟩,⟨p,q⟩⟩ h
    obtain ⟨hz,he⟩ := positive_facts h
    simp only [mem_coe,positive,E,mem_filter,mem_product,pair_mem] at h
    obtain ⟨⟨⟨⟨⟨hy,_⟩,_,hz'⟩,⟨⟨hp,hp'⟩,_,hq⟩⟩,_⟩,hh⟩ := h
    have := hp'.pos
    exact parametrize (by dsimp;omega) (by dsimp;omega) (by dsimp;omega)
      (by dsimp;omega) (by dsimp;omega) (by dsimp;omega) (by dsimp;omega) he
  · rintro ⟨⟨y,z⟩,⟨p,q⟩⟩ h ⟨⟨a,b⟩,⟨c,d⟩⟩ h' he
    have h₁ := (positive_facts h).1
    have h₂ := (positive_facts h').1
    have h₃ : p < y := (mem_filter.mp h).2
    have h₄ : c < a := (mem_filter.mp h').2
    simp only [Prod.mk.injEq] at he ⊢
    omega

lemma collision_card (m : ℕ) : #(E m) ≤ m^2 + 2*#(allModels (2*m)) := by
  have sub : E m ⊆ ((P m).image fun u => (u,u)) ∪ positive m ∪
      (positive m).image Prod.swap := by
    rintro ⟨⟨y,z⟩,⟨p,q⟩⟩ h
    rcases lt_trichotomy y p with hlt|rfl|hgt
    · refine mem_union_right _ (mem_image.mpr ⟨((p,q),(y,z)),?_,rfl⟩)
      obtain ⟨hu,he⟩ := mem_filter.mp h
      obtain ⟨h₁,h₂⟩ := mem_product.mp hu
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h₂,h₁⟩,he.symm⟩,hlt⟩
    · have he := (mem_filter.mp h).2
      change Q (y,z) = Q (y,q) at he
      simp only [Q,add_right_inj] at he
      have hqz : z = q := by nlinarith [tri_twice z,tri_twice q]
      subst q
      exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _
        (mem_product.mp (mem_filter.mp h).1).1))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,hgt⟩))
  have hP : #(P m) ≤ m^2 := by
    have h : m.primesLE ⊆ Icc 1 m := fun p hp => mem_Icc.mpr
      ⟨(Nat.mem_primesLE.mp hp).2.pos,(Nat.mem_primesLE.mp hp).1⟩
    rw [P,card_product,sq]
    simpa using Nat.mul_le_mul_right m (card_le_card h)
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (card_union_le _ _) card_image_le).trans
  apply (Nat.add_le_add_right (Nat.add_le_add_right card_image_le _) _).trans
  have := positive_card m
  omega


lemma slice_bound (x m : ℕ) (S : Finset ℕ) :
    #{p ∈ P m | value (x,p) ∈ S}^2 ≤ #S*#(E m) := by
  rw [← sum_card_fiberwise_eq_card_filter]
  apply le_trans (b := #S * ∑ i ∈ S, #{u ∈ P m | value (x,u) = i}^2)
  · simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) S 1
      (fun i => #{u ∈ P m | value (x,u) = i})
  apply Nat.mul_le_mul_left
  have he (i : ℕ) :
      #{u ∈ P m | value (x,u) = i}^2 = #{p ∈ E m | value (x,p.1) = i} := by
    rw [sq, ← card_product]
    congr 1
    ext ⟨u,v⟩
    simp only [E,mem_product,mem_filter]
    have heq (w : Pair) : value (x,w) = x^4+Q w := by simp [value,weight,Q,add_assoc]
    rw [heq u,heq v]
    grind
  simp_rw [he]
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_filter_le ..

lemma whole_bound (t m : ℕ) (S : Finset ℕ) :
    #{u ∈ xs t ×ˢ P m | value u ∈ S}^2 ≤ t^2*#S*#(E m) := by
  let f (x : ℕ) := #{p ∈ P m | value (x,p) ∈ S}
  have he : #{u ∈ xs t ×ˢ P m | value u ∈ S} = ∑ x ∈ xs t, f x := by
    simp only [f,card_filter,sum_product]
  rw [he]
  calc
    _ ≤ t * ∑ x ∈ xs t, f x ^ 2 := by
      simpa [xs_card] using sum_mul_sq_le_sq_mul_sq (R := ℕ) (xs t) 1 f
    _ ≤ t * ∑ _x ∈ xs t, #S * #(E m) :=
      Nat.mul_le_mul_left t (sum_le_sum fun x _ => slice_bound x m S)
    _ = _ := by simp [xs_card];ring

lemma common_lower {t k : ℕ} (ht : 0 < t)
    (hk : 36*t*k ≤ (t^2).primeCounting) :
    t*t^2*(t^2).primeCounting ≤
       2*#{u ∈ xs t ×ˢ P (t^2) | value u ∈ abundant t k} := by
  let B := xs t ×ˢ P (t^2)
  have hB : B ⊆ box t := by
    rintro ⟨x,y,z⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    have h' := pair_mem.mp hy
    exact box_mem.mpr ⟨mem_Ico.mp hx,⟨h'.1.2.pos,h'.1.1⟩,h'.2⟩
  have hc : #B = t*t^2*(t^2).primeCounting := by
    simp [B,P,xs_card,Nat.primesLE_card_eq_primeCounting]
    ring
  have hlo : #{u ∈ B | value u ∉ abundant t k} ≤ k*(18*t^4) :=
    (card_le_card (filter_subset_filter _ hB)).trans (few_small ht)
  have he : #{u ∈ B | value u ∈ abundant t k} + #{u ∈ B | value u ∉ abundant t k} = #B :=
    card_filter_add_card_filter_not (s := B) (fun u => value u ∈ abundant t k)
  rw [hc] at he
  change _ ≤ 2*#{u ∈ B | value u ∈ abundant t k}
  have hhi := Nat.mul_le_mul_left (t*t^2) hk
  rw [show t*t^2*(36*t*k) = 2*(k*(18*t^4)) by ring] at hhi
  omega

lemma estimate_nat {t k : ℕ} (ht : 0 < t)
    (hk : 36*t*k ≤ (t^2).primeCounting) :
    (t^2)^2 * (t^2).primeCounting^2 ≤
      4*#(abundant t k)*((t^2)^2 + 2*#(allModels (2*t^2))) := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < t^2)
  calc
    _ = (t*t^2*(t^2).primeCounting)^2 := by ring
    _ ≤ (2*#{u ∈ xs t ×ˢ P (t^2) | value u ∈ abundant t k})^2 :=
      Nat.pow_le_pow_left (common_lower ht hk) _
    _ = 4*#{u ∈ xs t ×ˢ P (t^2) | value u ∈ abundant t k}^2 := by ring
    _ ≤ 4*(t^2 * #(abundant t k) * ((t^2)^2 + 2*#(allModels (2*t^2)))) :=
      Nat.mul_le_mul_left _ ((whole_bound _ _ _).trans (Nat.mul_le_mul_left _ (collision_card _)))
    _ = _ := by ring

theorem log_abundance {t k : ℕ} (ht : 0 < t)
    (hk : 36*t*k ≤ (t^2).primeCounting) :
    ((t^2).primeCounting : ℝ)^2 ≤
      4*(#(abundant t k):ℝ)*(17+16*Real.log (2*t^2)) := by
  have h := all_card (2*t^2)
  have h' := harmonic_le_one_add_log (2*t^2)
  have h'' := h.trans (mul_le_mul_of_nonneg_left h' (by positivity))
  have hn := Nat.cast_le (α := ℝ) |>.mpr (estimate_nat ht hk)
  push_cast at hn h''
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((t:ℝ)^2)^2)
  apply hn.trans
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left h'' (by norm_num : (0:ℝ) ≤ 2)) _) (by positivity))
  exact le_of_eq (by ring)
end Products
end Sun262982
