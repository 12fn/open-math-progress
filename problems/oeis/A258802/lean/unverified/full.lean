import Mathlib

/-!
# Permutable primes with two distinct digits in some base

Chai Wah Wu's OEIS sequence A258802 gives the least base in which the nth
prime has at least two different digits and every permutation of those digits
represents a prime. It gives zero when no such base exists. The conjecture
says that this happens precisely at the first two primes, 2 and 3.

Source: https://oeis.org/A258802
Credit: @RoaringRagnar
-/

namespace OMA.S_oeis_a258802

/-- Every rearrangement of the base-b digits of p evaluates to a prime,
and the representation contains at least two distinct digit values. -/
def GoodBase (p b : ℕ) : Prop :=
  2 ≤ b ∧
    (∃ u ∈ Nat.digits b p, ∃ v ∈ Nat.digits b p, u ≠ v) ∧
    ∀ digits : List ℕ, digits.Perm (Nat.digits b p) → (Nat.ofDigits b digits).Prime

end OMA.S_oeis_a258802

namespace A258802
open OMA.S_oeis_a258802

theorem pair_digits {p b c a : ℕ} (hb : 2 ≤ b) (hc : c < b)
    (ha : 0 < a) (hab : a < b) (he : p = c + b * a) :
    Nat.digits b p = [c,a] := by
  rw [he, Nat.digits_add b hb c a hc (.inr ha.ne'), Nat.digits_of_lt b a ha.ne' hab]

theorem base_bound {p b : ℕ} (hp : Nat.Prime p) (hg : GoodBase p b) :
    b < p - 1 := by
  obtain ⟨hb, ⟨x, hx, y, hy, hxy⟩, hall⟩ := hg
  by_contra! h
  rcases (show p < b ∨ p = b ∨ p = b + 1 by omega) with hs | rfl | rfl
  · rw [Nat.digits_of_lt b p hp.ne_zero hs] at hx hy
    simp only [List.mem_singleton] at hx hy
    exact hxy (hx.trans hy.symm)
  · have hd := pair_digits (p := p) (c := 0) (a := 1) hb (by omega) (by decide)
      (by omega) (by simp)
    rw [hd] at hall
    have h1 := hall [1,0] (List.perm_pair.mpr (.inr rfl))
    exact Nat.not_prime_one (by simpa [Nat.ofDigits_cons, Nat.ofDigits_singleton] using h1)
  · have hd := pair_digits (p := b+1) (c := 1) (a := 1) hb (by omega) (by decide)
      (by omega) (by omega)
    rw [hd] at hx hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false, or_self] at hx hy
    exact hxy (hx.trans hy.symm)

theorem five_le_of_good {p : ℕ} (hp : Nat.Prime p) (h : ∃ b, GoodBase p b) :
    5 ≤ p := by
  obtain ⟨b, hg⟩ := h
  have := base_bound hp hg
  have := hg.1
  have h4 : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
  omega

/-- Consequence for the least base of the nth prime in A258778. -/
theorem implies_A258778
    (h : ∀ p : ℕ, p.Prime → ((∃ b : ℕ, GoodBase p b) ↔ 5 ≤ p)) :
    ∀ n : ℕ, 2 < n →
      sInf {b : ℕ | 2 ≤ b ∧ ∀ l ∈ (Nat.digits b (Nat.nth Nat.Prime (n - 1))).permutations,
        Nat.Prime (Nat.ofDigits b l)} < Nat.nth Nat.Prime (n - 1) - 1 := by
  intro n hn
  have hp := Nat.prime_nth_prime (n - 1)
  have h5 : 5 ≤ Nat.nth Nat.Prime (n - 1) := by
    rw [← Nat.nth_prime_two_eq_five]
    exact (Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime).monotone (by omega)
  obtain ⟨b, hg⟩ := (h _ hp).mpr h5
  refine lt_of_le_of_lt (Nat.sInf_le ?_) (base_bound hp hg)
  exact ⟨hg.1, fun l hl => hg.2.2 l (List.mem_permutations.mp hl)⟩

theorem pair_iff {p b c a : ℕ} (hp : Nat.Prime p) (hb : 2 ≤ b) (hc : c < b)
    (ha : 0 < a) (hab : a < b) (he : p = c + b * a) :
    GoodBase p b ↔ c ≠ a ∧ Nat.Prime (a + b * c) := by
  unfold GoodBase
  rw [pair_digits hb hc ha hab he]
  constructor
  · rintro ⟨_, ⟨x,hx,y,hy,hne⟩,hall⟩
    constructor
    · rintro rfl
      simp only [List.mem_cons, List.mem_nil_iff, or_false, or_self] at hx hy
      exact hne (hx.trans hy.symm)
    · simpa only [Nat.ofDigits_cons, Nat.ofDigits_nil, mul_zero, add_zero] using
        hall [a,c] (List.perm_pair.mpr (.inr rfl))
  · rintro ⟨hne, hq⟩
    refine ⟨hb, ⟨c, by simp, a, by simp, hne⟩, ?_⟩
    intro l hl
    rcases List.perm_pair.mp hl with rfl | rfl
    · rwa [Nat.ofDigits_cons, Nat.ofDigits_singleton, ← he]
    · rwa [Nat.ofDigits_cons, Nat.ofDigits_singleton]

theorem desc_iff {p a : ℕ} (hp : Nat.Prime p) (ha : 2 ≤ a) (hl : a * (a + 1) ≤ p) :
    GoodBase p (p / a) ↔ Nat.Prime (a + p / a * (p % a)) := by
  have hc := Nat.mod_lt p (show 0 < a by omega)
  have hab : a + 1 ≤ p / a := by
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
    exact hl
  have he : p = p % a + p / a * a := by rw [Nat.mul_comm, Nat.mod_add_div]
  rw [pair_iff hp (by omega) (by omega) (by omega) (by omega) he, and_iff_right hc.ne]

theorem leading_one_iff {p c : ℕ} (hp : Nat.Prime p) (hc : 2 ≤ c) (hl : 2*c < p) :
    GoodBase p (p-c) ↔ Nat.Prime (1 + (p-c)*c) := by
  have he : p = c + (p-c) * 1 := by omega
  rw [pair_iff hp (by omega) (by omega) (by omega) (by omega) he, and_iff_right (by omega)]

theorem square_iff {p : ℕ} (hp : Nat.Prime p) :
    (∃ c, 2 ≤ c ∧ 2*c < p ∧ GoodBase p (p-c)) ↔
      ∃ x q : ℕ, 0 < x ∧ x + 4 ≤ p ∧ q.Prime ∧ p^2 + 4 = x^2 + 4*q := by
  constructor
  · rintro ⟨c,hc,hl,hg⟩
    refine ⟨p-2*c, _, by omega, by omega, (leading_one_iff hp hc hl).mp hg, ?_⟩
    zify [show c ≤ p by omega, show 2*c ≤ p by omega]
    ring
  · rintro ⟨x,q,hx,hxp,hq,he⟩
    have parity (n : ℕ) : n^2 % 2 = n % 2 := by
      rw [pow_two, Nat.mul_mod]
      rcases Nat.mod_two_eq_zero_or_one n with h|h <;> rw [h]
    have hpar : p % 2 = x % 2 := by
      rw [← parity p, ← parity x]
      omega
    let c := (p-x)/2
    have hcx : p = x + 2*c := by dsimp [c]; omega
    have hc : 2 ≤ c := by omega
    have hl : 2*c < p := by omega
    refine ⟨c,hc,hl,(leading_one_iff hp hc hl).mpr ?_⟩
    have hq' : 1 + (p-c)*c = q := by
      rw [show p-c = x+c by omega]
      rw [hcx] at he
      nlinarith
    rwa [hq']

theorem no_low_zero {p b : ℕ} (hp : 1 < p) (hg : GoodBase p b) :
    ¬ p ≡ 1 [MOD b^2] := by
  intro he
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hp.le).mp he.symm
  have hk0 : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega, mul_zero] at hk
    omega
  have hb := hg.1
  have heq : p = 1 + b * (b * k) := by rw [← mul_assoc, ← sq, ← hk]; omega
  have hd : Nat.digits b p = 1 :: 0 :: Nat.digits b k := by
    rw [heq, Nat.digits_add b hb 1 (b*k) hb (.inl one_ne_zero), Nat.digits_base_mul hb hk0]
  have hq := hg.2.2 (0 :: 1 :: Nat.digits b k) (by rw [hd]; exact List.Perm.swap ..)
  rw [Nat.ofDigits_cons, Nat.ofDigits_cons, Nat.ofDigits_digits, zero_add] at hq
  have hlt : b < b * (1 + b*k) := by
    rw [mul_add, mul_one]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hk0))
  have := (Nat.prime_def_lt.mp hq).2 _ hlt (dvd_mul_right ..)
  omega

def factors (t : ℕ) := (Finset.Icc 1 (t^2)).filter fun n => ¬ t ∣ n
def modulus (t : ℕ) := ∏ n ∈ factors t, n

theorem modulus_pos (t : ℕ) : 0 < modulus t := by
  apply Finset.prod_pos
  intro i hi
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1

theorem modulus_coprime {t : ℕ} (ht : t.Prime) : t.Coprime (modulus t) := by
  apply Nat.Coprime.prod_right
  intro i hi
  exact ht.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hi).2

theorem dvd_modulus {t n : ℕ} (hn : 0 < n) (hl : n ≤ t^2) (h : ¬t ∣ n) :
    n ∣ modulus t :=
  Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn,hl⟩,h⟩)

theorem block_pair {p t b a c : ℕ} (hpt : t^3 < p) (hr : p ≡ t [MOD modulus t])
    (ha : 0 < a) (hc : 0 < c) (hat : a^2 < t) (hct : c^2 < t)
    (hne : c ≠ a) (he : p = c + b*a) (hq : Nat.Prime (a+b*c)) : False := by
  let E := a^2 + c*(t-c)
  have htc : c < t := by nlinarith
  have hta : a < t := by nlinarith
  have hec : E + c^2 = a^2 + c*t := by
    unfold E
    rw [Nat.mul_sub, Nat.add_assoc, sq c, Nat.sub_add_cancel (Nat.mul_le_mul_left _ htc.le)]
  have hE : a < E := by
    have hh := Nat.mul_pos hc (Nat.sub_pos_of_lt htc)
    unfold E
    nlinarith
  have hEt : E ≤ t^2 := by nlinarith [Nat.mul_le_mul_right t htc]
  have hnot : ¬ t ∣ E := by
    intro hd
    have hm : c^2 ≡ a^2 [MOD t] := by
      calc
        _ ≡ E + c^2 [MOD t] := by
          simpa using (Nat.modEq_zero_iff_dvd.mpr hd).symm.add_right (c^2)
        _ = a^2 + c*t := hec
        _ ≡ a^2 [MOD t] := by
          simp
    have := hm.eq_of_lt_of_lt hct hat
    exact hne (by nlinarith)
  have hdiv := dvd_modulus (ha.trans hE) hEt hnot
  have hv : E ∣ a*(a+b*c) := by
    have hm : a*(a+b*c) + c^2 ≡ E + c^2 [MOD E] := by
      rw [hec, show a*(a+b*c) + c^2 = a^2 + c*p by rw [he]; ring]
      exact ((hr.of_dvd hdiv).mul_left c).add_left _
    exact (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) hm).dvd_iff (dvd_refl E) |>.mpr dvd_rfl
  have hbt : t^2 < b := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right a h, Nat.mul_le_mul_right (t^2) hta, Nat.le_self_pow
      (show 2 ≠ 0 by decide) t]
  have hlt : E < a+b*c := by nlinarith
  have hcop := hq.coprime_iff_not_dvd.mpr
    (show ¬ a+b*c ∣ E from fun h => hlt.not_ge (Nat.le_of_dvd (by omega) h))
  exact hE.not_ge (Nat.le_of_dvd ha (hcop.symm.dvd_of_dvd_mul_right hv))

theorem force_long {J B t p b : ℕ} (hJB : J ≤ B) (ht : B^2 < t)
    (ht1 : t ≡ 1 [MOD (B^2).factorial]) (hp : p.Prime)
    (hpt : t^3 < p) (hr : p ≡ t [MOD modulus t])
    (hg : GoodBase p b) (hs : ∀ d ∈ Nat.digits b p, d < J) :
    B < b ∧ 2 < (Nat.digits b p).length := by
  have hb := hg.1
  have hB : B < b := by
    by_contra! h
    have h1 := Nat.pow_le_pow_left h 2
    have h2 := h1.trans_lt ht
    have h3 := Nat.dvd_factorial (by nlinarith) h1
    have h4 : ¬ t ∣ b^2 := fun hd => h2.not_ge (Nat.le_of_dvd (by nlinarith) hd)
    have h5 := dvd_modulus (by nlinarith) (h2.le.trans (by nlinarith)) h4
    exact no_low_zero hp.one_lt hg ((hr.of_dvd h5).trans (ht1.of_dvd h3))
  refine ⟨hB, ?_⟩
  by_contra! hlen
  have hv := Nat.ofDigits_digits b p
  have hn : Nat.digits b p ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hp.ne_zero
  have h1 := base_bound hp hg
  have hmax : ∀ d ∈ Nat.digits b p, d^2 < t :=
    fun d hd => (Nat.pow_le_pow_left ((hs d hd).le.trans hJB) 2).trans_lt ht
  generalize hds : Nat.digits b p = ds at hlen hv hmax hn hs
  rcases ds with _ | ⟨c, _ | ⟨a, _ | ⟨e,es⟩⟩⟩
  · contradiction
  · rw [Nat.ofDigits_singleton] at hv
    have := hs c (by simp)
    omega
  · rw [Nat.ofDigits_cons, Nat.ofDigits_singleton] at hv
    have hcb : c < b := by have := hs c (by simp); omega
    have hab : a < b := by have := hs a (by simp); omega
    have ha : 0 < a := by
      by_contra! hh
      rw [show a = 0 by omega, mul_zero] at hv
      omega
    obtain ⟨hne,hq⟩ := (pair_iff hp hb hcb ha hab hv.symm).mp hg
    have hc : 0 < c := by
      by_contra! hh
      rw [show c = 0 by omega, zero_add] at hv
      have := hp.eq_one_or_self_of_dvd b (hv ▸ dvd_mul_right b a)
      rcases this with hh' | hh' <;> omega
    exact block_pair hpt hr ha hc (hmax a (by simp)) (hmax c (by simp)) hne hv.symm hq
  · simp at hlen

def encode (J b p : ℕ) := Nat.ofDigits J (Nat.digits b p)

theorem decode {J b p : ℕ} (hJ : 2 ≤ J) (hp : 0 < p)
    (hs : ∀ d ∈ Nat.digits b p, d < J) :
    Nat.digits J (encode J b p) = Nat.digits b p :=
  Nat.digits_ofDigits _ hJ _ hs (fun _ => Nat.getLast_digit_ne_zero _ hp.ne')

theorem code_bounds {J b p : ℕ} (hJ : 2 ≤ J) (hp : 0 < p)
    (hs : ∀ d ∈ Nat.digits b p, d < J)
    (hb : J^24 < b) (hl : 2 < (Nat.digits b p).length) :
    0 < encode J b p ∧ (encode J b p)^16 ≤ p ∧ b^2 ≤ p := by
  have hbj := (Nat.le_self_pow (by decide : 24 ≠ 0) J).trans_lt hb
  have hb' : 1 < b := by omega
  have hd := decode hJ hp hs
  have hem : 0 < encode J b p := by
    apply Nat.pos_of_ne_zero
    apply Nat.digits_ne_nil_iff_ne_zero (b := J) |>.mp
    rw [hd]
    exact Nat.digits_ne_nil_iff_ne_zero.mpr hp.ne'
  refine ⟨hem, ?_, (Nat.lt_digits_length_iff hb' p).mp hl⟩
  let d := (Nat.digits b p).length
  have hm : encode J b p < J^d := Nat.ofDigits_lt_base_pow_length hJ hs
  have hl' : 2 < d := hl
  calc
    _ ≤ (J^d)^16 := Nat.pow_le_pow_left hm.le _
    _ = J^(d*16) := (pow_mul ..).symm
    _ ≤ J^(24*(d-1)) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (J^24)^(d-1) := pow_mul ..
    _ ≤ b^(d-1) := Nat.pow_le_pow_left hb.le _
    _ ≤ p := (Nat.lt_digits_length_iff hb' p).mp (show d-1 < d by omega)

theorem weight_bound {p b m : ℝ} (hp : 0 < p) (hb : 0 < b) (hm : 0 < m)
    (hb2 : b^2 ≤ p) (hm16 : m^16 ≤ p) :
    Real.log p / p ≤ 8 * ((b ^ (3/2 : ℝ))⁻¹ * (m ^ (2 : ℝ))⁻¹) := by
  have h1 : b ^ (3/2 : ℝ) ≤ p ^ (3/4 : ℝ) := by
    rw [show (3/2 : ℝ) = (↑(2 : ℕ) : ℝ) * (3/4) by norm_num,
        Real.rpow_natCast_mul hb.le]
    exact Real.rpow_le_rpow (by positivity) hb2 (by norm_num)
  have h2 : m ^ (2 : ℝ) ≤ p ^ (1/8 : ℝ) := by
    rw [show (2 : ℝ) = (↑(16 : ℕ) : ℝ) * (1/8) by norm_num,
        Real.rpow_natCast_mul hm.le]
    exact Real.rpow_le_rpow (by positivity) hm16 (by norm_num)
  have h3 := Real.log_le_rpow_div hp.le (by norm_num : (0:ℝ) < 1/8)
  rw [← mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hp (by positivity)]
  calc
    _ ≤ (p ^ (1/8 : ℝ) / (1/8)) * (p ^ (3/4 : ℝ) * p ^ (1/8 : ℝ)) :=
      mul_le_mul h3 (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = 8 * (p ^ (1/8 + (3/4 + 1/8) : ℝ)) := by rw [Real.rpow_add hp, Real.rpow_add hp]; ring
    _ = _ := by norm_num

theorem weights_summable : Summable (fun x : ℕ × ℕ =>
    8 * (((x.1 : ℝ) ^ (3/2 : ℝ))⁻¹ * ((x.2 : ℝ) ^ (2 : ℝ))⁻¹)) := by
  apply Summable.mul_left
  exact (Real.summable_nat_rpow_inv.mpr (by norm_num : (1:ℝ) < 3/2)).mul_of_nonneg
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1:ℝ) < 2))
    (fun n => by change 0 ≤ ((n : ℝ) ^ (3/2 : ℝ))⁻¹; positivity)
    (fun n => by change 0 ≤ ((n : ℝ) ^ (2 : ℝ))⁻¹; positivity)

def sparse (J : ℕ) : Set ℕ :=
  {p | 0 < p ∧ ∃ b, J^24 < b ∧ 2 < (Nat.digits b p).length ∧
        ∀ d ∈ Nat.digits b p, d < J}

theorem sparse_summable {J : ℕ} (hJ : 2 ≤ J) :
    Summable (fun p : sparse J => Real.log (p : ℝ) / p) := by
  classical
  have hsel (p : sparse J) : ∃ b, J^24 < b ∧ 2 < (Nat.digits b p.val).length ∧
      ∀ d ∈ Nat.digits b p.val, d < J := p.property.2
  choose f hf using hsel
  let g (p : sparse J) := (f p, encode J (f p) p.val)
  have hrec (p : sparse J) : Nat.ofDigits (g p).1 (Nat.digits J (g p).2) = p.val := by
    dsimp only [g]
    rw [decode hJ p.property.1 (hf p).2.2, Nat.ofDigits_digits]
  have hinj : Function.Injective g := by
    intro x y he
    apply Subtype.ext
    calc
      x.val = _ := (hrec x).symm
      _ = _ := by rw [he]
      _ = y.val := hrec y
  refine Summable.of_nonneg_of_le ?_ ?_ (weights_summable.comp_injective hinj)
  · intro p
    have hp : (1:ℝ) ≤ (p.val : ℝ) := by exact_mod_cast (show 1 ≤ p.val from p.property.1)
    exact div_nonneg (Real.log_nonneg hp) (by positivity)
  · intro p
    obtain ⟨hb, hl, hs⟩ := hf p
    obtain ⟨hm,hm16,hb2⟩ := code_bounds hJ p.property.1 hs hb hl
    have hb0 : 0 < f p := by omega
    have hp : 0 < p.val := p.property.1
    exact weight_bound (by exact_mod_cast hp) (by exact_mod_cast hb0)
      (by exact_mod_cast hm) (by exact_mod_cast hb2) (by exact_mod_cast hm16)

open ArithmeticFunction vonMangoldt Filter

theorem prime_outside_sparse {J M t : ℕ} (hJ : 2 ≤ J) (hm : 0 < M)
    (hc : t.Coprime M) (N : ℕ) :
    ∃ p > N, p.Prime ∧ p ≡ t [MOD M] ∧ p ∉ sparse J := by
  by_contra! h
  let : NeZero M := ⟨hm.ne'⟩
  have hu : IsUnit (t : ZMod M) := (ZMod.isUnit_iff_coprime t M).mpr hc
  let v (n : ℕ) := (if n.Prime then residueClass (t : ZMod M) n else 0) / n
  have hn : ∀ n, 0 ≤ v n := by
    intro n
    apply div_nonneg _ (by positivity)
    split
    · exact residueClass_nonneg ..
    · exact le_rfl
  have hs : Summable ((sparse J).indicator v) := by
    apply summable_subtype_iff_indicator.mp
    refine Summable.of_nonneg_of_le (fun n => hn n.val) ?_ (sparse_summable hJ)
    intro n
    apply div_le_div_of_nonneg_right _ (by positivity)
    split
    · exact (residueClass_le ..).trans vonMangoldt_le_log
    · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ n.val from n.property.1))
  apply not_summable_residueClass_prime_div hu
  apply hs.congr_atTop
  filter_upwards [eventually_gt_atTop N] with p hp
  by_cases hmemb : p ∈ sparse J
  · exact Set.indicator_of_mem hmemb _
  rw [Set.indicator_of_notMem hmemb]
  change 0 = v p
  by_contra hne
  have hsupp : p ∈ Function.support v := Ne.symm hne
  unfold v at hsupp
  rw [support_residueClass_prime_div] at hsupp
  exact hmemb (h p hp hsupp.1 ((ZMod.natCast_eq_natCast_iff p t M).mp hsupp.2))

/-- No fixed finite alphabet suffices, even allowing arbitrarily long expansions. -/
theorem unbounded_digits (K N : ℕ) :
    ∃ p > N, p.Prime ∧ ∀ b, GoodBase p b → ∃ d ∈ Nat.digits b p, K < d := by
  let J := K+2
  have hJ : 2 ≤ J := by dsimp [J]; omega
  let B := J^24
  have hJB : J ≤ B := Nat.le_self_pow (by decide) _
  obtain ⟨t,ht,htp,ht1⟩ := Nat.forall_exists_prime_gt_and_modEq (B^2)
    (Nat.factorial_ne_zero (B^2)) (Nat.coprime_one_left _)
  obtain ⟨p,hl,hp,hr,hs⟩ := prime_outside_sparse hJ (modulus_pos t)
    (modulus_coprime htp) (max N (t^3))
  obtain ⟨hpN,hpt⟩ := max_lt_iff.mp hl
  refine ⟨p,hpN,hp,?_⟩
  intro b hg
  by_contra! hd
  have hd' : ∀ d ∈ Nat.digits b p, d < J :=
    fun d hm => lt_of_le_of_lt (hd d hm) (by dsimp [J]; omega)
  obtain ⟨hb,hL⟩ := force_long hJB ht ht1 hp hpt hr hg hd'
  exact hs ⟨hp.pos,b,hb,hL,hd'⟩
def cut (n : ℕ) : ℕ :=
  if 1000 < n then 1000 else if 31 < n then 31 else if 5 < n then 5 else
  if 2 < n then 2 else 1

def test (n : ℕ) : Bool := decide (2 ≤ n) && Nat.gcd n (cut n).factorial == 1

theorem test_iff {n : ℕ} (hn : n ≤ 1000000) : test n = true ↔ n.Prime := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ← Nat.coprime_iff_gcd_eq_one]
  constructor
  · rintro ⟨h2,hc⟩
    have h : n.sqrt < cut n + 1 := by
      rw [Nat.sqrt_lt]
      unfold cut
      split_ifs <;> omega
    rw [Nat.prime_def_le_sqrt]
    refine ⟨h2,?_⟩
    intro m hm hms hd
    have hv := hc.of_dvd_left hd
    have hu := hv.of_dvd_right (Nat.dvd_factorial (by omega) (by omega) : m ∣ (cut n).factorial)
    have : m = 1 := by simpa using hu
    omega
  · intro hp
    have h2 := hp.two_le
    exact ⟨h2,hp.coprime_factorial_of_lt (by unfold cut; split_ifs <;> omega)⟩

def trial (p a : ℕ) : Bool := decide (a*(a+1) ≤ p) && test (a + p/a * (p%a))

def seek (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, a => trial p a || seek p k (a+1)

def batch (start : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => (!test (start+k) || seek (start+k) 100 2) && batch start k

def chunks (start size : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => batch (start+size*k) size && chunks start size k

theorem smaller {p a : ℕ} (ha : 2 ≤ a) (hl : a * (a+1) ≤ p) :
    a + p/a * (p%a) < p := by
  have hc := Nat.mod_lt p (show 0 < a by omega)
  have hab : a + 1 ≤ p / a := by
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
    exact hl
  have he := Nat.mod_add_div p a
  nlinarith [Nat.mul_le_mul_left (p/a) hc]

theorem trial_good {p a : ℕ} (hp : p.Prime) (hm : p ≤ 1000000)
    (ha : 2 ≤ a) (h : trial p a = true) : GoodBase p (p/a) := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (desc_iff hp ha h.1).mpr ((test_iff ((smaller ha h.1).le.trans hm)).mp h.2)

theorem seek_good {p : ℕ} (hp : p.Prime) (hm : p ≤ 1000000)
    (k a : ℕ) (ha : 2 ≤ a) (h : seek p k a = true) : ∃ b, GoodBase p b := by
  induction k generalizing a with
  | zero => simp [seek] at h
  | succ k ih =>
    rw [seek, Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨_, trial_good hp hm ha h⟩
    · exact ih (a+1) (by omega) h

theorem batch_good {p : ℕ} (hp : p.Prime) (hm : p ≤ 1000000)
    (s k : ℕ) (hs : s ≤ p) (hl : p < s + k)
    (h : batch s k = true) : ∃ b, GoodBase p b := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [batch, Bool.and_eq_true] at h
    by_cases he : p = s+k
    · rw [← he, (test_iff hm).mpr hp] at h
      exact seek_good hp hm 100 2 (by omega) h.1
    · exact ih (by omega) h.2

theorem chunks_good {p : ℕ} (hp : p.Prime) (hm : p ≤ 1000000)
    (s k n : ℕ) (hs : s ≤ p) (hl : p < s + k*n)
    (h : chunks s k n = true) : ∃ b, GoodBase p b := by
  induction n with
  | zero => simp at hl; omega
  | succ n ih =>
    rw [chunks, Bool.and_eq_true] at h
    rw [Nat.mul_succ] at hl
    by_cases he : p < s+k*n
    · exact ih he h.2
    · exact batch_good hp hm (s+k*n) k (by omega) (by omega) h.1

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem checked_0 : chunks 7 1000 5 = true := by decide +kernel
theorem checked_1 : chunks 5007 1000 5 = true := by decide +kernel
theorem checked_2 : chunks 10007 1000 5 = true := by decide +kernel
theorem checked_3 : chunks 15007 1000 5 = true := by decide +kernel
theorem checked_4 : chunks 20007 1000 5 = true := by decide +kernel
theorem checked_5 : chunks 25007 1000 5 = true := by decide +kernel
theorem checked_6 : chunks 30007 1000 5 = true := by decide +kernel
theorem checked_7 : chunks 35007 1000 5 = true := by decide +kernel
theorem checked_8 : chunks 40007 1000 5 = true := by decide +kernel
theorem checked_9 : chunks 45007 1000 5 = true := by decide +kernel
theorem checked_10 : chunks 50007 1000 5 = true := by decide +kernel
theorem checked_11 : chunks 55007 1000 5 = true := by decide +kernel
theorem checked_12 : chunks 60007 1000 5 = true := by decide +kernel
theorem checked_13 : chunks 65007 1000 5 = true := by decide +kernel
theorem checked_14 : chunks 70007 1000 5 = true := by decide +kernel
theorem checked_15 : chunks 75007 1000 5 = true := by decide +kernel
theorem checked_16 : chunks 80007 1000 5 = true := by decide +kernel
theorem checked_17 : chunks 85007 1000 5 = true := by decide +kernel
theorem checked_18 : chunks 90007 1000 5 = true := by decide +kernel
theorem checked_19 : chunks 95007 1000 5 = true := by decide +kernel

theorem finite_good {p : ℕ} (hp : p.Prime) (hm : p ≤ 100000) (h5 : 5 ≤ p) :
    ∃ b, GoodBase p b := by
  by_cases h : p < 7
  · have : p = 5 := by
      have h6 : p ≠ 6 := fun e => (by decide : ¬ Nat.Prime 6) (e ▸ hp)
      omega
    subst p
    exact ⟨5-2, (leading_one_iff hp (c := 2) (by decide) (by decide)).mpr (by decide)⟩
  have hcap : p ≤ 1000000 := by omega
  have block (i : ℕ) (hi : i < 20) : chunks (7+i*5000) 1000 5 = true := by
    interval_cases i
    · exact checked_0
    · exact checked_1
    · exact checked_2
    · exact checked_3
    · exact checked_4
    · exact checked_5
    · exact checked_6
    · exact checked_7
    · exact checked_8
    · exact checked_9
    · exact checked_10
    · exact checked_11
    · exact checked_12
    · exact checked_13
    · exact checked_14
    · exact checked_15
    · exact checked_16
    · exact checked_17
    · exact checked_18
    · exact checked_19
  have hc := block ((p-7)/5000) (by omega)
  exact chunks_good hp hcap _ 1000 5 (by omega) (by omega) hc

theorem finite_iff (p : ℕ) (hp : p.Prime) (hm : p ≤ 100000) :
    (∃ b, GoodBase p b) ↔ 5 ≤ p :=
  ⟨five_le_of_good hp, finite_good hp hm⟩

end A258802

namespace OMA.S_oeis_a258778

/-- `p` is an absolute prime in base `b`: every permutation of its base-`b` digits has a prime value. -/
def IsAbsPrime (b p : ℕ) : Prop :=
  ∀ l ∈ (Nat.digits b p).permutations, Nat.Prime (Nat.ofDigits b l)

/-- The n-th prime, with n starting at 1. -/
noncomputable def pr (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A258778: least base b ≥ 2 such that prime(n) is an absolute prime in base b. -/
noncomputable def a (n : ℕ) : ℕ := sInf {b : ℕ | 2 ≤ b ∧ IsAbsPrime b (pr n)}

end OMA.S_oeis_a258778

namespace A258802
open OMA.S_oeis_a258778 OMA.S_oeis_a258802

theorem exact_implication
    (h : ∀ p : ℕ, p.Prime → ((∃ b : ℕ, GoodBase p b) ↔ 5 ≤ p)) :
    ∀ n : ℕ, 2 < n → a n < pr n - 1 :=
  implies_A258778 h

theorem factor_cycle :
    Nat.Prime 193 ∧ 5*(5+1) ≤ 193 ∧ 7*(7+1) ≤ 193 ∧
    (5 + 193/5 * (193%5) : ℕ) = 119 ∧
    (7 + 193/7 * (193%7) : ℕ) = 115 ∧
    Nat.minFac 119 = 7 ∧ Nat.minFac 115 = 5 ∧
    ¬Nat.Prime 119 ∧ ¬Nat.Prime 115 := by decide +kernel
end A258802
namespace A258802
open OMA.S_oeis_a258778 OMA.S_oeis_a258802

def Rep (p b : ℕ) : Prop := ∀ d ∈ Nat.digits b p, d = 1

theorem common_divisor {b d : ℕ} {l : List ℕ} (h : ∀ e ∈ l, e = d) :
    d ∣ Nat.ofDigits b l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [Nat.ofDigits_cons, h x (by simp)]
    exact dvd_add dvd_rfl (dvd_mul_of_dvd_right (ih (fun e he => h e (by simp [he]))) _)

theorem abs_or_rep {p b : ℕ} (hp : p.Prime) (hb : 2 ≤ b) (hl : b < p-1)
    (ha : IsAbsPrime b p) : GoodBase p b ∨ Rep p b := by
  by_cases h : ∃ u ∈ Nat.digits b p, ∃ v ∈ Nat.digits b p, u ≠ v
  · exact Or.inl ⟨hb,h,fun l hperm => ha l (List.mem_permutations.mpr hperm)⟩
  push Not at h
  right
  intro d hd
  have hdiv := common_divisor (b := b) (fun e he => h e he d hd)
  rw [Nat.ofDigits_digits] at hdiv
  have hdb := Nat.digits_lt_base hb hd
  exact (hp.eq_one_or_self_of_dvd d hdiv).resolve_right (by omega)

theorem ones_mod (b n : ℕ) :
    (Nat.ofDigits b (List.replicate n 1)) ≡ 0 [MOD b+1] ∨
    (Nat.ofDigits b (List.replicate n 1)) ≡ 1 [MOD b+1] := by
  induction n with
  | zero => exact Or.inl (Nat.ModEq.refl _)
  | succ n ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons]
    rcases ih with h|h
    · right
      simpa using (h.mul_left b).add_left 1
    · left
      have := (h.mul_left b).add_left 1
      rw [mul_one, add_comm 1 b] at this
      exact this.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)

theorem rep_divides {p b : ℕ} (hp : p.Prime) (hb : 2 ≤ b) (hl : b < p-1)
    (hr : Rep p b) : b*(b+1) ∣ p-1 := by
  have he : Nat.digits b p = List.replicate (Nat.digits b p).length 1 :=
    List.eq_replicate_iff.mpr ⟨rfl,hr⟩
  have hv := ones_mod b (Nat.digits b p).length
  rw [← he, Nat.ofDigits_digits] at hv
  have h1 : b+1 ∣ p-1 := by
    rcases hv with h|h
    · have := hp.eq_one_or_self_of_dvd _ (Nat.modEq_zero_iff_dvd.mp h)
      omega
    exact (Nat.modEq_iff_dvd' hp.one_lt.le).mp h.symm
  have h0 : b ∣ p-1 := by
    have hd := hr (p%b) (by rw [Nat.digits_def' hb hp.pos]; simp)
    apply (Nat.modEq_iff_dvd' hp.one_lt.le).mp
    exact (show p ≡ 1 [MOD b] by unfold Nat.ModEq; rw [hd, Nat.mod_eq_of_lt hb]).symm
  exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).mul_dvd_of_dvd_of_dvd h0 h1

theorem trivial_abs {p : ℕ} (h5 : 5 ≤ p) (hp : p.Prime) : IsAbsPrime (p-1) p := by
  intro l hl
  have hd := pair_digits (p := p) (b := p-1) (c := 1) (a := 1)
    (by omega) (by omega) (by decide) (by omega) (by omega)
  rw [hd, List.mem_permutations, List.perm_pair, or_self] at hl
  rw [hl, ← hd, Nat.ofDigits_digits]
  exact hp

theorem least_exists (H : ∀ n : ℕ, 2 < n → a n < pr n - 1)
    {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ b, 2 ≤ b ∧ b < p-1 ∧ IsAbsPrime b p := by
  let n := Nat.count Nat.Prime p + 1
  have he : pr n = p := by
    unfold pr n
    rw [Nat.add_sub_cancel, Nat.nth_count hp]
  have hn : 2 < n := by
    have hle : Nat.nth Nat.Prime 2 ≤ Nat.nth Nat.Prime (n-1) := by
      rw [Nat.nth_prime_two_eq_five]
      exact h5.trans_eq he.symm
    have := (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mp hle
    omega
  have hlt := H n hn
  unfold a at hlt
  rw [he] at hlt
  have hnemp : {b : ℕ | 2 ≤ b ∧ IsAbsPrime b p}.Nonempty :=
    ⟨p-1,by omega,trivial_abs h5 hp⟩
  have hm := Nat.sInf_mem hnemp
  exact ⟨_,hm.1,hlt,hm.2⟩

theorem split_iff :
    (∀ p : ℕ, p.Prime → ((∃ b : ℕ, GoodBase p b) ↔ 5 ≤ p)) ↔
      (∀ n : ℕ, 2 < n → a n < pr n - 1) ∧
      (∀ p b : ℕ, p.Prime → 2 ≤ b → b < p-1 → Rep p b →
        b*(b+1) ∣ p-1 → ∃ b', GoodBase p b') := by
  constructor
  · intro h
    refine ⟨exact_implication h,?_⟩
    intro p b hp hb hl _ _
    have h4 : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
    exact (h p hp).mpr (by omega)
  · rintro ⟨hh,hr⟩ p hp
    refine ⟨five_le_of_good hp,?_⟩
    intro h5
    obtain ⟨b,hb,hl,ha⟩ := least_exists hh hp h5
    rcases abs_or_rep hp hb hl ha with hg|he
    · exact ⟨b,hg⟩
    · exact hr p b hp hb hl he (rep_divides hp hb hl he)

end A258802
#print axioms A258802.unbounded_digits
#print axioms A258802.implies_A258778
#print axioms A258802.square_iff
#print axioms A258802.desc_iff
#print axioms A258802.five_le_of_good
#print axioms A258802.finite_iff
#print axioms A258802.exact_implication
#print axioms A258802.factor_cycle
#print axioms A258802.split_iff
