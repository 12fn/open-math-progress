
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

