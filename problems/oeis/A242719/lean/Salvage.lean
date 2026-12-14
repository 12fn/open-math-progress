import Mathlib

namespace A242719Salvage

/-- Sufficient condition: a semiprime `q * r` with `q ≤ r` primes, `3 ≤ q`, and `q * r - 2` prime
gives a witness `k = q * r + 1`. -/
theorem witness_of_semiprime (p q r : ℕ) (hq : q.Prime) (hr : r.Prime) (hpq : p ≤ q)
    (hqr : q ≤ r) (h3 : 3 ≤ q) (hl : (q * r - 2).Prime) :
    Even (q * r + 1) ∧ Nat.minFac (q * r + 1 - 1) < Nat.minFac (q * r + 1 - 3) ∧
      p ≤ Nat.minFac (q * r + 1 - 1) := by
  have hmf : Nat.minFac (q * r) = q := by
    apply le_antisymm
    · exact Nat.minFac_le_of_dvd hq.two_le (dvd_mul_right q r)
    · have hne : q * r ≠ 1 := by nlinarith [hq.two_le, hr.two_le]
      have hp := Nat.minFac_prime hne
      rcases (Nat.Prime.dvd_mul hp).1 (Nat.minFac_dvd (q * r)) with h | h
      · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hp hq).1 h).symm
      · exact hqr.trans (le_of_eq ((Nat.prime_dvd_prime_iff_eq hp hr).1 h).symm)
  have hodd : Odd (q * r) := by
    have hq' : Odd q := hq.odd_of_ne_two (by omega)
    have hr' : Odd r := hr.odd_of_ne_two (by omega)
    exact hq'.mul hr'
  have e1 : q * r + 1 - 1 = q * r := by omega
  have e3 : q * r + 1 - 3 = q * r - 2 := by omega
  rw [e1, e3, hmf, hl.minFac_eq]
  refine ⟨hodd.add_one, ?_, hpq⟩
  have : 3 * q ≤ q * r := by nlinarith
  omega

/-- prime(k), as in the statement. -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The target for the first four indices `n = 2, 3, 4, 5` (witnesses 10, 26, 50, 170). -/
theorem small_cases (n : ℕ) (h2 : 2 ≤ n) (h5 : n ≤ 5) :
    ∃ k : ℕ, Even k ∧ k ≤ pr n ^ 4 ∧ Nat.minFac (k - 1) < Nat.minFac (k - 3) ∧
      pr n ≤ Nat.minFac (k - 1) := by
  have key : ∀ p q : ℕ, q.Prime → p ≤ q → 3 ≤ q → q * q + 1 ≤ p ^ 4 → (q * q - 2).Prime →
      ∃ k : ℕ, Even k ∧ k ≤ p ^ 4 ∧ Nat.minFac (k - 1) < Nat.minFac (k - 3) ∧
        p ≤ Nat.minFac (k - 1) := by
    intro p q hq hpq h3 hle hl
    obtain ⟨a, b, c⟩ := witness_of_semiprime p q q hq hq hpq le_rfl h3 hl
    exact ⟨q * q + 1, a, hle, b, c⟩
  interval_cases n
  · have : pr 2 = 3 := Nat.nth_prime_one_eq_three
    rw [this]; exact key 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have : pr 3 = 5 := Nat.nth_prime_two_eq_five
    rw [this]; exact key 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have : pr 4 = 7 := Nat.nth_prime_three_eq_seven
    rw [this]; exact key 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have : pr 5 = 11 := Nat.nth_prime_four_eq_eleven
    rw [this]; exact key 11 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Modular exponentiation by repeated squaring, with fuel (structural recursion). -/
def pm (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % n
  | f + 1, a, e =>
    if e = 0 then 1 % n
    else if e % 2 = 1 then a * pm n f (a * a % n) (e / 2) % n
    else pm n f (a * a % n) (e / 2)

theorem pm_spec (n : ℕ) : ∀ (f a e : ℕ), e < 2 ^ f → pm n f a e = a ^ e % n := by
  intro f
  induction f with
  | zero =>
    intro a e he
    have : e = 0 := by simpa using he
    subst this; simp [pm]
  | succ f ih =>
    intro a e he
    unfold pm
    by_cases h0 : e = 0
    · subst h0; simp
    · have hlt : e / 2 < 2 ^ f := by
        rw [pow_succ] at he; omega
      have key : (a * a % n) ^ (e / 2) % n = (a * a) ^ (e / 2) % n := by
        rw [← Nat.pow_mod]
      rw [if_neg h0, ih _ _ hlt, key]
      by_cases h1 : e % 2 = 1
      · rw [if_pos h1]
        have he' : a ^ e = a * (a * a) ^ (e / 2) := by
          conv_lhs => rw [← Nat.div_add_mod e 2, h1]
          rw [pow_succ, pow_mul, ← sq, mul_comm]
        rw [he', Nat.mul_mod_mod]
      · rw [if_neg h1]
        have h2 : e % 2 = 0 := by omega
        have he' : a ^ e = (a * a) ^ (e / 2) := by
          conv_lhs => rw [← Nat.div_add_mod e 2, h2]
          rw [add_zero, pow_mul, ← sq]
        rw [he']

/-- Lucas/Pratt primality certificate, with kernel-evaluable hypotheses (`f` is the fuel). -/
theorem pratt (f N a : ℕ) (L : List ℕ) (hN : 1 < N) (hN' : N < 2 ^ f)
    (h1 : pm N f a (N - 1) = 1) (hp : ∀ r ∈ L, r.Prime)
    (hd : (L.prod == N - 1 && L.all fun r => pm N f a ((N - 1) / r) != 1) = true) :
    N.Prime := by
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne] at hd
  obtain ⟨hL, hd⟩ := hd
  have h1N : (1 : ℕ) % N = 1 := Nat.mod_eq_of_lt hN
  have cast : ∀ e : ℕ, e < N → (((a : ZMod N)) ^ e = 1 ↔ pm N f a e = 1) := by
    intro e he
    have : ((a : ZMod N)) ^ e = ((a ^ e : ℕ) : ZMod N) := by push_cast; rfl
    rw [this, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff, Nat.ModEq, h1N,
      pm_spec N f a e (he.trans hN')]
  refine lucas_primality N (a : ZMod N) ((cast _ (by omega)).2 h1) ?_
  intro q hq hqd
  rw [← hL] at hqd
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).1 hqd
  have : q = r := (Nat.prime_dvd_prime_iff_eq hq (hp r hr)).1 hqr
  subst this
  exact fun h => hd q hr ((cast _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))).1 h)

theorem prime_111323 : Nat.Prime 111323 :=
  pratt 18 111323 2 [2, 55661] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_222647 : Nat.Prime 222647 :=
  pratt 19 222647 5 [2, 111323] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), prime_111323⟩)
    (by decide +kernel)
theorem prime_1357701407 : Nat.Prime 1357701407 :=
  pratt 32 1357701407 5 [2, 3049, 222647] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), prime_222647⟩)
    (by decide +kernel)
theorem prime_347969 : Nat.Prime 347969 :=
  pratt 20 347969 3 [2, 2, 2, 2, 2, 2, 5437] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_1357775039 : Nat.Prime 1357775039 :=
  pratt 32 1357775039 11 [2, 1951, 347969] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), prime_347969⟩)
    (by decide +kernel)
theorem prime_41735387 : Nat.Prime 41735387 :=
  pratt 27 41735387 2 [2, 7, 11, 23, 11783] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_2007837287 : Nat.Prime 2007837287 :=
  pratt 32 2007837287 5 [2, 7, 13, 13, 193, 4397] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_1843553056531451519 : Nat.Prime 1843553056531451519 :=
  pratt 62 1843553056531451519 7 [2, 11, 41735387, 2007837287] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), prime_41735387, prime_2007837287⟩)
    (by decide +kernel)
theorem prime_1444447 : Nat.Prime 1444447 :=
  pratt 22 1444447 5 [2, 3, 3, 3, 23, 1163] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_5777789 : Nat.Prime 5777789 :=
  pratt 24 5777789 2 [2, 2, 1444447] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), prime_1444447⟩)
    (by decide +kernel)
theorem prime_1843553059246999921 : Nat.Prime 1843553059246999921 :=
  pratt 62 1843553059246999921 11 [2, 2, 2, 2, 3, 5, 19687, 67531, 5777789] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_5777789⟩)
    (by decide +kernel)
theorem prime_1020861599 : Nat.Prime 1020861599 :=
  pratt 31 1020861599 7 [2, 37, 509, 27103] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_2041723199 : Nat.Prime 2041723199 :=
  pratt 32 2041723199 17 [2, 1020861599] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), prime_1020861599⟩)
    (by decide +kernel)
theorem prime_104101729 : Nat.Prime 104101729 :=
  pratt 28 104101729 11 [2, 2, 2, 2, 2, 3, 293, 3701] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_3554033028061 : Nat.Prime 3554033028061 :=
  pratt 43 3554033028061 6 [2, 2, 3, 5, 569, 104101729] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_104101729⟩)
    (by decide +kernel)
theorem prime_21324198168367 : Nat.Prime 21324198168367 :=
  pratt 46 21324198168367 5 [2, 3, 3554033028061] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), prime_3554033028061⟩)
    (by decide +kernel)
theorem prime_36931027740247828985550108119 : Nat.Prime 36931027740247828985550108119 :=
  pratt 96 36931027740247828985550108119 11 [2, 7, 60589, 2041723199, 21324198168367] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), prime_2041723199, prime_21324198168367⟩)
    (by decide +kernel)
theorem prime_4062413051427261188410511893091 : Nat.Prime 4062413051427261188410511893091 :=
  pratt 103 4062413051427261188410511893091 10 [2, 5, 11, 36931027740247828985550108119] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), prime_36931027740247828985550108119⟩)
    (by decide +kernel)
theorem prime_3398687882258972400925625638974006239 : Nat.Prime 3398687882258972400925625638974006239 :=
  pratt 123 3398687882258972400925625638974006239 7 [2, 563, 743, 4062413051427261188410511893091] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), prime_4062413051427261188410511893091⟩)
    (by decide +kernel)
theorem prime_438701 : Nat.Prime 438701 :=
  pratt 20 438701 3 [2, 2, 5, 5, 41, 107] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_147401 : Nat.Prime 147401 :=
  pratt 19 147401 3 [2, 2, 2, 5, 5, 11, 67] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_294803 : Nat.Prime 294803 :=
  pratt 20 294803 2 [2, 147401] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), prime_147401⟩)
    (by decide +kernel)
theorem prime_15919363 : Nat.Prime 15919363 :=
  pratt 25 15919363 2 [2, 3, 3, 3, 294803] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_294803⟩)
    (by decide +kernel)
theorem prime_52915962613 : Nat.Prime 52915962613 :=
  pratt 37 52915962613 2 [2, 2, 3, 277, 15919363] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_15919363⟩)
    (by decide +kernel)
theorem prime_12999999999999999281 : Nat.Prime 12999999999999999281 :=
  pratt 65 12999999999999999281 3 [2, 2, 2, 2, 5, 7, 438701, 52915962613] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_438701, prime_52915962613⟩)
    (by decide +kernel)
theorem prime_2010299 : Nat.Prime 2010299 :=
  pratt 22 2010299 2 [2, 199, 5051] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_16996009 : Nat.Prime 16996009 :=
  pratt 26 16996009 11 [2, 2, 2, 3, 43, 43, 383] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_1012513 : Nat.Prime 1012513 :=
  pratt 21 1012513 5 [2, 2, 2, 2, 2, 3, 53, 199] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_16794313 : Nat.Prime 16794313 :=
  pratt 26 16794313 5 [2, 2, 2, 3, 31, 22573] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_5945186803 : Nat.Prime 5945186803 :=
  pratt 34 5945186803 14 [2, 3, 59, 16794313] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), prime_16794313⟩)
    (by decide +kernel)
theorem prime_161770164042971644687 : Nat.Prime 161770164042971644687 :=
  pratt 69 161770164042971644687 5 [2, 3, 3, 1493, 1012513, 5945186803] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_1012513, prime_5945186803⟩)
    (by decide +kernel)
theorem prime_190241712914534654151913 : Nat.Prime 190241712914534654151913 :=
  pratt 79 190241712914534654151913 11 [2, 2, 2, 3, 7, 7, 161770164042971644687] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_161770164042971644687⟩)
    (by decide +kernel)
theorem prime_168999999999999981306000000000000516959 : Nat.Prime 168999999999999981306000000000000516959 :=
  pratt 128 168999999999999981306000000000000516959 17 [2, 13, 2010299, 16996009, 190241712914534654151913] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), prime_2010299, prime_16996009, prime_190241712914534654151913⟩)
    (by decide +kernel)
theorem prime_612137 : Nat.Prime 612137 :=
  pratt 21 612137 3 [2, 2, 2, 7, 17, 643] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_13607805511 : Nat.Prime 13607805511 :=
  pratt 35 13607805511 6 [2, 3, 3, 5, 13, 19, 612137] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_612137⟩)
    (by decide +kernel)
theorem prime_221891 : Nat.Prime 221891 :=
  pratt 19 221891 6 [2, 5, 22189] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_271853 : Nat.Prime 271853 :=
  pratt 20 271853 3 [2, 2, 7, 7, 19, 73] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_543707 : Nat.Prime 543707 :=
  pratt 21 543707 2 [2, 271853] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), prime_271853⟩)
    (by decide +kernel)
theorem prime_572574952441003 : Nat.Prime 572574952441003 :=
  pratt 51 572574952441003 5 [2, 3, 7, 113, 221891, 543707] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_221891, prime_543707⟩)
    (by decide +kernel)
theorem prime_209459369101967717461 : Nat.Prime 209459369101967717461 :=
  pratt 69 209459369101967717461 2 [2, 2, 3, 5, 7, 13, 67, 572574952441003] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_572574952441003⟩)
    (by decide +kernel)
theorem prime_84448165679013144531597723964473589 : Nat.Prime 84448165679013144531597723964473589 :=
  pratt 118 84448165679013144531597723964473589 2 [2, 2, 3, 3, 823, 13607805511, 209459369101967717461] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_13607805511, prime_209459369101967717461⟩)
    (by decide +kernel)
theorem prime_1021117567 : Nat.Prime 1021117567 :=
  pratt 31 1021117567 3 [2, 3, 7, 7, 1669, 2081] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_405967 : Nat.Prime 405967 :=
  pratt 20 405967 3 [2, 3, 11, 6151] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_204607369 : Nat.Prime 204607369 :=
  pratt 29 204607369 11 [2, 2, 2, 3, 3, 7, 405967] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_405967⟩)
    (by decide +kernel)
theorem prime_6554392458547 : Nat.Prime 6554392458547 :=
  pratt 44 6554392458547 2 [2, 3, 19, 281, 204607369] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_204607369⟩)
    (by decide +kernel)
theorem prime_370483 : Nat.Prime 370483 :=
  pratt 20 370483 3 [2, 3, 7, 8821] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_3635920163 : Nat.Prime 3635920163 :=
  pratt 33 3635920163 2 [2, 7, 701, 370483] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), prime_370483⟩)
    (by decide +kernel)
theorem prime_43631041957 : Nat.Prime 43631041957 :=
  pratt 37 43631041957 2 [2, 2, 3, 3635920163] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), prime_3635920163⟩)
    (by decide +kernel)
theorem prime_94941147298433 : Nat.Prime 94941147298433 :=
  pratt 48 94941147298433 3 [2, 2, 2, 2, 2, 2, 2, 17, 43631041957] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_43631041957⟩)
    (by decide +kernel)
theorem prime_54646344629375050525474562537473930463 : Nat.Prime 54646344629375050525474562537473930463 :=
  pratt 127 54646344629375050525474562537473930463 5 [2, 43, 1021117567, 6554392458547, 94941147298433] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), prime_1021117567, prime_6554392458547, prime_94941147298433⟩)
    (by decide +kernel)
theorem prime_327878067776250303152847375224843582779 : Nat.Prime 327878067776250303152847375224843582779 :=
  pratt 129 327878067776250303152847375224843582779 3 [2, 3, 54646344629375050525474562537473930463] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), prime_54646344629375050525474562537473930463⟩)
    (by decide +kernel)
theorem prime_257189 : Nat.Prime 257189 :=
  pratt 19 257189 3 [2, 2, 113, 569] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_9843283 : Nat.Prime 9843283 :=
  pratt 25 9843283 2 [2, 3, 3, 3, 3, 60761] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_4118251 : Nat.Prime 4118251 :=
  pratt 23 4118251 2 [2, 3, 5, 5, 5, 17, 17, 19] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_75652270871 : Nat.Prime 75652270871 :=
  pratt 38 75652270871 7 [2, 5, 11, 167, 4118251] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_4118251⟩)
    (by decide +kernel)
theorem prime_84576109720353294340721778645776129 : Nat.Prime 84576109720353294340721778645776129 :=
  pratt 118 84576109720353294340721778645776129 3 [2, 2, 2, 2, 2, 2, 2, 2, 7, 7, 1979, 17789, 257189, 9843283, 75652270871] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_257189, prime_9843283, prime_75652270871⟩)
    (by decide +kernel)
theorem prime_250259 : Nat.Prime 250259 :=
  pratt 19 250259 2 [2, 157, 797] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_500519 : Nat.Prime 500519 :=
  pratt 20 500519 13 [2, 250259] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), prime_250259⟩)
    (by decide +kernel)
theorem prime_119027 : Nat.Prime 119027 :=
  pratt 18 119027 2 [2, 59513] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_449019359233 : Nat.Prime 449019359233 :=
  pratt 40 449019359233 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 307, 119027] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_119027⟩)
    (by decide +kernel)
theorem prime_1666297 : Nat.Prime 1666297 :=
  pratt 22 1666297 7 [2, 2, 2, 3, 3, 23143] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_256609739 : Nat.Prime 256609739 :=
  pratt 29 256609739 2 [2, 7, 11, 1666297] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), prime_1666297⟩)
    (by decide +kernel)
theorem prime_2282287018667 : Nat.Prime 2282287018667 :=
  pratt 43 2282287018667 2 [2, 4447, 256609739] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), prime_256609739⟩)
    (by decide +kernel)
theorem prime_6148746328245901498814467 : Nat.Prime 6148746328245901498814467 :=
  pratt 84 6148746328245901498814467 3 [2, 3, 449019359233, 2282287018667] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), prime_449019359233, prime_2282287018667⟩)
    (by decide +kernel)
theorem prime_1091273547641873584908580065506982071 : Nat.Prime 1091273547641873584908580065506982071 :=
  pratt 121 1091273547641873584908580065506982071 7 [2, 5, 59, 601, 500519, 6148746328245901498814467] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_500519, prime_6148746328245901498814467⟩)
    (by decide +kernel)
theorem prime_327382064292562075472574019652094621301 : Nat.Prime 327382064292562075472574019652094621301 :=
  pratt 129 327382064292562075472574019652094621301 6 [2, 2, 3, 5, 5, 1091273547641873584908580065506982071] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_1091273547641873584908580065506982071⟩)
    (by decide +kernel)
theorem prime_358681 : Nat.Prime 358681 :=
  pratt 20 358681 13 [2, 2, 2, 3, 5, 7, 7, 61] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_11004391 : Nat.Prime 11004391 :=
  pratt 25 11004391 3 [2, 3, 3, 3, 5, 53, 769] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_721991 : Nat.Prime 721991 :=
  pratt 21 721991 7 [2, 5, 17, 31, 137] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_4331947 : Nat.Prime 4331947 :=
  pratt 24 4331947 2 [2, 3, 721991] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), prime_721991⟩)
    (by decide +kernel)
theorem prime_563153111 : Nat.Prime 563153111 :=
  pratt 31 563153111 11 [2, 5, 13, 4331947] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), prime_4331947⟩)
    (by decide +kernel)
theorem prime_1152071 : Nat.Prime 1152071 :=
  pratt 22 1152071 7 [2, 5, 23, 5009] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_184721 : Nat.Prime 184721 :=
  pratt 19 184721 3 [2, 2, 2, 2, 5, 2309] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_22103487159332071 : Nat.Prime 22103487159332071 :=
  pratt 56 22103487159332071 11 [2, 3, 5, 19, 181, 211, 233, 613, 7109] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_8165956503117958974383 : Nat.Prime 8165956503117958974383 :=
  pratt 74 8165956503117958974383 5 [2, 184721, 22103487159332071] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), prime_184721, prime_22103487159332071⟩)
    (by decide +kernel)
theorem prime_39042210949189981971342048350951 : Nat.Prime 39042210949189981971342048350951 :=
  pratt 106 39042210949189981971342048350951 29 [2, 5, 5, 83, 1152071, 8165956503117958974383] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_1152071, prime_8165956503117958974383⟩)
    (by decide +kernel)
theorem prime_2419507119064655671033552251812142465819095413511 : Nat.Prime 2419507119064655671033552251812142465819095413511 :=
  pratt 162 2419507119064655671033552251812142465819095413511 7 [2, 5, 11004391, 563153111, 39042210949189981971342048350951] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), prime_11004391, prime_563153111, prime_39042210949189981971342048350951⟩)
    (by decide +kernel)
theorem prime_103433929340014029936684358764969090413766328927595251 : Nat.Prime 103433929340014029936684358764969090413766328927595251 :=
  pratt 178 103433929340014029936684358764969090413766328927595251 3 [2, 3, 3, 5, 5, 5, 19, 2419507119064655671033552251812142465819095413511] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_2419507119064655671033552251812142465819095413511⟩)
    (by decide +kernel)
theorem prime_3565067501927542053990095822024426762714735765444827981542269992621 : Nat.Prime 3565067501927542053990095822024426762714735765444827981542269992621 :=
  pratt 223 3565067501927542053990095822024426762714735765444827981542269992621 22 [2, 2, 3, 5, 11, 19, 79, 97, 358681, 103433929340014029936684358764969090413766328927595251] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_358681, prime_103433929340014029936684358764969090413766328927595251⟩)
    (by decide +kernel)
theorem prime_186793 : Nat.Prime 186793 :=
  pratt 19 186793 7 [2, 2, 2, 3, 43, 181] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_249397 : Nat.Prime 249397 :=
  pratt 19 249397 2 [2, 2, 3, 7, 2969] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_997589 : Nat.Prime 997589 :=
  pratt 21 997589 2 [2, 2, 249397] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), prime_249397⟩)
    (by decide +kernel)
theorem prime_119747 : Nat.Prime 119747 :=
  pratt 18 119747 2 [2, 11, 5443] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_23230919 : Nat.Prime 23230919 :=
  pratt 26 23230919 17 [2, 97, 119747] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), prime_119747⟩)
    (by decide +kernel)
theorem prime_16805293266439 : Nat.Prime 16805293266439 :=
  pratt 45 16805293266439 3 [2, 3, 3, 40189, 23230919] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_23230919⟩)
    (by decide +kernel)
theorem prime_1923871 : Nat.Prime 1923871 :=
  pratt 22 1923871 6 [2, 3, 5, 13, 4933] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_186319210867 : Nat.Prime 186319210867 :=
  pratt 39 186319210867 2 [2, 3, 16141, 1923871] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), prime_1923871⟩)
    (by decide +kernel)
theorem prime_1298644899742991 : Nat.Prime 1298644899742991 :=
  pratt 52 1298644899742991 11 [2, 5, 17, 41, 186319210867] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_186319210867⟩)
    (by decide +kernel)
theorem prime_230849 : Nat.Prime 230849 :=
  pratt 19 230849 3 [2, 2, 2, 2, 2, 2, 3607] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_19512551 : Nat.Prime 19512551 :=
  pratt 26 19512551 11 [2, 5, 5, 397, 983] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_45311859127856399053 : Nat.Prime 45311859127856399053 :=
  pratt 67 45311859127856399053 5 [2, 2, 3, 13, 64483, 230849, 19512551] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_230849, prime_19512551⟩)
    (by decide +kernel)
theorem prime_18577304915548309674162578685554293092986235371455243 : Nat.Prime 18577304915548309674162578685554293092986235371455243 :=
  pratt 175 18577304915548309674162578685554293092986235371455243 3 [2, 3, 31, 101, 16805293266439, 1298644899742991, 45311859127856399053] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_16805293266439, prime_1298644899742991, prime_45311859127856399053⟩)
    (by decide +kernel)
theorem prime_6923488161266622763629667789419185536354174673821522977948119423 : Nat.Prime 6923488161266622763629667789419185536354174673821522977948119423 :=
  pratt 214 6923488161266622763629667789419185536354174673821522977948119423 5 [2, 186793, 997589, 18577304915548309674162578685554293092986235371455243] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), prime_186793, prime_997589, prime_18577304915548309674162578685554293092986235371455243⟩)
    (by decide +kernel)
theorem prime_672895379101827512653911992758571051014193452592190101890970742996359599 : Nat.Prime 672895379101827512653911992758571051014193452592190101890970742996359599 :=
  pratt 240 672895379101827512653911992758571051014193452592190101890970742996359599 3 [2, 3, 3, 3, 7, 7, 23, 1597, 6923488161266622763629667789419185536354174673821522977948119423] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_6923488161266622763629667789419185536354174673821522977948119423⟩)
    (by decide +kernel)
theorem prime_624863413 : Nat.Prime 624863413 :=
  pratt 31 624863413 2 [2, 2, 3, 3, 19, 457, 1999] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_7498360957 : Nat.Prime 7498360957 :=
  pratt 34 7498360957 2 [2, 2, 3, 624863413] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), prime_624863413⟩)
    (by decide +kernel)
theorem prime_452521 : Nat.Prime 452521 :=
  pratt 20 452521 14 [2, 2, 2, 3, 3, 3, 5, 419] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_116101 : Nat.Prime 116101 :=
  pratt 18 116101 6 [2, 2, 3, 3, 3, 5, 5, 43] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_1161011 : Nat.Prime 1161011 :=
  pratt 22 1161011 6 [2, 5, 116101] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), prime_116101⟩)
    (by decide +kernel)
theorem prime_40979784981019 : Nat.Prime 40979784981019 :=
  pratt 47 40979784981019 2 [2, 3, 13, 452521, 1161011] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), prime_452521, prime_1161011⟩)
    (by decide +kernel)
theorem prime_72354910787 : Nat.Prime 72354910787 :=
  pratt 38 72354910787 2 [2, 103, 6053, 58027] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_1012968751019 : Nat.Prime 1012968751019 :=
  pratt 41 1012968751019 2 [2, 7, 72354910787] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), prime_72354910787⟩)
    (by decide +kernel)
theorem prime_8397751 : Nat.Prime 8397751 :=
  pratt 25 8397751 3 [2, 3, 5, 5, 5, 11197] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_645635690835977 : Nat.Prime 645635690835977 :=
  pratt 51 645635690835977 3 [2, 2, 2, 1747, 5501, 8397751] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_8397751⟩)
    (by decide +kernel)
theorem prime_44454284750617738058602461188237 : Nat.Prime 44454284750617738058602461188237 :=
  pratt 107 44454284750617738058602461188237 2 [2, 2, 16993, 1012968751019, 645635690835977] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), prime_1012968751019, prime_645635690835977⟩)
    (by decide +kernel)
theorem prime_440857941396804232042281775677620160521919787727 : Nat.Prime 440857941396804232042281775677620160521919787727 :=
  pratt 160 440857941396804232042281775677620160521919787727 5 [2, 11, 11, 40979784981019, 44454284750617738058602461188237] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), prime_40979784981019, prime_44454284750617738058602461188237⟩)
    (by decide +kernel)
theorem prime_13156964403046225501069857313322896070616174144924589 : Nat.Prime 13156964403046225501069857313322896070616174144924589 :=
  pratt 175 13156964403046225501069857313322896070616174144924589 2 [2, 2, 3, 3, 829, 440857941396804232042281775677620160521919787727] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_440857941396804232042281775677620160521919787727⟩)
    (by decide +kernel)
theorem prime_3569362075202501963133258469445528151452187131401937094823417129141 : Nat.Prime 3569362075202501963133258469445528151452187131401937094823417129141 :=
  pratt 223 3569362075202501963133258469445528151452187131401937094823417129141 11 [2, 2, 3, 3, 3, 5, 67, 7498360957, 13156964403046225501069857313322896070616174144924589] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_7498360957, prime_13156964403046225501069857313322896070616174144924589⟩)
    (by decide +kernel)
theorem prime_410453 : Nat.Prime 410453 :=
  pratt 20 410453 2 [2, 2, 7, 107, 137] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_820907 : Nat.Prime 820907 :=
  pratt 21 820907 2 [2, 410453] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), prime_410453⟩)
    (by decide +kernel)
theorem prime_1472017 : Nat.Prime 1472017 :=
  pratt 22 1472017 5 [2, 2, 2, 2, 3, 7, 13, 337] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_123649429 : Nat.Prime 123649429 :=
  pratt 28 123649429 17 [2, 2, 3, 7, 1472017] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_1472017⟩)
    (by decide +kernel)
theorem prime_73741991 : Nat.Prime 73741991 :=
  pratt 28 73741991 13 [2, 5, 7, 43, 24499] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_347472261593 : Nat.Prime 347472261593 :=
  pratt 40 347472261593 5 [2, 2, 2, 19, 31, 73741991] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_73741991⟩)
    (by decide +kernel)
theorem prime_986693 : Nat.Prime 986693 :=
  pratt 21 986693 2 [2, 2, 7, 131, 269] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_583861 : Nat.Prime 583861 :=
  pratt 21 583861 2 [2, 2, 3, 5, 37, 263] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_8743902337 : Nat.Prime 8743902337 :=
  pratt 35 8743902337 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 13, 583861] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_583861⟩)
    (by decide +kernel)
theorem prime_553252819886226656252957 : Nat.Prime 553252819886226656252957 :=
  pratt 80 553252819886226656252957 2 [2, 2, 401, 39979, 986693, 8743902337] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_986693, prime_8743902337⟩)
    (by decide +kernel)
theorem prime_443689939753183855647793214243765396309 : Nat.Prime 443689939753183855647793214243765396309 :=
  pratt 130 443689939753183855647793214243765396309 2 [2, 2, 577, 347472261593, 553252819886226656252957] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), prime_347472261593, prime_553252819886226656252957⟩)
    (by decide +kernel)
theorem prime_329172046221153508097208336307897548381399345367 : Nat.Prime 329172046221153508097208336307897548381399345367 :=
  pratt 159 329172046221153508097208336307897548381399345367 3 [2, 3, 123649429, 443689939753183855647793214243765396309] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), prime_123649429, prime_443689939753183855647793214243765396309⟩)
    (by decide +kernel)
theorem prime_4222619008924957201870988538157709750636590802367877 : Nat.Prime 4222619008924957201870988538157709750636590802367877 :=
  pratt 173 4222619008924957201870988538157709750636590802367877 2 [2, 2, 3, 1069, 329172046221153508097208336307897548381399345367] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_329172046221153508097208336307897548381399345367⟩)
    (by decide +kernel)
theorem prime_672085767061622603781035791012963467403302294483427546112522307927250397 : Nat.Prime 672085767061622603781035791012963467403302294483427546112522307927250397 :=
  pratt 240 672085767061622603781035791012963467403302294483427546112522307927250397 2 [2, 2, 13, 23, 1427, 4013, 28309, 820907, 4222619008924957201870988538157709750636590802367877] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_820907, prime_4222619008924957201870988538157709750636590802367877⟩)
    (by decide +kernel)
theorem prime_5063867 : Nat.Prime 5063867 :=
  pratt 24 5063867 2 [2, 367, 6899] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_1526999 : Nat.Prime 1526999 :=
  pratt 22 1526999 11 [2, 11, 31, 2239] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_3584126242831 : Nat.Prime 3584126242831 :=
  pratt 43 3584126242831 3 [2, 3, 5, 7, 11177, 1526999] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_1526999⟩)
    (by decide +kernel)
theorem prime_261389 : Nat.Prime 261389 :=
  pratt 19 261389 2 [2, 2, 101, 647] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_169313 : Nat.Prime 169313 :=
  pratt 19 169313 3 [2, 2, 2, 2, 2, 11, 13, 37] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_4063513 : Nat.Prime 4063513 :=
  pratt 23 4063513 5 [2, 2, 2, 3, 169313] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_169313⟩)
    (by decide +kernel)
theorem prime_2967243439397 : Nat.Prime 2967243439397 :=
  pratt 43 2967243439397 2 [2, 2, 103, 677, 1123, 9473] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_65130384342067899714402783061 : Nat.Prime 65130384342067899714402783061 :=
  pratt 97 65130384342067899714402783061 2 [2, 2, 3, 5, 2381, 37811, 4063513, 2967243439397] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_4063513, prime_2967243439397⟩)
    (by decide +kernel)
theorem prime_70624523043627379462710944228893717 : Nat.Prime 70624523043627379462710944228893717 :=
  pratt 117 70624523043627379462710944228893717 14 [2, 2, 3, 3, 7, 13, 331, 65130384342067899714402783061] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_65130384342067899714402783061⟩)
    (by decide +kernel)
theorem prime_4014525320115100042776261971993534630765618459 : Nat.Prime 4014525320115100042776261971993534630765618459 :=
  pratt 153 4014525320115100042776261971993534630765618459 2 [2, 227, 479, 261389, 70624523043627379462710944228893717] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), prime_261389, prime_70624523043627379462710944228893717⟩)
    (by decide +kernel)
theorem prime_12704126585962091709843230417625638481052073080015998415790183447655678067 : Nat.Prime 12704126585962091709843230417625638481052073080015998415790183447655678067 :=
  pratt 244 12704126585962091709843230417625638481052073080015998415790183447655678067 3 [2, 3, 7, 11, 83, 4547, 5063867, 3584126242831, 4014525320115100042776261971993534630765618459] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_5063867, prime_3584126242831, prime_4014525320115100042776261971993534630765618459⟩)
    (by decide +kernel)
theorem prime_1258771 : Nat.Prime 1258771 :=
  pratt 22 1258771 10 [2, 3, 5, 41959] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_344993885513 : Nat.Prime 344993885513 :=
  pratt 40 344993885513 3 [2, 2, 2, 34259, 1258771] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_1258771⟩)
    (by decide +kernel)
theorem prime_48053762329 : Nat.Prime 48053762329 :=
  pratt 37 48053762329 34 [2, 2, 2, 3, 11, 13, 149, 93971] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_1345505345213 : Nat.Prime 1345505345213 :=
  pratt 42 1345505345213 2 [2, 2, 7, 48053762329] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), prime_48053762329⟩)
    (by decide +kernel)
theorem prime_2691010690427 : Nat.Prime 2691010690427 :=
  pratt 43 2691010690427 2 [2, 1345505345213] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), prime_1345505345213⟩)
    (by decide +kernel)
theorem prime_9051614586823 : Nat.Prime 9051614586823 :=
  pratt 45 9051614586823 5 [2, 3, 1097, 30431, 45191] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_82078573 : Nat.Prime 82078573 :=
  pratt 28 82078573 2 [2, 2, 3, 43, 73, 2179] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_59589043999 : Nat.Prime 59589043999 :=
  pratt 37 59589043999 3 [2, 3, 11, 11, 82078573] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_82078573⟩)
    (by decide +kernel)
theorem prime_105037 : Nat.Prime 105037 :=
  pratt 18 105037 5 [2, 2, 3, 8753] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_420149 : Nat.Prime 420149 :=
  pratt 20 420149 2 [2, 2, 105037] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), prime_105037⟩)
    (by decide +kernel)
theorem prime_6168216712279 : Nat.Prime 6168216712279 :=
  pratt 44 6168216712279 3 [2, 3, 1087, 2251, 420149] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_420149⟩)
    (by decide +kernel)
theorem prime_22267262331327191 : Nat.Prime 22267262331327191 :=
  pratt 56 22267262331327191 19 [2, 5, 19, 19, 6168216712279] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_6168216712279⟩)
    (by decide +kernel)
theorem prime_6148784509817320846813931932907 : Nat.Prime 6148784509817320846813931932907 :=
  pratt 104 6148784509817320846813931932907 5 [2, 7, 331, 59589043999, 22267262331327191] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), prime_59589043999, prime_22267262331327191⟩)
    (by decide +kernel)
theorem prime_71128914422055439624326331574177571838599541159 : Nat.Prime 71128914422055439624326331574177571838599541159 :=
  pratt 157 71128914422055439624326331574177571838599541159 3 [2, 3, 3, 71, 9051614586823, 6148784509817320846813931932907] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_9051614586823, prime_6148784509817320846813931932907⟩)
    (by decide +kernel)
theorem prime_9682949865753505893885370143601849328801258638646123820741325124290511453107 : Nat.Prime 9682949865753505893885370143601849328801258638646123820741325124290511453107 :=
  pratt 254 9682949865753505893885370143601849328801258638646123820741325124290511453107 2 [2, 3, 24439, 344993885513, 2691010690427, 71128914422055439624326331574177571838599541159] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), prime_344993885513, prime_2691010690427, prime_71128914422055439624326331574177571838599541159⟩)
    (by decide +kernel)
theorem prime_123860251 : Nat.Prime 123860251 :=
  pratt 28 123860251 2 [2, 3, 3, 5, 5, 5, 55049] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_1428169 : Nat.Prime 1428169 :=
  pratt 22 1428169 11 [2, 2, 2, 3, 7, 8501] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_20577501684391 : Nat.Prime 20577501684391 :=
  pratt 46 20577501684391 3 [2, 3, 5, 7, 68611, 1428169] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_1428169⟩)
    (by decide +kernel)
theorem prime_8804669 : Nat.Prime 8804669 :=
  pratt 25 8804669 2 [2, 2, 37, 41, 1451] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_217229 : Nat.Prime 217229 :=
  pratt 19 217229 2 [2, 2, 11, 4937] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_1061677 : Nat.Prime 1061677 :=
  pratt 22 1061677 5 [2, 2, 3, 3, 7, 11, 383] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_12935431 : Nat.Prime 12935431 :=
  pratt 25 12935431 3 [2, 3, 3, 3, 5, 23, 2083] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_2259946967713676407820819899 : Nat.Prime 2259946967713676407820819899 :=
  pratt 92 2259946967713676407820819899 2 [2, 3, 3, 3, 907, 15467, 217229, 1061677, 12935431] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_217229, prime_1061677, prime_12935431⟩)
    (by decide +kernel)
theorem prime_76838196902264997865907876567 : Nat.Prime 76838196902264997865907876567 :=
  pratt 97 76838196902264997865907876567 5 [2, 17, 2259946967713676407820819899] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), prime_2259946967713676407820819899⟩)
    (by decide +kernel)
theorem prime_10021285786927100875679242354789342150623607227341 : Nat.Prime 10021285786927100875679242354789342150623607227341 :=
  pratt 164 10021285786927100875679242354789342150623607227341 2 [2, 2, 5, 53, 191, 6311, 11593, 8804669, 76838196902264997865907876567] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_8804669, prime_76838196902264997865907876567⟩)
    (by decide +kernel)
theorem prime_12719715333797674827618673978032168505372806338435015431193397241609786339 : Nat.Prime 12719715333797674827618673978032168505372806338435015431193397241609786339 :=
  pratt 244 12719715333797674827618673978032168505372806338435015431193397241609786339 3 [2, 3, 83, 123860251, 20577501684391, 10021285786927100875679242354789342150623607227341] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), prime_123860251, prime_20577501684391, prime_10021285786927100875679242354789342150623607227341⟩)
    (by decide +kernel)
theorem prime_289889 : Nat.Prime 289889 :=
  pratt 20 289889 3 [2, 2, 2, 2, 2, 9059] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_579779 : Nat.Prime 579779 :=
  pratt 21 579779 2 [2, 289889] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), prime_289889⟩)
    (by decide +kernel)
theorem prime_238109 : Nat.Prime 238109 :=
  pratt 19 238109 2 [2, 2, 13, 19, 241] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_476219 : Nat.Prime 476219 :=
  pratt 20 476219 2 [2, 238109] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), prime_238109⟩)
    (by decide +kernel)
theorem prime_952439 : Nat.Prime 952439 :=
  pratt 21 952439 11 [2, 476219] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), prime_476219⟩)
    (by decide +kernel)
theorem prime_6877121992183 : Nat.Prime 6877121992183 :=
  pratt 44 6877121992183 5 [2, 3, 3, 13, 59, 523, 952439] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_952439⟩)
    (by decide +kernel)
theorem prime_136523 : Nat.Prime 136523 :=
  pratt 19 136523 2 [2, 68261] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_15943217 : Nat.Prime 15943217 :=
  pratt 25 15943217 3 [2, 2, 2, 2, 59, 16889] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_256840666109939 : Nat.Prime 256840666109939 :=
  pratt 49 256840666109939 2 [2, 59, 136523, 15943217] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), prime_136523, prime_15943217⟩)
    (by decide +kernel)
theorem prime_60297031 : Nat.Prime 60297031 :=
  pratt 27 60297031 6 [2, 3, 3, 5, 23, 29129] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_344213 : Nat.Prime 344213 :=
  pratt 20 344213 2 [2, 2, 11, 7823] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_689167 : Nat.Prime 689167 :=
  pratt 21 689167 5 [2, 3, 3, 38287] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩)
    (by decide +kernel)
theorem prime_96785858152969 : Nat.Prime 96785858152969 :=
  pratt 48 96785858152969 11 [2, 2, 2, 3, 17, 344213, 689167] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_344213, prime_689167⟩)
    (by decide +kernel)
theorem prime_10325115347758732921 : Nat.Prime 10325115347758732921 :=
  pratt 65 10325115347758732921 29 [2, 2, 2, 3, 5, 7, 127, 96785858152969] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_96785858152969⟩)
    (by decide +kernel)
theorem prime_28993261875425027511771054150071 : Nat.Prime 28993261875425027511771054150071 :=
  pratt 106 28993261875425027511771054150071 7 [2, 5, 4657, 60297031, 10325115347758732921] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), prime_60297031, prime_10325115347758732921⟩)
    (by decide +kernel)
theorem prime_9671082849880851317867128116256866245104008553575030368825511684635636263853 : Nat.Prime 9671082849880851317867128116256866245104008553575030368825511684635636263853 :=
  pratt 254 9671082849880851317867128116256866245104008553575030368825511684635636263853 2 [2, 2, 13, 251, 1009, 24733, 579779, 6877121992183, 256840666109939, 28993261875425027511771054150071] (by norm_num) (by decide +kernel) (by decide +kernel)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨(by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num), prime_579779, prime_6877121992183, prime_256840666109939, prime_28993261875425027511771054150071⟩)
    (by decide +kernel)

/-- The property asked of the prime `p = prime(n)`. -/
def W (p : ℕ) : Prop :=
  ∃ k : ℕ, Even k ∧ k ≤ p ^ 4 ∧ Nat.minFac (k - 1) < Nat.minFac (k - 3) ∧ p ≤ Nat.minFac (k - 1)

/-- A semiprime witness `q * r` serves every `p ≤ q` with `q * r + 1 ≤ p ^ 4`. -/
theorem W_of_semiprime (p q r : ℕ) (hq : q.Prime) (hr : r.Prime) (hpq : p ≤ q)
    (hqr : q ≤ r) (h3 : 3 ≤ q) (hl : (q * r - 2).Prime) (hle : q * r + 1 ≤ p ^ 4) : W p := by
  obtain ⟨a, b, c⟩ := witness_of_semiprime p q r hq hr hpq hqr h3 hl
  exact ⟨q * r + 1, a, hle, b, c⟩

/-- One link of the chain: a prime `q'` with `q' ^ 2 - 2` prime and `q' ^ 2 + 1 ≤ (q + 1) ^ 4`
serves every `p` with `q < p ≤ q'`. -/
theorem step (q q' : ℕ) (hq' : q'.Prime) (h3 : 3 ≤ q') (hl : (q' * q' - 2).Prime)
    (hb : q' * q' + 1 ≤ (q + 1) ^ 4) (p : ℕ) (h1 : q < p) (h2 : p ≤ q') : W p :=
  W_of_semiprime p q' q' hq' hq' h2 le_rfl h3 hl
    (hb.trans (Nat.pow_le_pow_left (Nat.succ_le_of_lt h1) 4))

theorem minFac_mul_primes (q r : ℕ) (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) :
    Nat.minFac (q * r) = q := by
  apply le_antisymm
  · exact Nat.minFac_le_of_dvd hq.two_le (dvd_mul_right q r)
  · have hne : q * r ≠ 1 := by nlinarith [hq.two_le, hr.two_le]
    have hp := Nat.minFac_prime hne
    rcases (Nat.Prime.dvd_mul hp).1 (Nat.minFac_dvd (q * r)) with h | h
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hp hq).1 h).symm
    · exact hqr.trans (le_of_eq ((Nat.prime_dvd_prime_iff_eq hp hr).1 h).symm)

/-- Witness from `q * r = l₁ * l₂ + 2` with primes `q ≤ r`, `q < l₁ ≤ l₂`. -/
theorem W_of_four (p q r l₁ l₂ : ℕ) (hq : q.Prime) (hr : r.Prime) (h1 : l₁.Prime)
    (h2 : l₂.Prime) (hpq : p ≤ q) (hqr : q ≤ r) (h3 : 3 ≤ q) (hql : q < l₁) (hl : l₁ ≤ l₂)
    (heq : q * r = l₁ * l₂ + 2) (hle : q * r + 1 ≤ p ^ 4) : W p := by
  have hodd : Odd (q * r) :=
    (hq.odd_of_ne_two (by omega)).mul (hr.odd_of_ne_two (by omega))
  have e1 : q * r + 1 - 1 = q * r := by omega
  have e3 : q * r + 1 - 3 = l₁ * l₂ := by omega
  refine ⟨q * r + 1, hodd.add_one, hle, ?_, ?_⟩
  · rw [e1, e3, minFac_mul_primes q r hq hr hqr, minFac_mul_primes l₁ l₂ h1 h2 hl]
    exact hql
  · rw [e1, minFac_mul_primes q r hq hr hqr]
    exact hpq

theorem step4 (q₀ q r l₁ l₂ : ℕ) (hq : q.Prime) (hr : r.Prime) (h1 : l₁.Prime)
    (h2 : l₂.Prime) (hqr : q ≤ r) (h3 : 3 ≤ q) (hql : q < l₁) (hl : l₁ ≤ l₂)
    (heq : q * r = l₁ * l₂ + 2) (hb : q * r + 1 ≤ (q₀ + 1) ^ 4) (p : ℕ) (hp : q₀ < p)
    (hpq : p ≤ q) : W p :=
  W_of_four p q r l₁ l₂ hq hr h1 h2 hpq hqr h3 hql hl heq
    (hb.trans (Nat.pow_le_pow_left (Nat.succ_le_of_lt hp) 4))

/-- The property holds for every `p` with `3 ≤ p ≤ B`. -/
theorem W_bounded (p : ℕ) (hp3 : 3 ≤ p)
    (hpB : p ≤ 12704126585962091709843230417625638481052073080015998415790183447655678067) : W p := by
  rcases le_or_gt p 3 with h' | h
  · exact step 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) p (by omega) h'
  rcases le_or_gt p 13 with h' | h2
  · exact step 3 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) p h h'
  replace h := h2; clear h2
  rcases le_or_gt p 191 with h' | h2
  · exact step 13 191 (by norm_num) (by norm_num) (by norm_num) (by norm_num) p h h'
  replace h := h2; clear h2
  rcases le_or_gt p 36847 with h' | h2
  · exact step 191 36847 (by norm_num) (by norm_num) prime_1357701407 (by norm_num) p h h'
  replace h := h2; clear h2
  rcases le_or_gt p 1357775039 with h' | h2
  · exact step 36847 1357775039 prime_1357775039 (by norm_num) prime_1843553056531451519 (by norm_num) p h h'
  replace h := h2; clear h2
  rcases le_or_gt p 1843553059246999921 with h' | h2
  · exact step 1357775039 1843553059246999921 prime_1843553059246999921 (by norm_num) prime_3398687882258972400925625638974006239 (by norm_num) p h h'
  replace h := h2; clear h2
  rcases le_or_gt p 12999999999999999281 with h' | h2
  · exact step 1843553059246999921 12999999999999999281 prime_12999999999999999281 (by norm_num) prime_168999999999999981306000000000000516959 (by norm_num) p h h'
  replace h := h2; clear h2
  rcases le_or_gt p 84448165679013144531597723964473589 with h' | h2
  · exact step4 12999999999999999281 84448165679013144531597723964473589 327878067776250303152847375224843582779 84576109720353294340721778645776129 327382064292562075472574019652094621301 prime_84448165679013144531597723964473589 prime_327878067776250303152847375224843582779 prime_84576109720353294340721778645776129 prime_327382064292562075472574019652094621301 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) p h h'
  replace h := h2; clear h2
  rcases le_or_gt p 3565067501927542053990095822024426762714735765444827981542269992621 with h' | h2
  · exact step4 84448165679013144531597723964473589 3565067501927542053990095822024426762714735765444827981542269992621 672895379101827512653911992758571051014193452592190101890970742996359599 3569362075202501963133258469445528151452187131401937094823417129141 672085767061622603781035791012963467403302294483427546112522307927250397 prime_3565067501927542053990095822024426762714735765444827981542269992621 prime_672895379101827512653911992758571051014193452592190101890970742996359599 prime_3569362075202501963133258469445528151452187131401937094823417129141 prime_672085767061622603781035791012963467403302294483427546112522307927250397 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) p h h'
  replace h := h2; clear h2
  exact step4 3565067501927542053990095822024426762714735765444827981542269992621 12704126585962091709843230417625638481052073080015998415790183447655678067 9682949865753505893885370143601849328801258638646123820741325124290511453107 12719715333797674827618673978032168505372806338435015431193397241609786339 9671082849880851317867128116256866245104008553575030368825511684635636263853 prime_12704126585962091709843230417625638481052073080015998415790183447655678067 prime_9682949865753505893885370143601849328801258638646123820741325124290511453107 prime_12719715333797674827618673978032168505372806338435015431193397241609786339 prime_9671082849880851317867128116256866245104008553575030368825511684635636263853 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) p h hpB

/-- `prime(n) ≥ 3` for `n ≥ 2`. -/
theorem three_le_pr (n : ℕ) (h2 : 2 ≤ n) : 3 ≤ pr n := by
  have := Nat.add_two_le_nth_prime (n - 1)
  unfold pr; omega

/-- The target statement for every `n ≥ 2` with `prime(n) ≤ B`. -/
theorem main_of_le (n : ℕ) (h2 : 2 ≤ n)
    (hB : pr n ≤ 12704126585962091709843230417625638481052073080015998415790183447655678067) :
    ∃ k : ℕ, Even k ∧ k ≤ pr n ^ 4 ∧ Nat.minFac (k - 1) < Nat.minFac (k - 3) ∧
      pr n ≤ Nat.minFac (k - 1) :=
  W_bounded (pr n) (three_le_pr n h2) hB

/-- Reduction: the target follows if every prime `p ≥ 3` admits primes `p ≤ q ≤ r` with
`q * r - 2` prime and `q * r + 1 ≤ p ^ 4`. -/
theorem main_of_semiprime_hypothesis
    (H : ∀ p : ℕ, p.Prime → 3 ≤ p → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p ≤ q ∧ q ≤ r ∧
      (q * r - 2).Prime ∧ q * r + 1 ≤ p ^ 4) (n : ℕ) (h2 : 2 ≤ n) :
    ∃ k : ℕ, Even k ∧ k ≤ pr n ^ 4 ∧ Nat.minFac (k - 1) < Nat.minFac (k - 3) ∧
      pr n ≤ Nat.minFac (k - 1) := by
  have h3 := three_le_pr n h2
  obtain ⟨q, r, hq, hr, hpq, hqr, hl, hle⟩ := H (pr n) (Nat.prime_nth_prime _) h3
  exact W_of_semiprime (pr n) q r hq hr hpq hqr (h3.trans hpq) hl hle

/-- Wilson witness: for a prime `p ≥ 5`, `k = (p - 1).factorial + 2` is even, `lpf(k - 1) = p` and
`lpf(k - 3) > p`. So the sequence A242719 is well defined, with `a(n) ≤ (prime(n) - 1)! + 2`. -/
theorem wilson_witness (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    Even ((p - 1).factorial + 2) ∧ Nat.minFac ((p - 1).factorial + 2 - 1) < Nat.minFac ((p - 1).factorial + 2 - 3) ∧
      p ≤ Nat.minFac ((p - 1).factorial + 2 - 1) := by
  have := Fact.mk hp
  have hF : 24 ≤ (p - 1).factorial := by
    have : (4).factorial ≤ (p - 1).factorial := Nat.factorial_le (by omega)
    simpa [Nat.factorial] using this
  have hdvd : p ∣ (p - 1).factorial + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.wilsons_lemma]; ring
  have small : ∀ l : ℕ, l.Prime → l < p → l ∣ (p - 1).factorial := fun l hl hlp =>
    Nat.dvd_factorial hl.pos (by omega)
  have e1 : (p - 1).factorial + 2 - 1 = (p - 1).factorial + 1 := by omega
  have e3 : (p - 1).factorial + 2 - 3 = (p - 1).factorial - 1 := by omega
  have h1 : Nat.minFac ((p - 1).factorial + 1) = p := by
    apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le hdvd)
    by_contra hlt
    rw [not_le] at hlt
    have hl := Nat.minFac_prime (n := (p - 1).factorial + 1) (by omega)
    have d1 := small _ hl hlt
    have d2 := Nat.minFac_dvd ((p - 1).factorial + 1)
    have : Nat.minFac ((p - 1).factorial + 1) ∣ 1 := (Nat.dvd_add_right d1).1 d2
    exact hl.one_lt.ne' (Nat.dvd_one.1 this)
  have h3 : p < Nat.minFac ((p - 1).factorial - 1) := by
    by_contra hle
    rw [not_lt] at hle
    have hl := Nat.minFac_prime (n := (p - 1).factorial - 1) (by omega)
    have d2 := Nat.minFac_dvd ((p - 1).factorial - 1)
    rcases lt_or_eq_of_le hle with hlt | heq
    · have d1 := small _ hl hlt
      have : Nat.minFac ((p - 1).factorial - 1) ∣ 1 := by
        have := Nat.dvd_sub d1 d2
        rwa [Nat.sub_sub_self (by omega)] at this
      exact hl.one_lt.ne' (Nat.dvd_one.1 this)
    · rw [heq] at d2
      have : p ∣ 2 := by
        have := Nat.dvd_sub hdvd d2
        have e : (p - 1).factorial + 1 - ((p - 1).factorial - 1) = 2 := by omega
        rwa [e] at this
      have := Nat.le_of_dvd (by norm_num) this
      omega
  rw [e1, e3, h1]
  refine ⟨?_, h3, le_rfl⟩
  have : 2 ∣ (p - 1).factorial := Nat.dvd_factorial (by norm_num) (by omega)
  exact (even_iff_two_dvd.2 this).add even_two

/-- The sequence is well defined: for every `n ≥ 2` some even `k` has
`lpf(k - 3) > lpf(k - 1) ≥ prime(n)` (the target without the bound `k ≤ prime(n) ^ 4`). -/
theorem exists_witness_unbounded (n : ℕ) (h2 : 2 ≤ n) :
    ∃ k : ℕ, Even k ∧ Nat.minFac (k - 1) < Nat.minFac (k - 3) ∧ pr n ≤ Nat.minFac (k - 1) := by
  have h3 := three_le_pr n h2
  have hp : (pr n).Prime := Nat.prime_nth_prime _
  rcases Nat.lt_or_ge (pr n) 5 with h | h
  · have h4 : pr n ≠ 4 := by
      intro h4; rw [h4] at hp; exact absurd hp (by norm_num)
    have e : pr n = 3 := by omega
    rw [e]
    exact ⟨10, by decide, by norm_num, by norm_num⟩
  · exact ⟨_, wilson_witness (pr n) hp h⟩

end A242719Salvage

#print axioms A242719Salvage.main_of_le
#print axioms A242719Salvage.main_of_semiprime_hypothesis
#print axioms A242719Salvage.small_cases
#print axioms A242719Salvage.exists_witness_unbounded
#print axioms A242719Salvage.pratt
