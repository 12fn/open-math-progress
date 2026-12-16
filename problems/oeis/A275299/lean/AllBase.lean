import Mathlib

/-!
# A275299: Number of ordered ways to write n as x^3 + y^2 + z^2 + w^2 with x + y - z a square, where x,y,z,w are nonnegative integers with y <= z.

Source: https://oeis.org/A275299
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A275299 (Zhi-Wei Sun, Jul 22 2016), part (i): a(n) > 0
for all n = 0,1,2,..., and a(n) = 1 only for n = 0, 5, 8, 20, 24, 59, 71, 79, 119, 184, 575, 743,
764, 1471, 2759.

Conventions:
* The sequence has offset 0 (data 1, 2, 3, 3, 2, 1, 3, 2, 1, 4, 4, 2, ...). `a n` is the number of
  quadruples (x, y, z, w) of natural numbers with y <= z, x + y - z a square and n = x^3 + y^2 +
  z^2 + w^2, exactly as in the OEIS name.
* `a square` means the square of an integer (0 included), which is Mathlib's `IsSquare`; the
  quantity is computed in `ℤ` (with the natural variables cast), where a negative value is never a
  square.
* Only part (i) of the conjecture is formalized; part (ii) concerns other linear forms.
* The set of such tuples is finite for every n, so `Set.ncard` is its number of elements.
* The `a(n) = 1 only for` part is rendered literally as an only-if: a(n) = 1 implies that n is one
  of the listed values.
-/

namespace OMA.S_oeis_a275299

/-- The condition in the name of A275299 on a tuple, for a given n. -/
def P (n : ℕ) (x y z w : ℕ) : Prop :=
  y ≤ z ∧ IsSquare ((x : ℤ) + (y : ℤ) - (z : ℤ)) ∧ x ^ 3 + y ^ 2 + z ^ 2 + w ^ 2 = n

/-- A275299: the number of representations of n described in the OEIS name. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}

end OMA.S_oeis_a275299
namespace A275299

open OMA.S_oeis_a275299

abbrev Quad := ℕ × ℕ × ℕ × ℕ

def reps (n : ℕ) : Set Quad :=
  {q | P n q.1 q.2.1 q.2.2.1 q.2.2.2}

theorem finite_reps (n : ℕ) : (reps n).Finite := by
  have h := Set.finite_Iic n
  refine (h.prod (h.prod (h.prod h))).subset ?_
  rintro ⟨x,y,z,w⟩ ⟨_, _, he⟩
  change x ^ 3 + y ^ 2 + z ^ 2 + w ^ 2 = n at he
  change x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ w ≤ n
  have hx := Nat.le_self_pow (n := 3) (by decide) x
  have hy := Nat.le_self_pow (n := 2) (by decide) y
  have hz := Nat.le_self_pow (n := 2) (by decide) z
  have hw := Nat.le_self_pow (n := 2) (by decide) w
  omega

def valid (n x d u w : ℕ) : Prop :=
  (∃ t : ℕ, x = t ^ 2 + d) ∧ d ≤ u ∧ 2*n = 2*x^3 + d^2 + u^2 + 2*w^2

def pack (x d u w : ℕ) : Quad :=
  (x, (u-d)/2, (u-d)/2 + d, w)

theorem parity (a : ℕ) : a^2 % 2 = a % 2 := by
  rw [sq, Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rw [h]

theorem unpack_gap {n x d u w : ℕ} (h : valid n x d u w) :
    u = 2 * ((u-d)/2) + d := by
  obtain ⟨_, hdu, he⟩ := h
  have := parity u
  have := parity d
  omega

theorem pack_mem {n x d u w : ℕ} (h : valid n x d u w) : pack x d u w ∈ reps n := by
  have hu := unpack_gap h
  obtain ⟨⟨t, hx⟩, _, he⟩ := h
  let y := (u-d)/2
  change u = 2*y + d at hu
  change P n x y (y+d) w
  refine ⟨by omega, ⟨(t : ℤ), ?_⟩, ?_⟩
  · rw [hx]
    push_cast
    ring
  · rw [hu] at he
    nlinarith only [he]

theorem valid_of_mem {n x y z w : ℕ} (h : P n x y z w) :
    valid n x (z-y) (y+z) w := by
  obtain ⟨hy, ⟨t, ht⟩, he⟩ := h
  refine ⟨⟨t.natAbs, ?_⟩, by omega, ?_⟩
  · zify [hy]
    rw [sq_abs, sq]
    omega
  · zify [hy] at he ⊢
    linear_combination -2 * he

theorem two_of_valid {n x d u w X D U W : ℕ}
    (h : valid n x d u w) (H : valid n X D U W)
    (hne : x ≠ X ∨ d ≠ D ∨ u ≠ U ∨ w ≠ W) : 1 < a n := by
  refine (Set.one_lt_ncard (finite_reps n)).mpr ⟨_, pack_mem h, _, pack_mem H, ?_⟩
  have hu := unpack_gap h
  have hU := unpack_gap H
  intro heq
  simp only [pack, Prod.mk.injEq] at heq
  omega

def normRep (m : ℕ) : Prop := ∃ r s : ℕ, m = r^2 + 2*s^2

theorem valid_of_three {n x d m : ℕ} (hx : ∃ t : ℕ, x = t^2 + d)
    (he : 2*n = 2*x^3 + d^2 + 3*m) (hm : d^2 ≤ m) (hr : normRep m) :
    ∃ u w, valid n x d u w := by
  obtain ⟨r, s, rfl⟩ := hr
  refine ⟨r+2*s, ((r : ℤ)-s).natAbs, hx, ?_, ?_⟩
  · nlinarith
  · rw [he]
    zify
    rw [sq_abs]
    ring

theorem two_of_nine {n x d m : ℕ} (hx : ∃ t : ℕ, x = t^2 + d)
    (he : 2*n = 2*x^3 + d^2 + 9*m) (hm : 3*d^2 ≤ 2*m)
    (ho : m % 2 = 1) (hr : normRep m) : 1 < a n := by
  obtain ⟨r, s, rfl⟩ := hr
  have hr := parity r
  have h₂ : valid n x d (r+4*s) ((2*r : ℤ)-s).natAbs := by
    refine ⟨hx, by nlinarith, ?_⟩
    rw [he]
    zify
    rw [sq_abs]
    ring
  by_cases h : d ≤ 3*r
  · have h₁ : valid n x d (3*r) (3*s) := by
      refine ⟨hx, h, ?_⟩
      rw [he]
      ring
    exact two_of_valid h₁ h₂ (by omega)
  · have hsr : r ≤ s := by nlinarith
    have h₃ : valid n x d (4*s-r) (2*r+s) := by
      refine ⟨hx, ?_, ?_⟩
      · have : d+r ≤ 4*s := by nlinarith [Nat.mul_le_mul_left r hsr]
        omega
      · rw [he]
        zify [show r ≤ 4*s by omega]
        ring
    exact two_of_valid h₂ h₃ (by omega)

theorem small_norm_multiple {m : ℕ} (hm : 0 < m) (hs : IsSquare (-2 : ZMod m)) :
    ∃ r s : ℕ, r ≤ m.sqrt ∧ s ≤ m.sqrt ∧ 0 < r^2 + 2*s^2 ∧ m ∣ r^2 + 2*s^2 := by
  have : NeZero m := ⟨ne_of_gt hm⟩
  obtain ⟨t, ht⟩ := hs
  let f : Fin (m.sqrt+1) × Fin (m.sqrt+1) → ZMod m :=
    fun i => i.1.val + t * i.2.val
  have hc : Fintype.card (ZMod m) < Fintype.card (Fin (m.sqrt+1) × Fin (m.sqrt+1)) := by
    simpa only [ZMod.card, Fintype.card_prod, Fintype.card_fin] using Nat.lt_succ_sqrt m
  obtain ⟨⟨a,b⟩,⟨c,d⟩,hne,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  let u : ℤ := (a.val : ℤ) - c.val
  let v : ℤ := (b.val : ℤ) - d.val
  refine ⟨u.natAbs, v.natAbs, ?_, ?_, ?_, ?_⟩
  · dsimp [u]; omega
  · dsimp [v]; omega
  · by_contra! h
    have hu := Nat.le_self_pow (n := 2) (by decide) u.natAbs
    have hv := Nat.le_self_pow (n := 2) (by decide) v.natAbs
    apply hne
    dsimp [u,v] at *
    exact Prod.ext (Fin.ext (show a.val = c.val by omega)) (Fin.ext (show b.val = d.val by omega))
  · have hzero : (u : ZMod m) + t * v = 0 := by
      dsimp [u,v]
      push_cast
      dsimp [f] at hf
      linear_combination hf
    zify
    rw [sq_abs, sq_abs, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    linear_combination ((u : ZMod m) - t * v) * hzero - (v : ZMod m)^2 * ht

theorem normRep_of_root {m : ℕ} (hs : IsSquare (-2 : ZMod m)) : normRep m := by
  have hsq := Nat.sqrt_le m
  by_cases h : m.sqrt * m.sqrt = m
  · exact ⟨m.sqrt, 0, by rw [sq]; simpa using h.symm⟩
  have hm : m.sqrt * m.sqrt < m := lt_of_le_of_ne hsq h
  obtain ⟨r,s,hr,hs',hp,k,hk⟩ := small_norm_multiple (by omega : 0 < m) hs
  have hlt : r^2 + 2*s^2 < 3*m := by nlinarith
  have hk' : k < 3 := by
    by_contra! hc
    nlinarith
  interval_cases k
  · simp [hk] at hp
  · exact ⟨r,s, by simpa using hk.symm⟩
  · have hr' : r = 2*(r/2) := by have := parity r; omega
    refine ⟨s,r/2,?_⟩
    rw [hr'] at hk
    nlinarith only [hk]

theorem normRep_mul {m n : ℕ} (hm : normRep m) (hn : normRep n) : normRep (m*n) := by
  obtain ⟨r,s,rfl⟩ := hm
  obtain ⟨u,v,rfl⟩ := hn
  refine ⟨r*u+2*s*v, ((r : ℤ)*v - s*u).natAbs, ?_⟩
  zify
  rw [sq_abs]
  ring

def split8 (m : ℕ) : Prop := m % 8 = 1 ∨ m % 8 = 3

theorem normRep_prime {p : ℕ} (hp : p.Prime) (h : split8 p) : normRep p := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : p ≠ 2 := by rintro rfl; unfold split8 at h; omega
  exact normRep_of_root ((ZMod.exists_sq_eq_neg_two_iff hne).mpr h)

theorem normRep_factors {m : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ m → split8 p) : normRep m := by
  induction m using induction_on_primes with
  | zero => exact ⟨0,0,by decide⟩
  | one => exact ⟨1,0,by decide⟩
  | prime_mul p n hp ih =>
    exact normRep_mul (normRep_prime hp (h p hp (by simp)))
      (ih fun q hq hd => h q hq (dvd_mul_of_dvd_right hd p))

theorem split8_of_mul {m n : ℕ} (h : split8 (m*n)) (hm : split8 m) : split8 n := by
  unfold split8 at *
  rw [Nat.mul_mod] at h
  have : n % 8 < 8 := Nat.mod_lt n (by decide)
  rcases hm with h1 | h1 <;> rw [h1] at h <;> omega

theorem split8_of_factors {m : ℕ} (hm : 0 < m)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → split8 p) : split8 m := by
  induction m using induction_on_primes with
  | zero => omega
  | one => exact Or.inl rfl
  | prime_mul p n hp ih =>
    have h₁ := h p hp (by simp)
    have h₂ := ih (Nat.pos_of_mul_pos_left hm) (fun q hq hd => h q hq (dvd_mul_of_dvd_right hd p))
    unfold split8 at *
    rw [Nat.mul_mod]
    rcases h₁ with e | e <;> rcases h₂ with f | f <;> rw [e, f] <;> norm_num

def sifted (m : ℕ) : Prop :=
  split8 m ∧ ∀ p : ℕ, p.Prime → p^2 ≤ m → p ∣ m → split8 p

theorem normRep_sifted {m : ℕ} (h : sifted m) : normRep m := by
  apply normRep_factors
  intro p hp hd
  by_cases hs : p^2 ≤ m
  · exact h.2 p hp hs hd
  obtain ⟨k,rfl⟩ := hd
  have hk : 0 < k := by
    by_contra! he
    have := h.1
    simp [show k = 0 by omega, split8] at this
  have hkp : k < p := by nlinarith
  have hk' : split8 k := by
    apply split8_of_factors hk
    intro q hq hdq
    have hqk := Nat.le_of_dvd hk hdq
    exact h.2 q hq (by nlinarith) (dvd_mul_of_dvd_right hdq p)
  exact split8_of_mul (by rw [mul_comm]; exact h.1) hk'

theorem nine_criterion {n x d m : ℕ} (hx : ∃ t : ℕ, x = t^2 + d)
    (he : 2*n = 2*x^3 + d^2 + 9*m) (hm : 3*d^2 ≤ 2*m)
    (hs : sifted m) : 1 < a n := by
  have ho := hs.1
  unfold split8 at ho
  exact two_of_nine hx he hm (by omega) (normRep_sifted hs)

theorem three_criterion {n x d m X D M : ℕ}
    (hx : ∃ t : ℕ, x = t^2 + d) (he : 2*n = 2*x^3 + d^2 + 3*m)
    (hm : d^2 ≤ m) (hs : sifted m)
    (hX : ∃ t : ℕ, X = t^2 + D) (hE : 2*n = 2*X^3 + D^2 + 3*M)
    (hM : D^2 ≤ M) (hS : sifted M)
    (hne : x ≠ X ∨ d ≠ D) : 1 < a n := by
  obtain ⟨u,w,h⟩ := valid_of_three hx he hm (normRep_sifted hs)
  obtain ⟨U,W,H⟩ := valid_of_three hX hE hM (normRep_sifted hS)
  exact two_of_valid h H (by tauto)

def shift (t d : ℕ) := 2*(t^2+d)^3 + d^2

theorem shift_mod {p d D : ℕ} (t : ℕ) (h : d ≡ D [MOD p]) :
    shift t d ≡ shift t D [MOD p] :=
  ((((h.add_left (t^2)).pow 3).mul_left 2).add (h.pow 2))

set_option maxHeartbeats 2000000 in
theorem initial_shift (n : ℕ) :
    ∃ t d : ℕ, (t = 0 ∨ t = 2) ∧
      (2*n % 216 = (shift t d + 9) % 216 ∨
       2*n % 216 = (shift t d + 99) % 216 ∨
       2*n % 216 = (shift t d + 153) % 216 ∨
       2*n % 216 = (shift t d + 171) % 216) := by
  have hc : ∀ i : Fin 108, ∃ j : Fin 108, ∃ k : Fin 2,
      (2*i.val % 216 = (shift (2*k.val) j.val + 9) % 216 ∨
       2*i.val % 216 = (shift (2*k.val) j.val + 99) % 216 ∨
       2*i.val % 216 = (shift (2*k.val) j.val + 153) % 216 ∨
       2*i.val % 216 = (shift (2*k.val) j.val + 171) % 216) := by decide +kernel
  obtain ⟨j,k,h⟩ := hc ⟨n % 108, by omega⟩
  have h' : 2*(n%108) % 216 = 2*n % 216 := by omega
  exact ⟨2*k.val, j.val, by omega, by simpa only [h'] using h⟩

theorem avoid_shift (n : ℕ) {t p : ℕ} (ht : t = 0 ∨ t = 2) (hp : 5 ≤ p) :
    ∃ d : ℕ, ¬ 2*n ≡ shift t d [MOD p] := by
  by_contra! h
  have h₁ := (h 1).symm.trans (h 0)
  have h₂ := (h 2).symm.trans (h 0)
  rcases ht with rfl | rfl
  · have : p ∣ 3 := Nat.modEq_zero_iff_dvd.mp h₁
    have := Nat.le_of_dvd (by decide : 0 < 3) this
    omega
  · have e₁ : 128 + 123 ≡ 128 + 0 [MOD p] := h₁
    have e₂ : 128 + 308 ≡ 128 + 0 [MOD p] := h₂
    have e₃ : p ∣ 123 := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) e₁)
    have e₄ : p ∣ 308 := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) e₂)
    have hdiv : p ∣ 308 * 2 - 123 * 5 :=
      Nat.dvd_sub (dvd_mul_of_dvd_left e₄ _) (dvd_mul_of_dvd_left e₃ _)
    have : p ∣ 1 := by simpa only [show 308 * 2 - 123 * 5 = (1 : ℕ) by norm_num] using hdiv
    have := Nat.eq_one_of_dvd_one this
    omega

theorem crt_shift {q t : ℕ} (hq : 0 < q) (ht : t = 0 ∨ t = 2) (n b : ℕ) :
    ∃ d < 216*q, d ≡ b [MOD 216] ∧
      ∀ p : ℕ, p.Prime → p ∣ q → 5 ≤ p → ¬ 2*n ≡ shift t d [MOD p] := by
  let S := q.primeFactors.filter (5 ≤ ·)
  have hs (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 5 ≤ p := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hp
    exact ⟨(Nat.mem_primeFactors.mp h₁).1,h₂⟩
  have hz (p : ℕ) (hp : p ∈ S) : id p ≠ 0 := (hs p hp).1.ne_zero
  have hpair : (S : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
    fun p hp l hl hne => (Nat.coprime_primes (hs p hp).1 (hs l hl).1).mpr hne
  have hco : Nat.Coprime 216 (∏ p ∈ S, p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨pr,ge⟩ := hs p hp
    apply Nat.Coprime.symm
    apply pr.coprime_iff_not_dvd.mpr
    intro hd
    have h₆ : p ∣ 2*3 := pr.dvd_of_dvd_pow (n := 3) hd
    rcases pr.dvd_mul.mp h₆ with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) h
      omega
  have hw : ∀ p : ℕ, ∃ d : ℕ, 5 ≤ p → ¬ 2*n ≡ shift t d [MOD p] := by
    intro p
    by_cases h : 5 ≤ p
    · obtain ⟨d,hd⟩ := avoid_shift n ht h
      exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun hh => (h hh).elim⟩
  choose f hf using hw
  let r := Nat.chineseRemainderOfFinset f id S hz hpair
  let d := Nat.chineseRemainder hco b r.val
  have hprod : (∏ p ∈ S, p) ∣ q :=
    dvd_trans (Finset.prod_dvd_prod_of_subset S q.primeFactors id (Finset.filter_subset _ _))
      (Nat.prod_primeFactors_dvd q)
  refine ⟨d.val, ?_, d.property.1, ?_⟩
  · exact lt_of_lt_of_le (Nat.chineseRemainder_lt_mul hco b r.val (by decide)
      (ne_of_gt (Nat.pos_of_dvd_of_pos hprod hq))) (Nat.mul_le_mul_left 216 (Nat.le_of_dvd hq hprod))
  · intro p hp hd ge he
    have hmem : p ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hq.ne'⟩,ge⟩
    have hdiv : p ∣ ∏ l ∈ S, l := Finset.dvd_prod_of_mem id hmem
    have hm := (d.property.2.of_dvd hdiv).trans (r.property p hmem)
    exact hf p ge (he.trans (shift_mod t hm))

theorem reduced_residue {n t d : ℕ} (he : shift t d ≤ 2*n)
    (h : 2*n % 216 = (shift t d + 9) % 216 ∨
       2*n % 216 = (shift t d + 99) % 216 ∨
       2*n % 216 = (shift t d + 153) % 216 ∨
       2*n % 216 = (shift t d + 171) % 216) :
    ∃ m, 2*n = shift t d + 9*m ∧ split8 m ∧ m % 3 ≠ 0 := by
  have hres : ∃ r, (r = 9 ∨ r = 99 ∨ r = 153 ∨ r = 171) ∧
      2*n ≡ shift t d + r [MOD 216] := by
    rcases h with h | h | h | h
    · exact ⟨9, by decide, h⟩
    · exact ⟨99, by decide, h⟩
    · exact ⟨153, by decide, h⟩
    · exact ⟨171, by decide, h⟩
  obtain ⟨r,hr,hm⟩ := hres
  have hz : (2*n - shift t d) % 216 = r % 216 := by
    simpa only [Nat.ModEq, Nat.add_sub_cancel_left] using
      (Nat.ModEq.sub he (Nat.le_add_right _ _) hm (Nat.ModEq.refl (shift t d)))
  refine ⟨(2*n - shift t d)/9, ?_⟩
  unfold split8
  rcases hr with rfl | rfl | rfl | rfl <;> omega

def threshold (q : ℕ) := (216*q+4)^3 + 8*(216*q+4)^2

theorem finite_sieve {n q : ℕ} (hq : 0 < q) (hn : threshold q ≤ n) :
    ∃ t d m : ℕ, (t = 0 ∨ t = 2) ∧ d < 216*q ∧
      2*n = shift t d + 9*m ∧ 3*d^2 ≤ 2*m ∧ split8 m ∧ m.Coprime (8*q) := by
  obtain ⟨t,b,ht,hb⟩ := initial_shift n
  obtain ⟨d,hd,hdb,hp⟩ := crt_shift hq ht n b
  have hmod := shift_mod t hdb
  unfold Nat.ModEq at hmod
  have hx : t^2 + d ≤ 216*q+4 := by rcases ht with rfl | rfl <;> omega
  have hsz : 2*shift t d + 27*d^2 ≤ 4*n := by
    unfold threshold at hn
    unfold shift
    have h₁ := Nat.pow_le_pow_left hx 3
    have h₂ := Nat.pow_le_pow_left (show d ≤ 216*q+4 by omega) 2
    omega
  obtain ⟨m,he,hm,h₃⟩ := reduced_residue (n := n) (t := t) (d := d) (by omega) (by omega)
  refine ⟨t,d,m,ht,hd,he,by omega,hm,?_⟩
  apply Nat.coprime_of_dvd
  intro p pr hpm hprod
  have hge : 5 ≤ p := by
    have hlo := pr.two_le
    by_contra! h
    interval_cases p
    · unfold split8 at hm
      omega
    · omega
    · exact (by decide : ¬ Nat.Prime 4) pr
  have hdq : p ∣ q := by
    rcases pr.dvd_mul.mp hprod with h | h
    · have h₂ : p ∣ 2 := pr.dvd_of_dvd_pow (n := 3) h
      have := Nat.le_of_dvd (by decide : 0 < 2) h₂
      omega
    · exact h
  apply hp p pr hdq hge
  rw [he]
  simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hpm 9)).add_left (shift t d)

theorem progression (q r B : ℕ) (hq : 0 < q) :
    ∃ n ≥ B, n ≡ r [MOD q] ∧ 1 < a n := by
  let N := r + q*(threshold q + B)
  have hlo : threshold q + B ≤ N := by
    dsimp [N]
    nlinarith
  obtain ⟨t,d,m,_,_,he,hm,hs,hc⟩ :=
    finite_sieve (n := N) hq (by omega)
  obtain ⟨p,hmp,hp,hpm⟩ :=
    Nat.forall_exists_prime_gt_and_modEq m (by positivity : 8*q ≠ 0) hc
  have hsp : split8 p := by
    have h8 : p % 8 = m % 8 := hpm.of_dvd (dvd_mul_right 8 q)
    unfold split8 at *
    rwa [h8]
  have hd : 8*q ∣ p-m := Nat.modEq_iff_dvd' hmp.le |>.mp hpm.symm
  obtain ⟨k,hk⟩ := hd
  have hpk : p = m+8*q*k := by omega
  refine ⟨N + q*(36*k), by omega, ?_, ?_⟩
  · change r + q*(threshold q + B) + q*(36*k) ≡ r [MOD q]
    simp [Nat.ModEq, Nat.add_mod]
  · apply two_of_nine (m := p) (d := d) (x := t^2+d) ⟨t,rfl⟩ _ (by omega) _ (normRep_prime hp hsp)
    · unfold shift at he
      rw [hpk]
      linear_combination he
    · unfold split8 at hsp
      omega

theorem inert_dvd {p u w : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hs : ¬ split8 p)
    (hd : p ∣ u^2 + 2*w^2) : p ∣ u ∧ p ∣ w := by
  have : Fact p.Prime := ⟨hp⟩
  have hr := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hr
  have hw : (w : ZMod p) = 0 := by
    by_contra hne
    apply hs
    apply (ZMod.exists_sq_eq_neg_two_iff h2).mp
    refine ⟨(u : ZMod p)/w, ?_⟩
    rw [← sq, div_pow, eq_div_iff (pow_ne_zero _ hne)]
    linear_combination -hr
  rw [hw, sq (0 : ZMod p), mul_zero, mul_zero, add_zero] at hr
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp (sq_eq_zero_iff.mp hr),
    (ZMod.natCast_eq_zero_iff _ _).mp hw⟩

theorem forbid_residue {p n f : ℕ} (hp : p.Prime) (hs : p % 8 = 5)
    (h : 2*n ≡ f+p [MOD p^2]) (u w : ℕ) : 2*n ≠ f+(u^2+2*w^2) := by
  intro he
  rw [he] at h
  have hr := Nat.ModEq.add_left_cancel' f h
  have hd : p ∣ u^2+2*w^2 := (hr.dvd_iff (by simp [sq])).mpr (dvd_refl _)
  obtain ⟨hu,hw⟩ := inert_dvd hp (by omega) (by unfold split8; omega) hd
  have hd₂ : p^2 ∣ u^2+2*w^2 :=
    dvd_add (pow_dvd_pow_of_dvd hu _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hw _) 2)
  have hpp := Nat.le_of_dvd hp.pos ((hr.dvd_iff (dvd_refl _)).mp hd₂)
  nlinarith [hp.two_le]

theorem half_residue {p : ℕ} (hp : p % 8 = 5) (b : ℕ) :
    ∃ j : ℕ, 2*j ≡ b [MOD p^2] := by
  have h := parity p
  by_cases he : b % 2 = 0
  · exact ⟨b/2, by rw [show 2*(b/2) = b by omega]⟩
  · refine ⟨(b+p^2)/2, ?_⟩
    rw [show 2*((b+p^2)/2) = b+p^2 by omega]
    simp [Nat.ModEq]

theorem exclude_shifts {q : ℕ} (hq : 0 < q) (r K : ℕ) :
    ∃ k b : ℕ, 0 < k ∧ ∀ n : ℕ, n ≡ b [MOD k] →
      n ≡ r [MOD q] ∧ ∀ f < K, ∀ u w : ℕ, 2*n ≠ f+(u^2+2*w^2) := by
  induction K with
  | zero => exact ⟨q,r,hq,fun n h => ⟨h, by simp⟩⟩
  | succ K ih =>
    obtain ⟨k,b,hk,h⟩ := ih
    obtain ⟨p,hkp,hp,h5⟩ :=
      Nat.forall_exists_prime_gt_and_modEq k (by decide : 8 ≠ 0) (by decide : Nat.Coprime 5 8)
    have he : p % 8 = 5 := h5
    obtain ⟨j,hj⟩ := half_residue he (K+p)
    have co : k.Coprime (p^2) := by
      apply Nat.Coprime.pow_right
      exact (hp.coprime_iff_not_dvd.mpr (fun hd => hkp.not_ge (Nat.le_of_dvd hk hd))).symm
    let B := Nat.chineseRemainder co b j
    have hp₀ := hp.pos
    refine ⟨k*p^2,B.val,by positivity,?_⟩
    intro n hn
    obtain ⟨hnr,hex⟩ := h n ((hn.of_dvd (dvd_mul_right k _)).trans B.property.1)
    refine ⟨hnr, ?_⟩
    intro f hf
    by_cases hfk : f < K
    · exact hex f hfk
    · have hnj := (hn.of_dvd (dvd_mul_left (p^2) k)).trans B.property.2
      rw [show f = K by omega]
      exact forbid_residue hp he ((hnj.mul_left 2).trans hj)

theorem large_cube_required {q : ℕ} (hq : 0 < q) (r B N : ℕ) :
    ∃ n ≥ N, n ≡ r [MOD q] ∧ 1 < a n ∧
      ∀ x y z w : ℕ, P n x y z w → B < x := by
  obtain ⟨k,b,hk,h⟩ := exclude_shifts hq r (2*B^3+B^2+1)
  obtain ⟨n,hn,hnb,ha⟩ := progression k b N hk
  obtain ⟨hr,hex⟩ := h n hnb
  refine ⟨n,hn,hr,ha,?_⟩
  intro x y z w hP
  obtain ⟨⟨t,ht⟩,_,he⟩ := valid_of_mem hP
  by_contra! hle
  have h₁ := Nat.pow_le_pow_left hle 3
  have h₂ := Nat.pow_le_pow_left (show z-y ≤ B by omega) 2
  apply hex (2*x^3+(z-y)^2) (by omega) (y+z) w
  rw [he]
  ring

theorem turning_point {k D : ℝ} (hk : 0 < k) (hD : 24*k^2 ≤ D) :
    ∃ j : ℝ, 0 ≤ j ∧ k/8 ≤ j^2 ∧ j^2 ≤ k/6 ∧
      D*(6*j^2-k)+2*(k-2*j^2)^3 = 0 := by
  let F := fun s : ℝ => D*(6*s-k)+2*(k-2*s)^3
  have h₁ : F (k/8) ≤ 0 := by
    dsimp [F]
    linarith only [mul_le_mul_of_nonneg_right hD hk.le, pow_pos hk 3]
  have h₂ : 0 ≤ F (k/6) := by
    dsimp [F]
    linarith only [pow_pos hk 3]
  obtain ⟨s,⟨hl,hu⟩,he⟩ := intermediate_value_Icc (f := F) (show k/8 ≤ k/6 by linarith)
    (by unfold F; fun_prop) (show (0 : ℝ) ∈ Set.Icc (F (k/8)) (F (k/6)) from ⟨h₁,h₂⟩)
  refine ⟨Real.sqrt s, Real.sqrt_nonneg _, ?_⟩
  rw [Real.sq_sqrt (by linarith : 0 ≤ s)]
  exact ⟨hl,hu,he⟩

theorem tangent_identity {j w k D b : ℝ}
    (hF : D*(6*j^2-k)+2*(k-2*j^2)^3 = 0)
    (hw : 2*(k-2*j^2)^2 + 9*w^2 = D)
    (hb : 9*w*b = 8*j*(k-2*j^2)) (hp : 0 < w) :
    9*b^2 + 48*j^2 = 8*k := by
  apply mul_left_cancel₀ (show 9*w^2 ≠ 0 by positivity)
  linear_combination (9*w*b+8*j*(k-2*j^2))*hb + 8*hF + 8*(6*j^2-k)*hw

structure Tangent (T k D : ℝ) where
  j : ℝ
  w : ℝ
  b : ℝ
  jlo : T^6/4 ≤ j
  jhi : j ≤ T^6
  jsize : j^2 ≤ k/6
  wlo : k ≤ w
  whi : w ≤ 16*T^12
  blo : 0 ≤ b
  bhi : b ≤ 2*T^6
  curve : 2*(k-2*j^2)^2 + 9*w^2 = D
  slope : 9*w*b = 8*j*(k-2*j^2)
  curvature : 9*b^2 + 48*j^2 = 8*k

theorem tangent_exists {T k D : ℝ} (hT : 0 < T) (hk : T^12 ≤ k) (hk' : k ≤ 4*T^12)
    (hD : 24*k^2 ≤ D) (hD' : D ≤ 100*k^2) : Nonempty (Tangent T k D) := by
  have hk₀ : 0 < k := lt_of_lt_of_le (by positivity) hk
  obtain ⟨j,hj,hl,hu,hF⟩ := turning_point hk₀ hD
  have hjk : 0 ≤ k-2*j^2 := by linarith
  have hkj : (k-2*j^2)^2 ≤ k^2 := by
    apply pow_le_pow_left₀ hjk _ 2
    nlinarith
  let w := Real.sqrt ((D-2*(k-2*j^2)^2)/9)
  have hw₀ : 0 ≤ w := Real.sqrt_nonneg _
  have hw : 2*(k-2*j^2)^2 + 9*w^2 = D := by
    dsimp [w]
    rw [Real.sq_sqrt (by linarith [sq_nonneg k])]
    ring
  have hwk : k ≤ w := le_of_sq_le_sq (by linarith [sq_nonneg k]) hw₀
  have hp := hk₀.trans_le hwk
  let b := 8*j*(k-2*j^2)/(9*w)
  have hb : 9*w*b = 8*j*(k-2*j^2) := mul_div_cancel₀ _ (by positivity)
  have hc := tangent_identity hF hw hb hp
  refine ⟨⟨j,w,b,?_,?_,hu,hwk,?_,?_,?_,hw,hb,hc⟩⟩
  · apply le_of_sq_le_sq _ hj
    linarith only [hl,hk,pow_pos hT 12]
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [hu,hk',pow_pos hT 12]
  · have : w ≤ 4*k := le_of_sq_le_sq (by linarith [sq_nonneg (k-2*j^2),sq_nonneg k]) (by positivity)
    linarith
  · dsimp [b]
    positivity
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [hc,hk',sq_nonneg j,pow_pos hT 12]

theorem Tangent.expand {T k D : ℝ} (a : Tangent T k D) (h δ : ℝ) :
    2*(k-2*(a.j+h)^2)^2+9*(a.w+a.b*h+δ)^2-D =
      32*a.j*h^3 + 8*h^4 + 18*a.w*δ + 18*a.b*h*δ + 9*δ^2 := by
  linear_combination a.curve + 2*h*a.slope + h^2*a.curvature

theorem cubic_reach {j T y : ℝ} (hT : 0 < T) (hj : T^6/4 ≤ j)
    (hy : |y| ≤ 288*T^12) (c : ℝ) :
    ∃ s : ℝ, |s| ≤ 8*T^2 ∧ 32*j*s^3+c*s = y := by
  let F := fun x : ℝ => 32*j*x^3+c*x
  have hf : ∀ x, F (-x) = -F x := by intro x; dsimp [F]; ring
  have h : 3072*T^12 ≤ F (8*T^2) - 2*F (4*T^2) := by
    dsimp [F]
    linarith only [mul_le_mul_of_nonneg_right hj (pow_pos hT 6).le]
  obtain ⟨l,u⟩ := abs_le.mp hy
  by_cases hmax : 288*T^12 ≤ F (8*T^2)
  · obtain ⟨s,hs,he⟩ := intermediate_value_Icc (f := F)
      (show -(8*T^2) ≤ 8*T^2 by nlinarith) (by unfold F; fun_prop)
      (show y ∈ Set.Icc (F (-(8*T^2))) (F (8*T^2)) by rw [hf]; constructor <;> linarith)
    exact ⟨s, abs_le.mpr hs, he⟩
  · obtain ⟨s,hs,he⟩ := intermediate_value_Icc' (f := F)
      (show -(4*T^2) ≤ 4*T^2 by nlinarith) (by unfold F; fun_prop)
      (show y ∈ Set.Icc (F (4*T^2)) (F (-(4*T^2))) by
        rw [hf]; constructor <;> linarith [pow_pos hT 12])
    exact ⟨s, (abs_le.mpr hs).trans (by nlinarith), he⟩

theorem dist_floor (x : ℝ) : |(⌊x⌋ : ℝ) - x| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [Int.floor_le x,Int.lt_floor_add_one x]

structure Nearby (T j w b : ℝ) where
  J : ℤ
  W : ℤ
  s : ℝ
  h : ℝ
  δ : ℝ
  e : ℝ
  J_eq : J = j + h
  W_eq : W = w + b*h + δ
  s_bound : |s| ≤ 8*T^2
  dist : |h-s| ≤ 2*T
  db : |δ| ≤ 10*T
  eb : |e| ≤ 1/T
  cancel : 32*j*s^3 + 18*w*(δ-e) = 0

theorem round_line {T j w b : ℝ} (hT : 1 ≤ T)
    (hj : T^6/4 ≤ j) (hw : 0 ≤ w) (hw' : w ≤ 16*T^12)
    (p q : ℤ) (hq : 1 ≤ (q : ℝ)) (hq' : (q : ℝ) ≤ T) (hp : |(p : ℝ)-b*q| ≤ 1/T) :
    Nonempty (Nearby T j w b) := by
  have h₀ : 0 < T := by linarith
  have hq₀ : (0 : ℝ) < q := by linarith
  let J₀ := ⌊j⌋
  let W₀ := ⌊w+b*(J₀-j)⌋
  let d : ℝ := W₀-(w+b*(J₀-j))
  have hd : |d| ≤ 1 := dist_floor _
  let E : ℝ := p-b*q
  have hgoal : |-(18*w*d)| ≤ 288*T^12 := by
    rw [abs_neg,abs_mul,abs_of_nonneg (show 0 ≤ 18*w by positivity)]
    calc
      _ ≤ 18*(16*T^12)*1 := by gcongr
      _ = _ := by ring
  obtain ⟨s,hs,hc⟩ := cubic_reach h₀ hj hgoal (18*w*E/q)
  let z := ⌊s/q⌋
  let r : ℝ := z-s/q
  have hr : |r| ≤ 1 := dist_floor _
  have hz : |(z : ℝ)| ≤ 9*T^2 := by
    have hdiv : |s/q| ≤ 8*T^2 := by
      rw [abs_div,abs_of_pos hq₀,div_le_iff₀ hq₀]
      exact hs.trans (le_mul_of_one_le_right (by positivity) hq)
    calc
      _ = |r+s/q| := by dsimp [r]; ring_nf
      _ ≤ |r| + |s/q| := abs_add_le _ _
      _ ≤ _ := by nlinarith
  refine ⟨⟨J₀+q*z,W₀+p*z,s,(J₀-j)+q*z,d+E*z,E*r,?_,?_,hs,?_,?_,?_,?_⟩⟩
  · push_cast; ring
  · dsimp [E,d]; push_cast; ring
  · rw [show (J₀-j)+(q : ℝ)*z-s = (J₀-j)+q*r by dsimp [r]; field_simp; ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_pos hq₀]
    have hJ : |(J₀ : ℝ)-j| ≤ 1 := dist_floor _
    nlinarith [mul_le_mul_of_nonneg_left hr hq₀.le]
  · apply (abs_add_le _ _).trans
    rw [abs_mul]
    calc
      _ ≤ 1 + (1/T)*(9*T^2) := by gcongr
      _ = 1 + 9*T := by field_simp
      _ ≤ _ := by linarith
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hr).trans hp
  · dsimp [r]
    field_simp at hc ⊢
    linear_combination hc

theorem Nearby.h_bound {T j w b : ℝ} (r : Nearby T j w b) (hT : 1 ≤ T) :
    |r.h| ≤ 10*T^2 := by
  have h := abs_add_le (r.h-r.s) r.s
  rw [sub_add_cancel] at h
  nlinarith [r.dist,r.s_bound]

theorem Nearby.cube_error {T j w b : ℝ} (r : Nearby T j w b) (hT : 1 ≤ T) :
    |r.h^3-r.s^3| ≤ 600*T^5 := by
  have hh := r.h_bound hT
  have hs : |r.s| ≤ 10*T^2 := by nlinarith [r.s_bound]
  have h₀ : 0 < T := by linarith
  rw [show r.h^3-r.s^3 = (r.h-r.s)*(r.h^2+r.h*r.s+r.s^2) by ring, abs_mul]
  calc
    _ ≤ |r.h-r.s| *(|r.h^2+r.h*r.s|+|r.s^2|) := by gcongr; exact abs_add_le _ _
    _ ≤ |r.h-r.s| *(|r.h^2|+|r.h*r.s|+|r.s^2|) := by gcongr; exact abs_add_le _ _
    _ ≤ 2*T*((10*T^2)^2+(10*T^2)*(10*T^2)+(10*T^2)^2) := by
      rw [abs_pow,abs_mul,abs_pow]
      gcongr
      exact r.dist
    _ = _ := by ring

theorem round_tangent {T : ℕ} {k D : ℝ} (hT : 10 ≤ T) (hk : 0 < k)
    (a : Tangent T k D) : Nonempty (Nearby T a.j a.w a.b) := by
  obtain ⟨p,q,hq,hq',hp⟩ := Real.exists_int_int_abs_mul_sub_le a.b (n := T) (by omega)
  have h₀ : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  apply round_line (by exact_mod_cast (show 1 ≤ T by omega)) a.jlo
    (hk.le.trans a.wlo) a.whi p q (by exact_mod_cast (show 1 ≤ q by omega)) (by exact_mod_cast hq')
  rw [abs_sub_comm,mul_comm a.b]
  exact hp.trans (by gcongr; linarith)

theorem tangent_error {T k D : ℝ} (hT : 1 ≤ T) (hk : 0 < k)
    (a : Tangent T k D) (r : Nearby T a.j a.w a.b) :
    |2*(k-2*(r.J : ℝ)^2)^2 + 9*(r.W : ℝ)^2 - D| ≤ 110000*T^11 := by
  have ht : 0 < T := by linarith
  have hj : 0 ≤ a.j := le_trans (by positivity) a.jlo
  have hw := hk.le.trans a.wlo
  have hb := a.blo
  have hh := r.h_bound hT
  have hc := r.cube_error hT
  have hj' := a.jhi
  have hw' := a.whi
  have hb' := a.bhi
  have hd := r.db
  have he := r.eb
  have h₁ : |32*a.j*(r.h^3-r.s^3)| ≤ 19200*T^11 := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 32*a.j by positivity)]
    calc
      _ ≤ 32*T^6*(600*T^5) := by gcongr
      _ = _ := by ring
  have h₂ : |8*r.h^4| ≤ 80000*T^8 := by
    rw [abs_mul,abs_pow,abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    calc
      _ ≤ 8*(10*T^2)^4 := by gcongr
      _ = _ := by ring
  have h₃ : |18*a.w*r.e| ≤ 288*T^11 := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 18*a.w by positivity)]
    calc
      _ ≤ 18*(16*T^12)*(1/T) := by gcongr
      _ = _ := by field_simp; ring
  have h₄ : |18*a.b*r.h*r.δ| ≤ 3600*T^9 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ 18*a.b by positivity)]
    calc
      _ ≤ 18*(2*T^6)*(10*T^2)*(10*T) := by gcongr
      _ = _ := by ring
  have h₅ : |9*r.δ^2| ≤ 900*T^2 := by
    rw [abs_mul,abs_pow,abs_of_pos (by norm_num : (0 : ℝ) < 9)]
    calc
      _ ≤ 9*(10*T)^2 := by gcongr
      _ = _ := by ring
  rw [r.J_eq,r.W_eq,a.expand]
  rw [show 32*a.j*r.h^3 + 8*r.h^4 + 18*a.w*r.δ =
      32*a.j*(r.h^3-r.s^3) + 8*r.h^4 + 18*a.w*r.e by linear_combination r.cancel]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) h₅).trans ?_
  refine (add_le_add_left (add_le_add (abs_add_le _ _) h₄) _).trans ?_
  have h₁₂ := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  linarith only [h₁₂,h₃,pow_le_pow_right₀ hT (by decide : 2 ≤ 11),
    pow_le_pow_right₀ hT (by decide : 8 ≤ 11),pow_le_pow_right₀ hT (by decide : 9 ≤ 11),
    pow_pos ht 11]

theorem rounded_size {T k D : ℝ} (hT : 10 ≤ T) (hk : T^12 ≤ k)
    (a : Tangent T k D) (r : Nearby T a.j a.w a.b) :
    2*(r.J : ℝ)^2 ≤ k ∧ |(r.W : ℝ)| ≤ 17*T^12 := by
  have ht : 1 ≤ T := by linarith
  have ht₀ : 0 < T := by linarith
  have hh := r.h_bound ht
  have hpow : 10000*T^4 ≤ T^12 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hT 8
    linarith only [mul_le_mul_of_nonneg_right h (pow_pos ht₀ 4).le, pow_pos ht₀ 4]
  constructor
  · rw [r.J_eq]
    have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at hs
    linarith only [a.jsize,sq_nonneg (a.j-r.h),hs,hpow,hk,pow_pos ht₀ 4]
  · rw [r.W_eq]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) r.db).trans ?_
    rw [abs_mul,abs_of_nonneg a.blo,abs_of_nonneg ((le_trans (by positivity) hk).trans a.wlo)]
    have hb := a.bhi
    calc
      _ ≤ 16*T^12+2*T^6*(10*T^2)+10*T := by gcongr; exact a.whi
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hT 4) (pow_pos ht₀ 8).le
        linarith only [h, pow_pos ht₀ 8, pow_le_pow_right₀ ht (by decide : 1 ≤ 8)]

theorem quartic_approx {T k D : ℕ} (hT : 10 ≤ T)
    (hk : T^12 ≤ k) (hk' : k ≤ 4*T^12) (hD : 24*k^2 ≤ D) (hD' : D ≤ 100*k^2) :
    ∃ J W : ℕ, 2*J^2 ≤ k ∧ W ≤ 17*T^12 ∧
      2*(k-2*J^2)^2 + 9*W^2 ≤ D+110000*T^11 ∧
      D ≤ 2*(k-2*J^2)^2 + 9*W^2+110000*T^11 := by
  have htr : (10 : ℝ) ≤ T := by exact_mod_cast hT
  have hkr : (T : ℝ)^12 ≤ k := by exact_mod_cast hk
  have ht₀ : (0 : ℝ) < T := by linarith
  have hk₀ : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hkr
  obtain ⟨a⟩ := tangent_exists ht₀ hkr (by exact_mod_cast hk')
    (D := D) (by exact_mod_cast hD) (by exact_mod_cast hD')
  obtain ⟨r⟩ := round_tangent hT hk₀ a
  obtain ⟨hj,hw⟩ := rounded_size htr hkr a r
  have he := tangent_error (by linarith) hk₀ a r
  have hj' : 2*r.J.natAbs^2 ≤ k := by
    zify
    rw [sq_abs]
    exact_mod_cast hj
  refine ⟨r.J.natAbs,r.W.natAbs,hj',?_,?_⟩
  · zify
    exact_mod_cast hw
  · rw [abs_sub_le_iff] at he
    zify [hj']
    rw [sq_abs,sq_abs]
    exact_mod_cast (show
      2*((k : ℝ)-2*(r.J : ℝ)^2)^2 + 9*(r.W : ℝ)^2 ≤ D+110000*(T : ℝ)^11 ∧
      (D : ℝ) ≤ 2*((k : ℝ)-2*(r.J : ℝ)^2)^2 + 9*(r.W : ℝ)^2+110000*(T : ℝ)^11 by
        constructor <;> linarith [he.1,he.2])

theorem between_powers (c a e n : ℕ) (hc : 0 < c) (he : e ≠ 0) (hn : c*a^e ≤ n) :
    ∃ k : ℕ, c*(k+a)^e ≤ n ∧ n < c*(k+(a+1))^e := by
  let P := fun k : ℕ => c*(k+a)^e ≤ n
  have h₀ : P 0 := by simpa [P] using hn
  let k := Nat.findGreatest P n
  refine ⟨k, Nat.findGreatest_spec (Nat.zero_le n) h₀, ?_⟩
  by_contra! hh
  have h₁ : P (k+1) := by simpa [P, add_assoc,add_comm 1 a] using hh
  have h₂ := Nat.le_self_pow he (k+(a+1))
  have h₃ := le_mul_of_one_le_left (Nat.zero_le ((k+(a+1))^e)) hc
  exact Nat.findGreatest_is_greatest (P := P) (n := n)
    (show k < k+1 by omega) (by omega) h₁

theorem choose_v {N U : ℕ} (hU : 200 ≤ U) (hN : U^2 ≤ N) (hN' : N ≤ 4*U^2) :
    ∃ v R : ℕ, U ≤ 6*v ∧ N = 18*v^2+R ∧ 24*U ≤ R ∧ R ≤ 100*U := by
  have hl : 18*4^2 ≤ N := by nlinarith
  obtain ⟨v,hv,hv'⟩ := between_powers 18 4 2 N (by decide) (by decide) hl
  have hu : U ≤ 5*(v+5) := (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp (by nlinarith)
  have h₁ : 2*v ≤ U := (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp (by nlinarith)
  have h₂ : U ≤ 6*v := by omega
  obtain ⟨R,hr⟩ := Nat.exists_eq_add_of_le (by nlinarith : 18*v^2 ≤ N)
  exact ⟨v,R,h₂,hr,by nlinarith,by nlinarith⟩

theorem choose_k {R V : ℕ} (hV : 100 ≤ V) (hR : 24*V^3 ≤ R) (hR' : R ≤ 100*V^3) :
    ∃ k D : ℕ, V ≤ k ∧ k ≤ 4*V ∧ R = 8*k^3+D ∧ 24*k^2 ≤ D ∧ D ≤ 100*k^2 := by
  have h₀ := Nat.pow_le_pow_left hV 3
  obtain ⟨k,hk,hk'⟩ := between_powers 8 1 3 R (by decide) (by decide) (by omega)
  have h₁ : V ≤ k := by
    by_contra! h
    have h₂ := Nat.pow_le_pow_left (show k+(1+1) ≤ V+1 by omega) 3
    have h₃ : 100*V^2 ≤ V^3 := by nlinarith [Nat.mul_le_mul_right (V^2) hV]
    nlinarith [Nat.le_self_pow (n := 2) (by decide) V]
  have h₂ : k ≤ 4*V := (Nat.pow_le_pow_iff_left (n := 3) (by decide)).mp (by nlinarith)
  obtain ⟨D,hd⟩ := Nat.exists_eq_add_of_le (by nlinarith : 8*k^3 ≤ R)
  refine ⟨k,D,h₁,h₂,hd,by nlinarith,?_⟩
  nlinarith [Nat.mul_le_mul_left k (show 100 ≤ k by omega)]

theorem nearby_two {k J W v : ℕ} (hJ : 2*J^2 ≤ k) (hW : W < v) (hv : k ≤ v) :
    1 < a (18*v^2+8*k^3+(2*(k-2*J^2)^2+9*W^2)) := by
  let d := 2*(k-2*J^2)
  have hd : (2*J)^2+d = 2*k := by dsimp [d]; nlinarith [Nat.sub_add_cancel hJ]
  have hx : ∃ t : ℕ, 2*k = t^2+d := ⟨2*J,hd.symm⟩
  let n := 18*v^2+8*k^3+(2*(k-2*J^2)^2+9*W^2)
  have h₁ : valid n (2*k) d (6*v) (3*W) := by
    refine ⟨hx, by dsimp [d]; omega, ?_⟩
    dsimp [n,d]
    ring
  have h₂ : valid n (2*k) d (2*v+4*W) (4*v-W) := by
    refine ⟨hx, by dsimp [d]; omega, ?_⟩
    dsimp [n,d]
    zify [hJ,show W ≤ 4*v by omega]
    ring
  exact two_of_valid h₁ h₂ (by omega)

theorem gap_scale {n T : ℕ} (hT : 10 ≤ T) (hn : 2*T^72 ≤ n) (hn' : n ≤ 4*T^72) :
    ∃ m ≤ n, 1 < a m ∧ n-m ≤ 220000*T^11 := by
  have h₀ : 0 < T := by omega
  have he : 110000*T^11 ≤ T^72 := by
    rw [show (72 : ℕ) = 61+11 by decide,pow_add]
    exact Nat.mul_le_mul_right _ (le_trans (by decide) (Nat.pow_le_pow_left hT 61))
  let N := n-110000*T^11
  have hp : (T^36)^2 = T^72 := by rw [← pow_mul]
  have ht : 200 ≤ T^36 := le_trans (by decide) (Nat.pow_le_pow_left hT 36)
  obtain ⟨v,R,hv,hN,hR,hR'⟩ := choose_v ht (N := N) (by dsimp [N]; omega) (by dsimp [N]; omega)
  have hp' : (T^12)^3 = T^36 := by rw [← pow_mul]
  have ht' : 100 ≤ T^12 := le_trans (by decide) (Nat.pow_le_pow_left hT 12)
  obtain ⟨k,D,hk,hk',hr,hD,hD'⟩ := choose_k ht' (R := R) (by omega) (by omega)
  obtain ⟨J,W,hJ,hW,hup,hlo⟩ := quartic_approx hT hk hk' hD hD'
  have hsize : 103*T^12 ≤ T^36 := by
    rw [show (36 : ℕ) = 24+12 by decide,pow_add]
    exact Nat.mul_le_mul_right _ (le_trans (by decide) (Nat.pow_le_pow_left hT 24))
  dsimp [N] at hN
  refine ⟨_,?_,nearby_two (v := v) hJ (show W < v by omega) (by omega),?_⟩ <;> omega

theorem gap_bound (n : ℕ) (hn : 2*144^72 ≤ n) :
    ∃ m ≤ n, 1 < a m ∧ (n-m)^72 ≤ 220000^72*n^11 := by
  obtain ⟨T,hT,hT'⟩ := between_powers 2 0 72 n (by decide) (by decide) (by simp)
  rw [Nat.add_zero] at hT
  have hl : 144 ≤ T := by
    by_contra! h
    have hpow := Nat.pow_le_pow_left (show T+(0+1) ≤ 144 by omega) 72
    omega
  have hs : (T+1)^72 ≤ 2*T^72 := by
    have hpow := Nat.pow_le_pow_left (show 144*(T+1) ≤ 145*T by omega) 72
    rw [mul_pow,mul_pow] at hpow
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 144^72)
    rw [← mul_assoc]
    exact hpow.trans (Nat.mul_le_mul_right _ (by decide))
  rw [zero_add] at hT'
  obtain ⟨m,hm,h,he⟩ := gap_scale (T := T) (by omega) hT (by omega : n ≤ 4*T^72)
  refine ⟨m,hm,h, (Nat.pow_le_pow_left he 72).trans ?_⟩
  rw [mul_pow,← pow_mul,mul_comm 11 72,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end A275299
#print axioms A275299.gap_bound
#print axioms A275299.large_cube_required
#print axioms A275299.nine_criterion
