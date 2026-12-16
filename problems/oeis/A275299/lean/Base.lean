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

end A275299
