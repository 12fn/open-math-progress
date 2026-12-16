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

def cubicShift (t i : ℕ) : ℤ :=
  8*(i : ℤ)^3 + 2*((i : ℤ)-2*(t : ℤ)^2)^2

theorem cubic_determinant {g : ℕ} {t a b c d : ℕ} {v : ℤ}
    (ha : (g : ℤ) ∣ cubicShift t a - v) (hb : (g : ℤ) ∣ cubicShift t b - v)
    (hc : (g : ℤ) ∣ cubicShift t c - v) (hd : (g : ℤ) ∣ cubicShift t d - v) :
    (g : ℤ) ∣ 8*((b : ℤ)-a)*(c-a : ℤ)*(d-a : ℤ)*(c-b : ℤ)*(d-b : ℤ)*(d-c : ℤ) := by
  have h₁ := dvd_mul_of_dvd_left (dvd_sub hd ha)
    (((b : ℤ)-a)*(c-a : ℤ)*(c-b : ℤ))
  have h₂ := dvd_mul_of_dvd_left (dvd_sub hc ha)
    (((b : ℤ)-a)*(d-a : ℤ)*(d-b : ℤ))
  have h₃ := dvd_mul_of_dvd_left (dvd_sub hb ha)
    (((c : ℤ)-a)*(d-a : ℤ)*(d-c : ℤ))
  convert dvd_add (dvd_sub h₁ h₂) h₃ using 1 <;> try rfl
  unfold cubicShift
  ring

theorem small_diff {i j s : ℕ} (hs : 0 < s) (h : 2*i/s = 2*j/s) :
    2*((i : ℤ)-j).natAbs < s := by
  have := Nat.div_add_mod (2*i) s
  rw [h] at this
  have hm := Nat.div_add_mod (2*j) s
  have h₁ := Nat.mod_lt (2*i) hs
  have h₂ := Nat.mod_lt (2*j) hs
  omega

theorem no_four {s g t a b c d : ℕ} {v : ℤ} (hs : 0 < s) (hg : s^6 ≤ g)
    (ha : (g : ℤ) ∣ cubicShift t a - v) (hb : (g : ℤ) ∣ cubicShift t b - v)
    (hc : (g : ℤ) ∣ cubicShift t c - v) (hd : (g : ℤ) ∣ cubicShift t d - v)
    (eb : 2*b/s = 2*a/s) (ec : 2*c/s = 2*a/s) (ed : 2*d/s = 2*a/s)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    False := by
  have h := Int.natAbs_dvd_natAbs.mpr (cubic_determinant ha hb hc hd)
  simp only [Int.natAbs_mul,Int.natAbs_natCast,show (8 : ℤ).natAbs = 8 by decide] at h
  have h₁ := small_diff hs eb
  have h₂ := small_diff hs ec
  have h₃ := small_diff hs ed
  have h₄ := small_diff hs (ec.trans eb.symm)
  have h₅ := small_diff hs (ed.trans eb.symm)
  have h₆ := small_diff hs (ed.trans ec.symm)
  have hp := Nat.le_of_dvd (by
    repeat' first | apply Nat.mul_pos | omega) h
  have hlt := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁.le h₂.le)
    (Nat.mul_le_mul h₃.le h₄.le)) (Nat.mul_le_mul h₅.le h₆.le)
  linarith only [hp,hlt,hg,Nat.pow_pos hs (n := 6)]

def block (g : ℕ) := 2 ^ Nat.log 64 g

theorem block_bounds {g : ℕ} (hg : 0 < g) :
    0 < block g ∧ block g ^ 6 ≤ g ∧ g < 64*block g ^ 6 := by
  have e : block g ^ 6 = 64 ^ Nat.log 64 g := by
    unfold block
    rw [← pow_mul,mul_comm,pow_mul,show (2 : ℕ)^6 = 64 by decide]
  rw [e]
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 64) g
  rw [pow_succ'] at h
  exact ⟨by unfold block; positivity, Nat.pow_log_le_self _ hg.ne', h⟩

theorem odd_factor_le {m n u v : ℕ} (h : 2^m*(2*u+1) = 2^n*(2*v+1)) : n ≤ m := by
  by_contra! he
  have hd : 2^(m+1) ∣ 2^m*(2*u+1) := h.symm ▸
    (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 he) (2*v+1))
  obtain ⟨k,hk⟩ := hd
  rw [pow_succ,mul_assoc] at hk
  have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^m) hk
  omega

def firstKey (g i : ℕ) := block g * (2*(2*i/block g)+1)

theorem firstKey_eq {g i G I : ℕ} (h : firstKey g i = firstKey G I) :
    block g = block G ∧ 2*i/block g = 2*I/block g := by
  unfold firstKey at h
  have hh : block g = block G := by
    exact congrArg (fun e : ℕ => 2^e) (le_antisymm (odd_factor_le h.symm) (odd_factor_le h))
  rw [← hh] at h
  have := Nat.eq_of_mul_eq_mul_left (by unfold block; positivity : 0 < block g) h
  exact ⟨hh, by omega⟩

def divisor (a b : ℤ) := if a = 0 then 1 else Nat.gcd a.natAbs b.natAbs

theorem divisor_pos (a b : ℤ) : 0 < divisor a b := by
  unfold divisor
  split
  · decide
  · exact Nat.gcd_pos_of_pos_left _ (by omega)

theorem divisor_dvd (a b : ℤ) : (divisor a b : ℤ) ∣ a ∧ (divisor a b : ℤ) ∣ b := by
  unfold divisor
  split
  · simp
  · simp only [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact ⟨Nat.gcd_dvd_left _ _,Nat.gcd_dvd_right _ _⟩

theorem div_recover {a b : ℤ} (hne : a ≠ 0) :
    let g := divisor a b
    0 < a.natAbs/g ∧ g*(a.natAbs/g) = a.natAbs ∧ g*(b.natAbs/g) = b.natAbs ∧
    (a.natAbs/g).Coprime (b.natAbs/g) := by
  have hg := divisor_pos a b
  simp only [divisor, if_neg hne] at *
  have h₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left a.natAbs b.natAbs)
  have h₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right a.natAbs b.natAbs)
  refine ⟨?_,h₁,h₂,Nat.coprime_div_gcd_div_gcd hg⟩
  apply Nat.pos_of_mul_pos_left (a := a.natAbs.gcd b.natAbs)
  rw [h₁]
  omega

theorem key_pair_eq {r s x y m : ℕ} (hr : r < m) (hs : s < m)
    (he : r+m*x = s+m*y) : r = s ∧ x = y := by
  have h := congrArg (· / m) he
  simp only [Nat.add_mul_div_left _ _ (by omega : 0 < m),Nat.div_eq_of_lt hr,
    Nat.div_eq_of_lt hs,zero_add] at h
  subst y
  exact ⟨by omega,rfl⟩

theorem line_unique {a b : ℤ} {x y X Y : ℕ} (ha : a ≠ 0)
    (hy : y/(a.natAbs/divisor a b) = Y/(a.natAbs/divisor a b))
    (h : a*((x : ℤ)-X) + b*((y : ℤ)-Y) = 0) : x = X ∧ y = Y := by
  let g := divisor a b
  let k := a.natAbs/g
  obtain ⟨hk,he,hf,hco⟩ := div_recover (b := b) ha
  have hg := divisor_pos a b
  have hab : a ∣ b*((y : ℤ)-Y) := ⟨-((x : ℤ)-X),by linarith⟩
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_mul] at hab
  have hd : k ∣ ((y : ℤ)-Y).natAbs := by
    apply hco.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [he,← mul_assoc,hf]
    exact hab
  have heq : y = Y := by
    have h₁ := Nat.div_add_mod y k
    rw [show y/k = Y/k from hy] at h₁
    have h₂ := Nat.div_add_mod Y k
    have h₃ := Nat.mod_lt y (show 0 < k from hk)
    have h₄ := Nat.mod_lt Y (show 0 < k from hk)
    by_contra hne
    have := Nat.le_of_dvd (by omega) hd
    omega
  subst Y
  simp [ha] at h
  exact ⟨by omega,rfl⟩

abbrev Key := Bool × Bool × Bool × ℕ × ℕ × ℕ

def lineKey (i : ℕ) (a b : ℤ) (x y : ℕ) : Key :=
  let g := divisor a b
  let k := a.natAbs/g
  (decide (a = 0), decide (a < 0), decide (b < 0), firstKey g i,
    if a = 0 then x else g+64*block g^6*k,
    if a = 0 then y else b.natAbs/g+(k+1)*(y/k))

theorem lineKey_decode {i I x y X Y : ℕ} {a b A B : ℤ}
    (h : b.natAbs ≤ a.natAbs) (H : B.natAbs ≤ A.natAbs)
    (he : lineKey i a b x y = lineKey I A B X Y) :
    a = A ∧ b = B ∧ 2*i/block (divisor a b) = 2*I/block (divisor a b) ∧
      (a*((x : ℤ)-X)+b*((y : ℤ)-Y) = 0 → x = X ∧ y = Y) := by
  simp only [lineKey,Prod.mk.injEq,decide_eq_decide] at he
  obtain ⟨hz,sa,sb,key,h₁,h₂⟩ := he
  obtain ⟨hs,hi⟩ := firstKey_eq key
  by_cases ha : a = 0
  · have hA := hz.mp ha
    simp only [if_pos ha, if_pos hA] at h₁ h₂
    exact ⟨by omega,by omega,hi,fun _ => ⟨h₁,h₂⟩⟩
  have hA : A ≠ 0 := mt hz.mpr ha
  simp only [if_neg ha,if_neg hA] at h₁ h₂
  obtain ⟨_,_,hl⟩ := block_bounds (divisor_pos a b)
  obtain ⟨_,_,hL⟩ := block_bounds (divisor_pos A B)
  rw [← hs] at hL h₁
  obtain ⟨hg,hk⟩ := key_pair_eq hl hL h₁
  have h₃ : b.natAbs/divisor a b ≤ a.natAbs/divisor a b := Nat.div_le_div_right h
  have h₄ : B.natAbs/divisor A B ≤ A.natAbs/divisor A B := Nat.div_le_div_right H
  rw [← hk] at h₂ h₄
  obtain ⟨hj,hy⟩ := key_pair_eq (Nat.lt_succ_of_le h₃) (Nat.lt_succ_of_le h₄) h₂
  obtain ⟨_,ea,eb,_⟩ := div_recover (b := b) ha
  obtain ⟨_,eA,eB,_⟩ := div_recover (b := B) hA
  rw [hk,hg,eA] at ea
  rw [hj,hg,eB] at eb
  exact ⟨by omega,by omega,hi,line_unique ha hy⟩

open Finset

def keySpace (H : ℕ) : Finset Key :=
  univ ×ˢ univ ×ˢ univ ×ˢ range (16*H^2) ×ˢ range (600*H^3) ×ˢ range (20*H^3)

theorem lineKey_mem {H i x y : ℕ} {a b : ℤ} (hH : 1 ≤ H) (hi : i < 3*H^2)
    (hx : x < 4*H^3) (hy : y < 4*H^3) (ha : a.natAbs ≤ 8*H^3) (hb : b.natAbs ≤ a.natAbs) :
    lineKey i a b x y ∈ keySpace H := by
  have hp := Nat.pow_pos (show 0 < H by omega) (n := 3)
  have hg : divisor a b ≤ 8*H^3 := by
    unfold divisor
    split
    · omega
    · exact (Nat.gcd_le_left _ (by omega : 0 < a.natAbs)).trans ha
  obtain ⟨hs,hs₁,_⟩ := block_bounds (divisor_pos a b)
  have hs₂ : block (divisor a b) ≤ 2*H^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
    rw [mul_pow,← pow_mul]
    have := Nat.pow_le_pow_right (show 0 < H by omega) (by decide : 3 ≤ 2*6)
    omega
  simp only [lineKey,keySpace,mem_product,mem_univ,mem_range,true_and]
  constructor
  · unfold firstKey
    linarith only [Nat.mul_div_le (2*i) (block (divisor a b)),hs₂,hi,Nat.zero_le (H^2)]
  by_cases hn : a = 0
  · simp only [if_pos hn]
    omega
  simp only [if_neg hn]
  obtain ⟨hk,he,_,_⟩ := div_recover (b := b) hn
  let k := a.natAbs/divisor a b
  have hk₁ : b.natAbs/divisor a b ≤ k := Nat.div_le_div_right hb
  have hk₂ : k ≤ 8*H^3 := le_trans (Nat.div_le_self _ _) ha
  have hk₃ : block (divisor a b)^6 * k ≤ a.natAbs :=
    (Nat.mul_le_mul_right k hs₁).trans he.le
  have hk₄ : (k+1)*(y/k) ≤ 2*y := by
    have : 1 ≤ k := hk
    linarith only [Nat.mul_div_le y k, Nat.mul_le_mul_right (y/k) this]
  change divisor a b + 64*block (divisor a b)^6*k < _ ∧ b.natAbs/divisor a b+(k+1)*(y/k) < _
  constructor
  · linarith only [hg, hk₃, ha, hp]
  · omega

def box (H : ℕ) : Finset Quad :=
  Ico (2*H^2) (3*H^2) ×ˢ range H ×ˢ Ico (3*H^3) (4*H^3) ×ˢ range (H^3)

def value (p : Quad) : ℕ :=
  let (i,t,v,w) := p
  8*i^3+2*(i-2*t^2)^2+9*(2*v^2+w^2)

theorem mem_box {i t v w H : ℕ} : (i,t,v,w) ∈ box H ↔
    (2*H^2 ≤ i ∧ i < 3*H^2) ∧ t < H ∧ (3*H^3 ≤ v ∧ v < 4*H^3) ∧ w < H^3 := by
  simp [box]

theorem box_card (H : ℕ) : (box H).card = H^9 := by
  simp only [box,card_product,card_range,Nat.card_Ico]
  rw [show 3*H^2-2*H^2 = H^2 by omega,show 4*H^3-3*H^3 = H^3 by omega]
  ring

theorem value_bounds {H : ℕ} {p : Quad} (h : p ∈ box H) :
    H^6 ≤ value p ∧ value p < 600*H^6 := by
  obtain ⟨i,t,v,w⟩ := p
  obtain ⟨⟨hi,hi'⟩,_,⟨hv,hv'⟩,hw⟩ := mem_box.mp h
  simp only [value]
  have h₀ : 0 < H := by by_contra! hc; simp [show H = 0 by omega] at hi'
  have hd : i-2*t^2 ≤ 3*H^2 := by omega
  constructor
  · linarith only [Nat.pow_le_pow_left hi 3,Nat.zero_le ((i-2*t^2)^2),Nat.zero_le (v^2),
      Nat.zero_le (w^2),Nat.zero_le (H^6)]
  · linarith only [Nat.pow_le_pow_left hi'.le 3,Nat.pow_le_pow_left hd 2,
      Nat.pow_le_pow_left hv'.le 2,Nat.pow_le_pow_left hw.le 2,
      Nat.pow_le_pow_right h₀ (by decide : 4 ≤ 6),Nat.pow_pos h₀ (n := 6)]

theorem value_int {H : ℕ} {i t v w : ℕ} (h : (i,t,v,w) ∈ box H) :
    (value (i,t,v,w) : ℤ) = cubicShift t i + 9*(2*(v : ℤ)^2+(w : ℤ)^2) := by
  obtain ⟨⟨hi,_⟩,ht,_⟩ := mem_box.mp h
  have hd : 2*t^2 ≤ i := by nlinarith
  simp [value,cubicShift,Nat.cast_sub hd]

abbrev Pair := Quad × Quad

def collisions (H : ℕ) : Finset Pair :=
  ((box H) ×ˢ (box H)).filter fun c => value c.1 = value c.2

def da (c : Pair) : ℤ := 2*((c.1.2.2.1 : ℤ) - c.2.2.2.1)
def db (c : Pair) : ℤ := (c.1.2.2.2 : ℤ) - c.2.2.2.2
def swapFlag (c : Pair) : Bool := decide ((da c).natAbs < (db c).natAbs)
def pairDiv (c : Pair) : ℕ :=
  if swapFlag c then divisor (db c) (da c) else divisor (da c) (db c)

def pairKey (c : Pair) : Key :=
  if swapFlag c then lineKey c.1.1 (db c) (da c) c.1.2.2.2 c.1.2.2.1
  else lineKey c.1.1 (da c) (db c) c.1.2.2.1 c.1.2.2.2

abbrev Record := ℕ × ℕ × ℕ × Bool × Key

def record (c : Pair) : Record := (c.1.2.1,c.2.1,c.2.2.1,swapFlag c,pairKey c)

def records (H : ℕ) : Finset Record :=
  range H ×ˢ range (3*H^2) ×ˢ range H ×ˢ univ ×ˢ keySpace H

theorem record_count (H : ℕ) : (records H).card = 9216000*H^12 := by
  simp [records,keySpace]
  ring

theorem record_mem {H : ℕ} {c : Pair} (hc : c ∈ collisions H) : record c ∈ records H := by
  have hb : (da c).natAbs ≤ 8*H^3 ∧ (db c).natAbs ≤ 8*H^3 ∧
      c.1.1 < 3*H^2 ∧ c.1.2.2.1 < 4*H^3 ∧ c.1.2.2.2 < 4*H^3 ∧ 1 ≤ H := by
    obtain ⟨⟨i,t,v,w⟩,I,T,V,W⟩ := c
    simp only [collisions,mem_filter,mem_product,mem_box,da,db] at *
    omega
  obtain ⟨ha,hb,hi,hv,hw,hH⟩ := hb
  simp only [record,records,mem_product,mem_range,mem_univ,true_and]
  refine ⟨?_,?_,?_,?_⟩
  · exact ((mem_product.mp (mem_filter.mp hc).1).1 |> mem_product.mp).2 |> mem_product.mp |>.1 |> mem_range.mp
  · exact (mem_Ico.mp (mem_product.mp (mem_product.mp (mem_filter.mp hc).1).2).1).2
  · exact mem_range.mp (mem_product.mp (mem_product.mp (mem_product.mp (mem_filter.mp hc).1).2).2).1
  · unfold pairKey
    split
    next h => exact lineKey_mem hH hi hw hv hb (of_decide_eq_true h).le
    next h =>
      have hle : (db c).natAbs ≤ (da c).natAbs := le_of_not_gt (fun hl => h (decide_eq_true hl))
      exact lineKey_mem hH hi hv hw ha hle

theorem collision_eq {H : ℕ} {c : Pair} (hc : c ∈ collisions H) :
    cubicShift c.1.2.1 c.1.1 - cubicShift c.2.2.1 c.2.1 =
      -9*(da c*((c.1.2.2.1 : ℤ)+c.2.2.2.1) + db c*((c.1.2.2.2 : ℤ)+c.2.2.2.2)) := by
  obtain ⟨⟨i,t,v,w⟩,I,T,V,W⟩ := c
  simp only [collisions,mem_filter,mem_product] at hc
  obtain ⟨⟨h₁,h₂⟩,he⟩ := hc
  have h := congrArg (Nat.cast : ℕ → ℤ) he
  rw [value_int h₁,value_int h₂] at h
  simp only [da,db]
  linear_combination h

theorem collision_dvd {H : ℕ} {c : Pair} (hc : c ∈ collisions H) :
    (pairDiv c : ℤ) ∣ cubicShift c.1.2.1 c.1.1 - cubicShift c.2.2.1 c.2.1 := by
  rw [collision_eq hc]
  apply dvd_mul_of_dvd_right
  unfold pairDiv
  split
  · obtain ⟨h,h'⟩ := divisor_dvd (db c) (da c)
    exact dvd_add (dvd_mul_of_dvd_left h' _) (dvd_mul_of_dvd_left h _)
  · obtain ⟨h,h'⟩ := divisor_dvd (da c) (db c)
    exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left h' _)

theorem match_line {c d : Pair} (hs : swapFlag c = swapFlag d) (he : pairKey c = pairKey d) :
    da c = da d ∧ db c = db d ∧
    2*c.1.1/block (pairDiv c) = 2*d.1.1/block (pairDiv c) ∧
    (da c*((c.1.2.2.1 : ℤ)-d.1.2.2.1)+db c*((c.1.2.2.2 : ℤ)-d.1.2.2.2) = 0 →
      c.1.2.2.1 = d.1.2.2.1 ∧ c.1.2.2.2 = d.1.2.2.2) := by
  by_cases h : swapFlag c = true
  · have h' := hs.symm.trans h
    simp only [pairKey,pairDiv,if_pos h,if_pos h'] at he ⊢
    have hc : (da c).natAbs < (db c).natAbs := of_decide_eq_true h
    have hd : (da d).natAbs < (db d).natAbs := of_decide_eq_true h'
    obtain ⟨hb,ha,hi,hxy⟩ := lineKey_decode hc.le hd.le he
    exact ⟨ha,hb,hi,fun hx => (hxy ((add_comm _ _).trans hx)).symm⟩
  · have h' : swapFlag d ≠ true := hs ▸ h
    simp only [pairKey,pairDiv,if_neg h,if_neg h'] at he ⊢
    have hc : (db c).natAbs ≤ (da c).natAbs := le_of_not_gt (fun hl => h (decide_eq_true hl))
    have hd : (db d).natAbs ≤ (da d).natAbs := le_of_not_gt (fun hl => h' (decide_eq_true hl))
    exact lineKey_decode hc hd he

theorem match_record {H : ℕ} {c d : Pair} (hc : c ∈ collisions H)
    (hd : d ∈ collisions H) (hr : record c = record d) :
    (pairDiv c : ℤ) ∣ cubicShift c.1.2.1 d.1.1 - cubicShift c.2.2.1 c.2.1 ∧
    2*d.1.1/block (pairDiv c) = 2*c.1.1/block (pairDiv c) ∧
    (c.1.1 = d.1.1 → c = d) := by
  simp only [record,Prod.mk.injEq] at hr
  obtain ⟨ht,hI,hT,hs,he⟩ := hr
  obtain ⟨ha,hb,hi,hxy⟩ := match_line hs he
  have hg : pairDiv c = pairDiv d := by unfold pairDiv; rw [hs,ha,hb]
  refine ⟨by rw [hg,ht,hI,hT]; exact collision_dvd hd,hi.symm,?_⟩
  intro hci
  have eq := collision_eq hc
  rw [ht,hI,hT,hci] at eq
  have eq' := collision_eq hd
  rw [← ha,← hb] at eq'
  obtain ⟨hv,hw⟩ := hxy (by
    have va : (c.1.2.2.1 : ℤ)-c.2.2.2.1 = (d.1.2.2.1 : ℤ)-d.2.2.2.1 := by
      unfold da at ha; omega
    have vb : (c.1.2.2.2 : ℤ)-c.2.2.2.2 = (d.1.2.2.2 : ℤ)-d.2.2.2.2 := hb
    apply mul_left_cancel₀ (by norm_num : (18 : ℤ) ≠ 0)
    linear_combination eq - eq' + 9*da c*va + 9*db c*vb)
  simp only [da,db] at ha hb
  exact Prod.ext (Prod.ext hci (Prod.ext ht (Prod.ext hv hw)))
    (Prod.ext hI (Prod.ext hT (Prod.ext (by omega) (by omega))))

open scoped Classical

theorem few_collisions (H : ℕ) (r : Record) :
    ((collisions H).filter (fun c => record c = r)).card ≤ 3 := by
  by_contra! h
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,ac,ad,bc,bd,cd⟩ := three_lt_card_iff.mp h
  rw [mem_filter] at ha hb hc hd
  have ma : a ∈ collisions H := ha.1
  have mb : b ∈ collisions H := hb.1
  have mc : c ∈ collisions H := hc.1
  have md : d ∈ collisions H := hd.1
  obtain ⟨fb,eb,ib⟩ := match_record ma mb (ha.2.trans hb.2.symm)
  obtain ⟨fc,ec,ic⟩ := match_record ma mc (ha.2.trans hc.2.symm)
  obtain ⟨fd,ed,id'⟩ := match_record ma md (ha.2.trans hd.2.symm)
  have hg : 0 < pairDiv a := by unfold pairDiv; split <;> apply divisor_pos
  obtain ⟨hs,hl,_⟩ := block_bounds hg
  exact no_four hs hl (collision_dvd ma) fb fc fd eb ec ed (mt ib ab) (mt ic ac) (mt id' ad)
    (mt (match_record mb mc (hb.2.trans hc.2.symm)).2.2 bc)
    (mt (match_record mb md (hb.2.trans hd.2.symm)).2.2 bd)
    (mt (match_record mc md (hc.2.trans hd.2.symm)).2.2 cd)

theorem collision_bound (H : ℕ) : (collisions H).card ≤ 27648000*H^12 := by
  have h : Set.MapsTo record (collisions H) (records H) := fun _ h => record_mem h
  rw [card_eq_sum_card_fiberwise h]
  calc
    _ ≤ ∑ _ ∈ records H, 3 := sum_le_sum fun r _ => few_collisions H r
    _ = _ := by rw [sum_const,smul_eq_mul,record_count]; ring

def freq (H n : ℕ) := ((box H).filter fun p => value p = n).card

def window (H : ℕ) := Ico (H^6) (600*H^6)

theorem total_freq (H : ℕ) : ∑ n ∈ window H, freq H n = H^9 := by
  have h : Set.MapsTo value (box H) (window H) := fun _ hp => mem_Ico.mpr (value_bounds hp)
  exact (card_eq_sum_card_fiberwise h).symm.trans (box_card H)

theorem sum_sq_freq (H : ℕ) : ∑ n ∈ window H, (freq H n)^2 ≤ 27648000*H^12 := by
  have h : Set.MapsTo (fun c : Pair => value c.1) (collisions H) (window H) := by
    intro c hc
    exact mem_Ico.mpr (value_bounds (mem_product.mp (mem_filter.mp hc).1).1)
  apply le_trans _ (collision_bound H)
  rw [card_eq_sum_card_fiberwise h]
  apply sum_le_sum
  intro n _
  rw [freq,sq,← card_product]
  apply card_le_card
  intro c hc
  simp only [mem_product,mem_filter] at hc
  simp only [collisions,mem_filter,mem_product]
  exact ⟨⟨⟨hc.1.1,hc.2.1⟩,hc.1.2.trans hc.2.2.symm⟩,hc.1.2⟩

def realize (p : Quad) : Quad :=
  let (i,t,v,w) := p
  (2*i,3*v-(i-2*t^2),3*v+(i-2*t^2),3*w)

theorem parameter_bounds {H i t v w : ℕ} (h : (i,t,v,w) ∈ box H) :
    2*t^2 ≤ i ∧ i ≤ 3*v := by
  obtain ⟨⟨hi,hi'⟩,ht,⟨hv,hv'⟩,_⟩ := mem_box.mp h
  have := Nat.pow_le_pow_right (show 0 < H by omega) (by decide : 2 ≤ 3)
  constructor
  · nlinarith
  · omega

theorem realize_mem {H : ℕ} {p : Quad} (h : p ∈ box H) : realize p ∈ reps (value p) := by
  obtain ⟨i,t,v,w⟩ := p
  obtain ⟨ht,hv⟩ := parameter_bounds h
  have hv' : i-2*t^2 ≤ 3*v := by omega
  simp only [reps,Set.mem_ofPred_eq,realize,value,P]
  refine ⟨by omega,⟨(2*t : ℤ),?_⟩,?_⟩
  · push_cast [ht,hv']
    ring
  · zify [ht,hv']
    ring

theorem realize_inj {H : ℕ} : Set.InjOn realize (box H) := by
  rintro ⟨i,t,v,w⟩ h ⟨I,T,V,W⟩ h' he
  obtain ⟨ht,hv⟩ := parameter_bounds h
  obtain ⟨hT,hV⟩ := parameter_bounds h'
  simp only [realize,Prod.mk.injEq] at he ⊢
  have htT : t^2 = T^2 := by omega
  have : t = T := by nlinarith
  omega

theorem freq_le_a (H n : ℕ) : freq H n ≤ a n := by
  let s := (box H).filter fun p => value p = n
  have hinj : Set.InjOn realize s := fun _ h _ h' =>
    realize_inj (H := H) (mem_filter.mp h).1 (mem_filter.mp h').1
  change s.card ≤ (reps n).ncard
  rw [← card_image_iff.mpr hinj,← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (finite_reps n)
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  obtain ⟨hq,eq⟩ := mem_filter.mp hq
  exact eq ▸ realize_mem hq

theorem many_values (H : ℕ) (hH : 1 ≤ H) :
    H^6 ≤ 110592000 * ((window H).filter fun n => H^3 ≤ 1200*a n).card := by
  let S := (window H).filter fun n => H^3 ≤ 1200*a n
  let R := (window H).filter fun n => ¬ H^3 ≤ 1200*a n
  have hsmall : 1200*(∑ n ∈ R, freq H n) ≤ 600*H^9 := by
    have hr : R.card ≤ 600*H^6 := by
      apply le_trans (card_le_card (filter_subset _ _))
      rw [window,Nat.card_Ico]
      omega
    rw [mul_sum]
    calc
      _ ≤ ∑ _ ∈ R, H^3 := by
        apply sum_le_sum
        intro n hn
        have := (mem_filter.mp hn).2
        have := freq_le_a H n
        omega
      _ = R.card*H^3 := by simp
      _ ≤ 600*H^6*H^3 := Nat.mul_le_mul_right _ hr
      _ = _ := by ring
  have htotal : (∑ n ∈ S, freq H n) + ∑ n ∈ R, freq H n = H^9 :=
    (sum_filter_add_sum_filter_not _ _ _).trans (total_freq H)
  have hlarge : H^9 ≤ 2*(∑ n ∈ S, freq H n) := by omega
  have hcs : (∑ n ∈ S, freq H n)^2 ≤ S.card * ∑ n ∈ S, (freq H n)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => 1) (freq H)
  have hsq : (∑ n ∈ S, (freq H n)^2) ≤ 27648000*H^12 := by
    apply le_trans _ (sum_sq_freq H)
    exact sum_le_sum_of_subset (filter_subset _ _)
  change H^6 ≤ 110592000*S.card
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0 < H by omega) (n := 12))
  calc
    _ = (H^9)^2 := by ring
    _ ≤ (2*(∑ n ∈ S, freq H n))^2 := Nat.pow_le_pow_left hlarge 2
    _ = 4*(∑ n ∈ S, freq H n)^2 := by ring
    _ ≤ 4*(S.card * (27648000*H^12)) :=
      Nat.mul_le_mul_left _ (hcs.trans (Nat.mul_le_mul_left _ hsq))
    _ = _ := by ring

theorem many_two (H : ℕ) (hH : 11 ≤ H) :
    H^6 ≤ 110592000 * ((Ico (H^6) (600*H^6)).filter fun n => 1 < a n).card := by
  refine (many_values H (by omega)).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro n hn
  obtain ⟨hw,hm⟩ := mem_filter.mp hn
  have := Nat.pow_le_pow_left hH 3
  exact mem_filter.mpr ⟨hw,by omega⟩

open Finset ArithmeticFunction

def chi : ArithmeticFunction ℤ := ⟨fun n : ℕ => ZMod.χ₈' n, by simp⟩

theorem chi_value (n : ℕ) :
    chi n = if n % 2 = 0 then 0 else if n % 8 = 1 ∨ n % 8 = 3 then 1 else -1 :=
  ZMod.χ₈'_nat_eq_if_mod_eight n

theorem chi_mul (a b : ℕ) : chi (a*b) = chi a * chi b := by
  change ZMod.χ₈' (((a*b : ℕ) : ZMod 8)) = ZMod.χ₈' (a : ZMod 8) * ZMod.χ₈' (b : ZMod 8)
  rw [Nat.cast_mul,map_mul]

theorem chi_pow (a b : ℕ) : chi (a^b) = (chi a)^b := by
  change ZMod.χ₈' (((a^b : ℕ) : ZMod 8)) = (ZMod.χ₈' (a : ZMod 8))^b
  rw [Nat.cast_pow,map_pow]

def score (m : ℕ) := ∑ d ∈ m.divisors, chi d

theorem score_mul {a b : ℕ} (h : a.Coprime b) : score (a*b) = score a * score b := by
  have hc : chi.IsMultiplicative := ⟨rfl, fun {m n} _ => chi_mul m n⟩
  have hm := hc.mul (isMultiplicative_zeta.natCast (R := ℤ))
  simpa only [score,coe_mul_zeta_apply] using hm.map_mul_of_coprime h

theorem score_inert {p : ℕ} (hp : p.Prime) (hv : chi p = -1) (n : ℕ) :
    score (p^n) = if Even n then 1 else 0 := by
  rw [score,Nat.sum_divisors_prime_pow hp]
  simp_rw [chi_pow,hv]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,pow_succ]
    simp only [Nat.even_add_one]
    by_cases he : Even n
    · simp [he,he.neg_one_pow]
    · have ho : Odd n := Nat.not_even_iff_odd.mp he
      simp [he,ho.neg_one_pow]

theorem normRep_pow {m : ℕ} (hm : normRep m) (n : ℕ) : normRep (m^n) := by
  induction n with
  | zero => exact ⟨1,0,by simp⟩
  | succ n ih => rw [pow_succ]; exact normRep_mul ih hm

theorem score_spec (m : ℕ) : 0 ≤ score m ∧ (score m ≠ 0 → normRep m) := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => simp [score]
  | coprime a b _ _ h ia ib =>
    rw [score_mul h]
    exact ⟨mul_nonneg ia.1 ib.1, fun hn => normRep_mul
      (ia.2 (left_ne_zero_of_mul hn)) (ib.2 (right_ne_zero_of_mul hn))⟩
  | prime_pow p n hp =>
    by_cases h : chi p = -1
    · rw [score_inert hp h n]
      split
      next he =>
        obtain ⟨j,rfl⟩ := he
        refine ⟨by decide,fun _ => ⟨p^j,0,?_⟩⟩
        simp [pow_add,sq]
      · simp
    · have h₁ : 0 ≤ chi p := by rw [chi_value] at h ⊢; split_ifs at * <;> omega
      constructor
      · rw [score,Nat.sum_divisors_prime_pow hp]
        exact sum_nonneg fun i _ => by rw [chi_pow]; exact pow_nonneg h₁ _
      · intro _
        apply normRep_pow
        by_cases he : p = 2
        · subst p; exact ⟨0,1,by decide⟩
        · apply normRep_prime hp
          have hodd := hp.mod_two_eq_one_iff_ne_two.mpr he
          rw [chi_value] at h
          unfold split8
          split_ifs at h <;> first | assumption | omega

theorem chi_split {m : ℕ} (h : split8 m) : chi m = 1 := by
  unfold split8 at h
  rw [chi_value,if_neg (by omega),if_pos h]

theorem chi_complement {m d : ℕ} (h : split8 m) (hd : d ∣ m) :
    chi (m/d) = chi d := by
  have he : chi (m/d) * chi d = 1 := by rw [← chi_mul,Nat.div_mul_cancel hd,chi_split h]
  rw [chi_value d] at he ⊢
  split_ifs at * <;> omega

def partialScore (m Y : ℕ) : ℤ := ∑ d ∈ m.divisors with d ≤ Y, chi d

theorem score_hyperbola {m : ℕ} (h : split8 m) (Y : ℕ) :
    score m = partialScore m Y + partialScore m (m/(Y+1)) := by
  unfold score partialScore
  rw [← sum_filter_add_sum_filter_not m.divisors (· ≤ Y) chi]
  congr 1
  rw [sum_filter,sum_filter,← Nat.sum_div_divisors m
    (fun d => if d ≤ m/(Y+1) then chi d else 0)]
  refine sum_congr rfl ?_
  intro d hd
  obtain ⟨hd,hm⟩ := Nat.mem_divisors.mp hd
  have he : m/d ≤ m/(Y+1) ↔ ¬ d ≤ Y := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have hp : 0 < m/d := Nat.div_pos (Nat.le_of_dvd (by omega) hd)
      (Nat.pos_of_dvd_of_pos hd (by omega))
    rw [show m/d * (Y+1) ≤ m ↔ m/d * (Y+1) ≤ m/d * d by rw [Nat.div_mul_cancel hd],
      Nat.mul_le_mul_left_iff hp]
    omega
  simp only [he,chi_complement h hd]

theorem score_zero_of_few {n t d m : ℕ} (hn : a n ≤ 1)
    (he : 2*n = shift t d + 9*m) (hm : 3*d^2 ≤ 2*m)
    (ho : m % 2 = 1) : score m = 0 := by
  by_contra h
  exact hn.not_gt (two_of_nine (x := t^2+d) ⟨t,rfl⟩ he hm ho ((score_spec m).2 h))

theorem initial_shift_bounded (n : ℕ) :
    ∃ t b : ℕ, (t = 0 ∨ t = 2) ∧ b < 216 ∧
      ∀ d : ℕ, d ≡ b [MOD 216] → shift t d ≤ 2*n →
        ∃ m, 2*n = shift t d + 9*m ∧ split8 m ∧ m % 3 ≠ 0 := by
  obtain ⟨t,d₀,ht,h⟩ := initial_shift n
  refine ⟨t,d₀ % 216,ht,by omega,?_⟩
  intro d hd he
  have hmod := shift_mod t (show d ≡ d₀ [MOD 216] from hd.trans (Nat.mod_mod _ _))
  unfold Nat.ModEq at hmod
  exact reduced_residue he (by omega)

def residual (n t d : ℕ) := (2*n-shift t d)/9

theorem score_family {n K : ℕ} (hn : a n ≤ 1) (hK : threshold (K+1) ≤ n) :
    ∃ t b : ℕ, (t = 0 ∨ t = 2) ∧ b < 216 ∧ ∀ k ≤ K,
      let d := b + 216*k
      let m := residual n t d
      2*n = shift t d + 9*m ∧ split8 m ∧ m % 3 ≠ 0 ∧ score m = 0 := by
  obtain ⟨t,b,ht,hb,h⟩ := initial_shift_bounded n
  refine ⟨t,b,ht,hb,?_⟩
  intro k hk d m
  have hd : d < 216*(K+1) := by dsimp [d]; omega
  have hx : t^2+d ≤ 216*(K+1)+4 := by rcases ht with rfl|rfl <;> omega
  have he : 2*shift t d + 27*d^2 ≤ 4*n := by
    unfold threshold at hK
    unfold shift
    have := Nat.pow_le_pow_left hx 3
    have := Nat.pow_le_pow_left (show d ≤ 216*(K+1)+4 by omega) 2
    omega
  have hdb : d ≡ b [MOD 216] := by simp [d,Nat.ModEq,Nat.add_mod]
  obtain ⟨m',hm,hs,h₃⟩ := h d hdb (by omega)
  have e : m = m' := by dsimp [m,residual]; omega
  rw [e]
  refine ⟨hm,hs,h₃,score_zero_of_few hn hm (by omega) ?_⟩
  unfold split8 at hs
  omega

def hits (B : ℕ → Finset ℕ) (X S : Finset ℕ) :=
  X.filter fun x => ∀ p ∈ S, x ∈ B p

def misses (B : ℕ → Finset ℕ) (X S : Finset ℕ) :=
  X.filter fun x => ∀ p ∈ S, x ∉ B p

variable {B : ℕ → Finset ℕ} {X S U T : Finset ℕ} {ρ : ℕ → ℝ}

@[simp] theorem hits_empty (B : ℕ → Finset ℕ) (X : Finset ℕ) : hits B X ∅ = X := by
  simp [hits]

@[simp] theorem misses_empty (B : ℕ → Finset ℕ) (X : Finset ℕ) : misses B X ∅ = X := by
  simp [misses]

theorem hits_hits : hits B (hits B X U) S = hits B X (U ∪ S) := by
  ext; simp [hits]; grind

theorem misses_union : misses B X (U ∪ S) = misses B (misses B X U) S := by
  ext; simp [misses]; grind

theorem hits_misses : hits B (misses B X U) S = misses B (hits B X S) U := by
  ext; simp [hits,misses]; tauto

theorem hits_inter (p : ℕ) : hits B (X ∩ B p) S = hits B X (insert p S) := by
  ext; simp [hits,and_assoc]

theorem misses_insert (p : ℕ) :
    ((misses B X (insert p S)).card : ℝ) =
      (misses B X S).card - ((misses B (X ∩ B p) S).card : ℝ) := by
  have h₁ : misses B X (insert p S) = (misses B X S).filter (· ∉ B p) := by
    ext; simp [misses]; tauto
  have h₂ : misses B (X ∩ B p) S = (misses B X S).filter (· ∈ B p) := by
    ext; simp [misses]; tauto
  rw [h₁,h₂,eq_sub_iff_add_eq,add_comm,← Nat.cast_add,card_filter_add_card_filter_not]
  
def approx_indep (B : ℕ → Finset ℕ) (X S : Finset ℕ) (ρ : ℕ → ℝ) (M δ : ℝ) (r : ℕ) : Prop :=
  ∀ U ⊆ S, U.card ≤ r →
    |((hits B X U).card : ℝ) - M*∏ p ∈ U, ρ p| ≤ M*(∏ p ∈ U, ρ p)*δ

theorem approx_inter {p : ℕ} {M δ : ℝ} {r : ℕ} (hp : p ∉ S)
    (h : approx_indep B X (insert p S) ρ M δ (r+1)) :
    approx_indep B (X ∩ B p) S ρ (M*ρ p) δ r := by
  intro U hu hcard
  have hpu : p ∉ U := fun hm => hp (hu hm)
  have h₁ := h (insert p U) (insert_subset_insert p hu) (by rw [card_insert_of_notMem hpu]; omega)
  rw [hits_inter]
  simpa only [prod_insert hpu,mul_assoc] using h₁

theorem approx_zero {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hρ : ∀ p ∈ S, 0 ≤ ρ p ∧ ρ p ≤ 1)
    (h : approx_indep B X S ρ M δ 0) :
    |((misses B X S).card : ℝ) - M*∏ p ∈ S, (1-ρ p)| ≤
      M*(δ + 2*(1/4 : ℝ)^0)*∏ p ∈ S, (1+4*ρ p) := by
  have h₀ := h ∅ (empty_subset _) (by simp)
  simp only [hits_empty,prod_empty,mul_one] at h₀
  have h₁ : 0 ≤ ∏ p ∈ S, (1-ρ p) :=
    prod_nonneg fun p hp => sub_nonneg.mpr (hρ p hp).2
  have h₂ : (∏ p ∈ S, (1-ρ p)) ≤ (1 : ℝ) :=
    prod_le_one (fun p hp => sub_nonneg.mpr (hρ p hp).2) (fun p hp => sub_le_self _ (hρ p hp).1)
  have h₃ : (1 : ℝ) ≤ ∏ p ∈ S, (1+4*ρ p) :=
    one_le_prod (fun p hp => by linarith [(hρ p hp).1])
  have h₄ : ((misses B X S).card : ℝ) ≤ X.card :=
    by exact_mod_cast card_le_card (filter_subset _ _)
  rw [pow_zero,mul_one]
  apply le_trans _ (le_mul_of_one_le_right (by positivity) h₃)
  rw [abs_le]
  constructor <;> nlinarith [(abs_le.mp h₀).2,
    (show (0 : ℝ) ≤ (misses B X S).card by positivity)]

theorem truncated_sieve {M δ : ℝ} {r : ℕ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hρ : ∀ p ∈ S, 0 ≤ ρ p ∧ ρ p ≤ 1)
    (h : approx_indep B X S ρ M δ r) :
    |((misses B X S).card : ℝ) - M*∏ p ∈ S, (1-ρ p)| ≤
      M*(δ + 2*(1/4 : ℝ)^r)*∏ p ∈ S, (1+4*ρ p) := by
  induction S using Finset.induction_on generalizing X M r with
  | empty =>
    have h₀ := h ∅ (empty_subset _) (by simp)
    simp only [misses_empty,hits_empty,prod_empty,mul_one] at *
    exact h₀.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hM)
  | @insert p S hp ih =>
    cases r with
    | zero => exact approx_zero hM hδ hρ h
    | succ r =>
      have hr := (hρ p (mem_insert_self _ _)).1
      have hρ' : ∀ q ∈ S, 0 ≤ ρ q ∧ ρ q ≤ 1 :=
        fun q hq => hρ q (mem_insert_of_mem hq)
      have h₁ := ih (X := X) (r := r+1) hM hρ'
        (fun U hu => h U (hu.trans (subset_insert _ _)))
      have h₂ := ih (mul_nonneg hM hr) hρ' (approx_inter hp h)
      rw [misses_insert,prod_insert hp,prod_insert hp]
      rw [show ((misses B X S).card : ℝ) - (misses B (X ∩ B p) S).card -
          M*((1-ρ p)*∏ q ∈ S, (1-ρ q)) =
          ((misses B X S).card-M*∏ q ∈ S, (1-ρ q)) -
          ((misses B (X ∩ B p) S).card-M*ρ p*∏ q ∈ S, (1-ρ q)) by ring]
      apply (abs_sub _ _).trans
      apply (add_le_add h₁ h₂).trans
      rw [pow_succ]
      have he : 0 ≤ ∏ q ∈ S, (1+4*ρ q) :=
        prod_nonneg fun q hq => by linarith [(hρ' q hq).1]
      linarith only [show 0 ≤ M*ρ p*δ*(∏ q ∈ S, (1+4*ρ q)) by positivity]

theorem prime_weight_product (P : ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, p^(P/p)) ∣ P.factorial := by
  have hd (p : ℕ) (hp : p ∈ S) : p^(P/p) ∣ P.factorial := by
    rw [(hs p hp).pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _),
      Nat.factorization_factorial (hs p hp) (show Nat.log p P < Nat.log p P + 2 by omega)]
    simpa using single_le_sum (f := fun i => P/p^i) (fun i _ => Nat.zero_le _)
      (show 1 ∈ Ico 1 (Nat.log p P + 2) by simp)
  have h : (∏ p ∈ S, ((p^(P/p) : ℕ) : ℤ)) ∣ (P.factorial : ℤ) := by
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj hne
      exact ((((Nat.coprime_primes (hs i hi) (hs j hj)).mpr hne).pow_left _).pow_right _).isCoprime
    · intro i hi
      exact_mod_cast hd i hi
  exact_mod_cast h

theorem prime_weight_log {P : ℕ} (hs : ∀ p ∈ S, Nat.Prime p) :
    (∑ p ∈ S, ((P/p : ℕ) : ℝ) * Real.log p) ≤ P*Real.log P := by
  have hh : (∏ p ∈ S, p^(P/p)) ≤ P^P :=
    (Nat.le_of_dvd (Nat.factorial_pos _) (prime_weight_product P hs)).trans (Nat.factorial_le_pow _)
  have hp (p : ℕ) (h : p ∈ S) : 0 < (p : ℝ)^(P/p) := by
    have := (hs p h).pos
    positivity
  have h := Real.log_le_log (prod_pos hp)
    (by exact_mod_cast hh : (∏ p ∈ S, (p : ℝ)^(P/p)) ≤ (P : ℝ)^P)
  rw [Real.log_prod (fun p h => (hp p h).ne'),Real.log_pow] at h
  simpa only [Real.log_pow] using h

theorem prime_mass {P : ℕ} (hP : 2 ≤ P)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ P.sqrt < p ∧ p ≤ P)
    (hr : ∀ p ∈ S, ρ p ≤ 3/(p : ℝ)) : ∑ p ∈ S, ρ p ≤ 12 := by
  have h₀ : 1 < (P : ℝ) := by exact_mod_cast (show 1 < P by omega)
  have hpos := Real.log_pos h₀
  have hP₀ : 0 < (P : ℝ) := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < (P : ℝ)*Real.log P by positivity)
  rw [sum_mul]
  have hlog := prime_weight_log (P := P) (S := S) (fun p hp => (hs p hp).1)
  apply le_trans _ (mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 12))
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hpr,hl,hu⟩ := hs p hp
  have hpp : (0 : ℝ) < p := by exact_mod_cast hpr.pos
  have h₁ : Real.log P ≤ 2 * Real.log p := by
    have hle : (P : ℝ) ≤ (p : ℝ)^2 := by exact_mod_cast (show P ≤ p^2 by rw [sq]; exact (Nat.sqrt_lt.mp hl).le)
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log hP₀ hle
  have h₂ : (P : ℝ) ≤ 2 * ((P/p : ℕ) : ℝ) * p := by
    have hdiv : 1 ≤ P/p := Nat.div_pos hu hpr.pos
    have hmod := Nat.mod_lt P hpr.pos
    have hd := Nat.div_add_mod P p
    exact_mod_cast (show P ≤ 2*(P/p)*p by nlinarith [Nat.mul_le_mul_right p hdiv])
  calc
    _ ≤ (3/(p : ℝ))*(P*Real.log P) := by gcongr; exact hr p hp
    _ ≤ (3/(p : ℝ))*(2*((P/p : ℕ) : ℝ)*p*(2*Real.log p)) := by gcongr
    _ = _ := by field_simp; ring

theorem sieve_weight (hρ : ∀ p ∈ S, 0 ≤ ρ p ∧ ρ p ≤ 3/5)
    (hm : ∑ p ∈ S, ρ p ≤ 12) :
    (∏ p ∈ S, (1+4*ρ p)) ≤ 2^156 * ∏ p ∈ S, (1-ρ p) := by
  have h₀ : 0 ≤ ∏ p ∈ S, (1-ρ p) := prod_nonneg fun p hp => by linarith [(hρ p hp).2]
  have h₁ (p : ℕ) (hp : p ∈ S) :
      1+4*ρ p ≤ Real.exp (13/2*ρ p) * (1-ρ p) := by
    obtain ⟨h,h'⟩ := hρ p hp
    have hh : 1 ≤ (1+5/2*ρ p)*(1-ρ p) := by nlinarith
    calc
      _ ≤ (1+4*ρ p)*((1+5/2*ρ p)*(1-ρ p)) := le_mul_of_one_le_right (by positivity) hh
      _ = (4*ρ p+1)*(5/2*ρ p+1)*(1-ρ p) := by ring
      _ ≤ Real.exp (4*ρ p)*Real.exp (5/2*ρ p)*(1-ρ p) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact mul_le_mul (Real.add_one_le_exp _) (Real.add_one_le_exp _) (by positivity) (by positivity)
      _ = _ := by rw [← Real.exp_add]; ring_nf
  apply (prod_le_prod (fun p hp => by linarith [(hρ p hp).1]) h₁).trans
  rw [prod_mul_distrib,← Real.exp_sum,← mul_sum]
  apply mul_le_mul_of_nonneg_right _ h₀
  calc
    _ ≤ Real.exp (78*1) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 1 ^ 78 := by simp [← Real.exp_nat_mul]
    _ ≤ ((2:ℝ)^2)^78 := by gcongr; linarith [Real.exp_one_lt_three]
    _ = 2^156 := by rw [← pow_mul]

theorem sieve_cost {r : ℕ} (hr : 400 ≤ r) :
    ((1/2:ℝ)^(r+200) + 2*(1/4:ℝ)^r)*2^156 ≤ (1/2:ℝ)^r := by
  rw [pow_add,show (1/4:ℝ)=(1/2:ℝ)^2 by norm_num,← pow_mul,two_mul r,pow_add]
  have hh : (1/2:ℝ)^r ≤ (1/2:ℝ)^200 := by
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (1/2:ℝ)^r)
  linarith only [h,show 0 ≤ (1/2:ℝ)^r by positivity]

def sieve_model (B : ℕ → Finset ℕ) (X S : Finset ℕ) (ρ : ℕ → ℝ)
    (M : ℝ) (P r : ℕ) : Prop :=
  ∀ U ⊆ S, |((hits B X U).card : ℝ) - M*∏ p ∈ U, ρ p| * (P:ℝ)^(4*r) ≤
    M*(∏ p ∈ U, ρ p)*∏ p ∈ U, (p : ℝ)

theorem sieve_model.restrict {M : ℝ} {P r : ℕ} (h : sieve_model B X S ρ M P r)
    (hP : 2 ≤ P) (hr : 400 ≤ r) (hpr : ∀ p ∈ S, Nat.Prime p ∧ p ≤ P)
    (hu : U ⊆ S) (ht : T ⊆ S) (hdis : Disjoint U T) (hcard : U.card ≤ r) :
    sieve_model B (hits B X U) T ρ (M*∏ p ∈ U, ρ p) P.sqrt (r+200) := by
  have h₀ : 1 ≤ (P : ℝ) := by exact_mod_cast (show 1 ≤ P by omega)
  have hsize : (∏ p ∈ U, (p : ℝ)) * (P.sqrt : ℝ)^(4*(r+200)) ≤ (P:ℝ)^(4*r) := by
    have hprod : (∏ p ∈ U, (p : ℝ)) ≤ (P : ℝ)^r := by
      apply le_trans _ (pow_le_pow_right₀ h₀ hcard)
      rw [← prod_const]
      apply prod_le_prod (fun _ _ => by positivity)
      intro p hp
      exact_mod_cast (hpr p (hu hp)).2
    have hs : (P.sqrt : ℝ)^2 ≤ P := by rw [sq]; exact_mod_cast Nat.sqrt_le P
    rw [show 4*(r+200) = 2*(2*r+400) by omega,pow_mul]
    apply (mul_le_mul hprod (pow_le_pow_left₀ (sq_nonneg _) hs _) (by positivity) (by positivity)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ h₀ (show r+(2*r+400) ≤ 4*r by linarith only [hr])
  intro V hv
  have h₁ := h (U ∪ V) (union_subset hu (hv.trans ht))
  have hdis' : Disjoint U V := hdis.mono_right hv
  rw [prod_union hdis',prod_union hdis'] at h₁
  rw [hits_hits,mul_assoc M]
  have hp : 0 < ∏ p ∈ U, (p : ℝ) := prod_pos fun p hpu => by
    exact_mod_cast (hpr p (hu hpu)).1.pos
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc, mul_comm (∏ p ∈ U, (p : ℝ)),mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left hsize (abs_nonneg _))
  rw [mul_left_comm (∏ p ∈ U, (p : ℝ))]
  exact h₁

theorem upper_group_error {M : ℝ} {r : ℕ} (hM : 0 ≤ M) (hr : 400 ≤ r)
    (hρ : ∀ p ∈ S, 0 ≤ ρ p ∧ ρ p ≤ 3/5) (hm : ∑ p ∈ S, ρ p ≤ 12)
    (h : approx_indep B X S ρ M ((1/2)^(r+200)) r) :
    |((misses B X S).card : ℝ) - M*∏ p ∈ S, (1-ρ p)| ≤ M*(∏ p ∈ S, (1-ρ p))*(1/2)^r := by
  have hρ' : ∀ p ∈ S, 0 ≤ ρ p ∧ ρ p ≤ 1 :=
    fun p hp => ⟨(hρ p hp).1,by linarith [(hρ p hp).2]⟩
  apply (truncated_sieve hM (by positivity) hρ' h).trans
  let c := (1/2:ℝ)^(r+200)+2*(1/4:ℝ)^r
  have hc : 0 ≤ c := by unfold c; positivity
  have hv : 0 ≤ ∏ p ∈ S, (1-ρ p) := prod_nonneg fun p hp => sub_nonneg.mpr (hρ' p hp).2
  apply (mul_le_mul_of_nonneg_left (sieve_weight hρ hm) (mul_nonneg hM hc)).trans
  rw [show M*c*(2^156*∏ p ∈ S, (1-ρ p)) = M*(∏ p ∈ S, (1-ρ p))*(c*2^156) by ring]
  exact mul_le_mul_of_nonneg_left (sieve_cost hr) (mul_nonneg hM hv)

theorem model_base {M : ℝ} {P r : ℕ} (hP : 2 ≤ P)
    (h : sieve_model B X ∅ ρ M P r) :
    |(X.card : ℝ) - M| ≤ M*(1/2)^r := by
  have hu := h ∅ (empty_subset _)
  simp only [hits_empty,prod_empty,mul_one] at hu
  rw [div_pow,one_pow,← mul_div_assoc,mul_one]
  have hh : (2 : ℝ)^r ≤ (P : ℝ)^(4*r) :=
    le_trans (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by exact_mod_cast hP) r)
      (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ P by omega)) (by omega))
  exact (le_div_iff₀ (by positivity : (0:ℝ) < 2^r)).mpr
    ((mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans hu)

theorem lower_sieve {P r : ℕ} {M : ℝ} (hP : 2 ≤ P) (hr : 400 ≤ r) (hM : 0 ≤ M)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p ∧ p ≤ P)
    (hρ : ∀ p ∈ S, 0 ≤ ρ p ∧ ρ p ≤ 3/(p : ℝ))
    (h : sieve_model B X S ρ M P r) :
    |((misses B X S).card : ℝ) - M*∏ p ∈ S, (1-ρ p)| ≤ M*(∏ p ∈ S, (1-ρ p))*(1/2)^r := by
  induction P using Nat.strong_induction_on generalizing X S M r with
  | h P ih =>
    by_cases hsmall : P < 5
    · have hem : S = ∅ := eq_empty_of_forall_notMem fun p hp => by have := hs p hp; omega
      subst S
      simpa using model_base hP h
    let L := S.filter (· ≤ P.sqrt)
    let T := S \ L
    have hl : L ⊆ S := filter_subset _ _
    have ht : T ⊆ S := sdiff_subset
    have hd : Disjoint L T := disjoint_sdiff_self_right
    have he : L ∪ T = S := union_sdiff_of_subset hl
    have hρ' (p : ℕ) (hp : p ∈ S) : 0 ≤ ρ p ∧ ρ p ≤ 3/5 := by
      have : (5 : ℝ) ≤ p := by exact_mod_cast (hs p hp).2.1
      exact ⟨(hρ p hp).1,(hρ p hp).2.trans (by gcongr)⟩
    have hmass : ∑ p ∈ T, ρ p ≤ 12 := by
      apply prime_mass hP _ (fun p hp => (hρ p (ht hp)).2)
      intro p hp
      obtain ⟨hps,hn⟩ := mem_sdiff.mp hp
      exact ⟨(hs p hps).1,lt_of_not_ge (fun hle => hn (mem_filter.mpr ⟨hps,hle⟩)),(hs p hps).2.2⟩
    have h₀ : 0 ≤ M*∏ p ∈ L, (1-ρ p) :=
      mul_nonneg hM (prod_nonneg fun p hp => by linarith [(hρ' p (hl hp)).2])
    have ht₀ : approx_indep B (misses B X L) T ρ (M*∏ p ∈ L, (1-ρ p)) ((1/2)^(r+200)) r := by
      intro U hu hc
      rw [hits_misses]
      have hm : 0 ≤ M * ∏ p ∈ U, ρ p :=
        mul_nonneg hM (prod_nonneg fun p hp => (hρ p (ht (hu hp))).1)
      have hm' := h.restrict hP hr (fun p hp => ⟨(hs p hp).1,(hs p hp).2.2⟩)
        (hu.trans ht) hl (hd.symm.mono_left hu) hc
      have hL : 2 ≤ P.sqrt := Nat.le_sqrt.mpr (by omega)
      have ha := ih P.sqrt (Nat.sqrt_lt_self (by omega)) hL (show 400 ≤ r+200 by omega) hm
        (fun p hp => ⟨(hs p (hl hp)).1,(hs p (hl hp)).2.1,(mem_filter.mp hp).2⟩)
        (fun p hp => hρ p (hl hp)) hm'
      rw [mul_right_comm M (∏ p ∈ U, ρ p) (∏ p ∈ L, (1-ρ p))] at ha
      exact ha
    rw [← he,prod_union hd,misses_union,← mul_assoc]
    exact upper_group_error h₀ hr (fun p hp => hρ' p (ht hp)) hmass ht₀

theorem modEq_prod {a b : ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    (h : ∀ p ∈ S, a ≡ b [MOD p]) : a ≡ b [MOD ∏ p ∈ S, p] := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | @insert p S hp ih =>
    have hpr := hs p (mem_insert_self _ _)
    have hs' : ∀ q ∈ S, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ S, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hpr (hs' q hq)).mpr (by rintro rfl; contradiction)
    rw [prod_insert hp,← Nat.modEq_and_modEq_iff_modEq_mul hc]
    exact ⟨h p (mem_insert_self _ _), ih hs' (fun q hq => h q (mem_insert_of_mem hq))⟩

def periodic_hits (R : ℕ → Finset ℕ) (S : Finset ℕ) (K : ℕ) :=
  (range K).filter fun k => ∀ p ∈ S, k % p ∈ R p

theorem period_size {R : ℕ → Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    (hR : ∀ p ∈ S, R p ⊆ range p) :
    (periodic_hits R S (∏ p ∈ S, p)).card = ∏ p ∈ S, (R p).card := by
  rw [← card_pi S (α := fun _ => ℕ) R]
  apply card_bij (fun k _ p _ => k%p)
  · intro k hk
    exact mem_pi.mpr (mem_filter.mp hk).2
  · intro i hi j hj h
    apply Nat.ModEq.eq_of_lt_of_lt _ (mem_range.mp (mem_filter.mp hi).1)
      (mem_range.mp (mem_filter.mp hj).1)
    exact modEq_prod hs (fun p hp => congrFun (congrFun h p) hp)
  · intro f hf
    let a := fun p => if hp : p ∈ S then f p hp else 0
    have hz : ∀ p ∈ S, id p ≠ 0 := fun p hp => (hs p hp).ne_zero
    have hc : (S : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
      fun p hp q hq hne => (Nat.coprime_primes (hs p hp) (hs q hq)).mpr hne
    let k := Nat.chineseRemainderOfFinset a id S hz hc
    have he (p : ℕ) (hp : p ∈ S) : k.val % p = f p hp := by
      have ht : k.val % p = a p % p := k.property p hp
      rw [ht,show a p = f p hp by simp [a,hp]]
      exact Nat.mod_eq_of_lt (mem_range.mp (hR p hp (mem_pi.mp hf p hp)))
    refine ⟨k.val,mem_filter.mpr ⟨mem_range.mpr (Nat.chineseRemainderOfFinset_lt_prod _ _ hz hc),?_⟩,?_⟩
    · intro p hp
      rw [he p hp]
      exact mem_pi.mp hf p hp
    · funext p hp; exact he p hp

theorem period_multiple {R : ℕ → Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    (hR : ∀ p ∈ S, R p ⊆ range p) (j : ℕ) :
    (periodic_hits R S (j*(∏ p ∈ S, p))).card = j*∏ p ∈ S, (R p).card := by
  induction j with
  | zero => simp [periodic_hits]
  | succ j ih =>
    have h := period_size hs hR
    unfold periodic_hits at *
    rw [Nat.succ_mul,Nat.succ_mul j (∏ p ∈ S, (R p).card),card_filter,sum_range_add,← ih,← h,
        card_filter,card_filter]
    congr 1
    apply sum_congr rfl
    intro k _
    have he : (∀ p ∈ S, (j*(∏ p ∈ S, p)+k)%p ∈ R p) ↔ (∀ p ∈ S, k%p ∈ R p) := by
      apply forall_congr'
      intro p
      apply forall_congr'
      intro hp
      have hd : p ∣ j*∏ p ∈ S, p := dvd_mul_of_dvd_right (dvd_prod_of_mem id hp) j
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,zero_add,Nat.mod_mod]
    simp only [he]

theorem period_remainder {R : ℕ → Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    (hR : ∀ p ∈ S, R p ⊆ range p) (K : ℕ) :
    let N : ℕ := ∏ p ∈ S, p
    let C : ℕ := ∏ p ∈ S, (R p).card
    |((periodic_hits R S K).card : ℝ) - K*((C:ℝ)/N)| ≤ C := by
  intro N C
  have hn : 0 < N := prod_pos fun p hp => (hs p hp).pos
  let j := K/N
  have hlo : j*N ≤ K := Nat.div_mul_le_self _ _
  have hhi : K ≤ (j+1)*N := Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self j))
  have hmono : Monotone (fun l => (periodic_hits R S l).card) := by
    intro i l h
    exact card_le_card (filter_subset_filter _ (range_mono h))
  have hc₁ : j*C ≤ (periodic_hits R S K).card := (period_multiple hs hR j).symm.le.trans (hmono hlo)
  have hc₂ : (periodic_hits R S K).card ≤ (j+1)*C := (hmono hhi).trans (period_multiple hs hR _).le
  have hn' : 0 < (N : ℝ) := by positivity
  have hd₁ : (j : ℝ)*C ≤ K*((C:ℝ)/N) := by
    rw [← mul_div_assoc,le_div_iff₀ hn',mul_right_comm]
    exact_mod_cast Nat.mul_le_mul_right C hlo
  have hd₂ : (K : ℝ)*((C:ℝ)/N) ≤ (j+1 : ℝ)*C := by
    rw [← mul_div_assoc,div_le_iff₀ hn',mul_right_comm (j+1 : ℝ)]
    exact_mod_cast Nat.mul_le_mul_right C hhi
  rw [abs_le]
  have h₁ : (j : ℝ)*C ≤ (periodic_hits R S K).card := by exact_mod_cast hc₁
  have h₂ : ((periodic_hits R S K).card : ℝ) ≤ (j+1 : ℝ)*C := by exact_mod_cast hc₂
  constructor <;> linarith

def badSets (R : ℕ → Finset ℕ) (K p : ℕ) := (range K).filter (fun k => k%p ∈ R p)

noncomputable def masses (R : ℕ → Finset ℕ) (p : ℕ) := ((R p).card : ℝ)/p

set_option maxHeartbeats 600000 in
theorem period_model {R : ℕ → Finset ℕ} {P r K : ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    (hR : ∀ p ∈ S, R p ⊆ range p) (hk : P^(4*r) ≤ K) :
    sieve_model (badSets R K) (range K) S (masses R) K P r := by
  intro U hu
  have hu' : ∀ p ∈ U, Nat.Prime p := fun p hp => hs p (hu hp)
  have he : hits (badSets R K) (range K) U = periodic_hits R U K := by
    ext k
    simp only [hits,badSets,periodic_hits,mem_filter]
    grind
  rw [he]
  let C : ℕ := ∏ p ∈ U, (R p).card
  let N : ℕ := ∏ p ∈ U, p
  have hc : ∏ p ∈ U, masses R p = (C : ℝ)/N := by simp [masses,prod_div_distrib,C,N]
  have hn : ∏ p ∈ U, (p : ℝ) = (N : ℝ) := by simp [N]
  have hn₀ : 0 < N := prod_pos fun p hp => (hu' p hp).pos
  rw [hc,hn,mul_assoc (K : ℝ),div_mul_cancel₀ _ (by positivity),mul_comm (K : ℝ) (C : ℝ)]
  exact mul_le_mul (period_remainder hu' (fun p hp => hR p (hu hp)) K)
    (by exact_mod_cast hk : (P:ℝ)^(4*r) ≤ (K:ℝ)) (pow_nonneg (Nat.cast_nonneg P) _) (Nat.cast_nonneg C)

set_option exponentiation.threshold 500 in
theorem avoid_residues {R : ℕ → Finset ℕ} {P K : ℕ} (hP : 2 ≤ P)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p ∧ p ≤ P)
    (hR : ∀ p ∈ S, R p ⊆ range p ∧ (R p).card ≤ 3) (hk : P^1600 ≤ K) :
    ∃ k < K, ∀ p ∈ S, k%p ∉ R p := by
  have h₁ : ∀ p ∈ S, 0 ≤ masses R p ∧ masses R p ≤ 3/(p : ℝ) := by
    intro p hp
    unfold masses
    exact ⟨by positivity,div_le_div_of_nonneg_right (by exact_mod_cast (hR p hp).2) (by positivity)⟩
  have hk1 : P^(4*400) ≤ K := by rw [show (4:ℕ)*400 = 1600 by decide]; exact hk
  have h := lower_sieve hP (by decide : 400 ≤ 400) (by positivity : (0:ℝ) ≤ K)
    hs h₁ (period_model (fun p hp => (hs p hp).1) (fun p hp => (hR p hp).1) hk1)
  have kp : 0 < K := lt_of_lt_of_le (Nat.pow_pos (show 0 < P by omega)) hk
  have hpos : 0 < (K:ℝ)*∏ p ∈ S, (1-masses R p) := by
    apply mul_pos (by positivity)
    apply prod_pos
    intro p hp
    have hl : (5 : ℝ) ≤ p := by exact_mod_cast (hs p hp).2.1
    apply sub_pos.mpr
    exact (h₁ p hp).2.trans_lt ((div_lt_one (by linarith : (0:ℝ) < p)).mpr (by linarith))
  have hl := (abs_le.mp h).1
  have hh := mul_lt_of_lt_one_right hpos (pow_lt_one₀ (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1) (by decide : 400 ≠ 0))
  have hn : 0 < ((misses (badSets R K) (range K) S).card : ℝ) := by linarith only [hl,hh]
  obtain ⟨k,hk'⟩ := card_pos.mp (by exact_mod_cast hn : 0 < (misses (badSets R K) (range K) S).card)
  obtain ⟨h₀,hk'⟩ := mem_filter.mp hk'
  exact ⟨k,mem_range.mp h₀,fun p hp hm => hk' p hp (mem_filter.mpr ⟨h₀,hm⟩)⟩

def forbidden (n t b p : ℕ) : Finset ℕ :=
  (range p).filter (fun k => 2*n ≡ shift t (b+216*k) [MOD p])

theorem cubic_root_limit {p : ℕ} [Fact p.Prime] {t b n a c d e : ZMod p}
    (ha : 2*n = 2*(t^2+(b+216*a))^3+(b+216*a)^2)
    (hc : 2*n = 2*(t^2+(b+216*c))^3+(b+216*c)^2)
    (hd : 2*n = 2*(t^2+(b+216*d))^3+(b+216*d)^2)
    (he : 2*n = 2*(t^2+(b+216*e))^3+(b+216*e)^2) :
    2*(216:ZMod p)^3*(c-a)*(d-a)*(e-a)*(d-c)*(e-c)*(e-d) = 0 := by
  linear_combination (ha - he)*((c-a)*(d-a)*(d-c)) -
    (ha - hd)*((c-a)*(e-a)*(e-c)) + (ha - hc)*((d-a)*(e-a)*(e-d))

theorem forbidden_card (n t b : ℕ) {p : ℕ} (hp : p.Prime) (hge : 5 ≤ p) :
    (forbidden n t b p).card ≤ 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have heq (i : ℕ) (hi : i ∈ forbidden n t b p) :
      2*(n : ZMod p) = 2*((t : ZMod p)^2+(b+216*(i : ZMod p)))^3+(b+216*(i : ZMod p))^2 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (mem_filter.mp hi).2
    unfold shift at h
    push_cast at h
    exact h
  have hne (i j : ℕ) (hi : i ∈ forbidden n t b p) (hj : j ∈ forbidden n t b p)
      (hij : i ≠ j) : (j : ZMod p) - i ≠ 0 := by
    intro he
    have h := (ZMod.natCast_eq_natCast_iff i j p).mp (sub_eq_zero.mp he).symm
    exact hij (h.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1))
  have h₂ : (2 : ZMod p) ≠ 0 := by
    have h : ¬ p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp h
  have h₃ : (3 : ZMod p) ≠ 0 := by
    have h : ¬ p ∣ 3 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 3) hd; omega
    simpa using mt (ZMod.natCast_eq_zero_iff 3 p).mp h
  have h₆ : (216 : ZMod p) ≠ 0 := by
    rw [show (216 : ZMod p) = (2*3)^3 by ring]
    exact pow_ne_zero _ (mul_ne_zero h₂ h₃)
  by_contra! h
  obtain ⟨a,c,d,e,ha,hc,hd,he,ac,ad,ae,cd,ce,de⟩ := three_lt_card_iff.mp h
  apply absurd (cubic_root_limit (heq a ha) (heq c hc) (heq d hd) (heq e he))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero h₂ (pow_ne_zero _ h₆)) (hne a c ha hc ac))
    (hne a d ha hd ad)) (hne a e ha he ae)) (hne c d hc hd cd))
    (hne c e hc he ce)) (hne d e hd he de)

theorem power_sieve {n P : ℕ} (hP : 2 ≤ P) (hn : threshold (P^1600) ≤ n) :
    ∃ t d m : ℕ, (t = 0 ∨ t = 2) ∧ d < 216*P^1600 ∧
      2*n = shift t d + 9*m ∧ 3*d^2 ≤ 2*m ∧ split8 m ∧
      ∀ p : ℕ, p.Prime → p ∣ m → P < p := by
  obtain ⟨t,b,ht,hb,h⟩ := initial_shift_bounded n
  let S := P.primesLE.filter (5 ≤ ·)
  have hs (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 5 ≤ p ∧ p ≤ P := by
    obtain ⟨hp,hge⟩ := mem_filter.mp hp
    exact ⟨(Nat.mem_primesLE.mp hp).2,hge,(Nat.mem_primesLE.mp hp).1⟩
  have hR (p : ℕ) (hp : p ∈ S) : forbidden n t b p ⊆ range p ∧ (forbidden n t b p).card ≤ 3 :=
    ⟨filter_subset _ _,forbidden_card n t b (hs p hp).1 (hs p hp).2.1⟩
  obtain ⟨k,hk,hk'⟩ := avoid_residues hP hs hR (le_refl (P^1600))
  let d := b+216*k
  have hd : d < 216*P^1600 := by dsimp [d]; omega
  have hx : t^2+d ≤ 216*P^1600+4 := by rcases ht with rfl|rfl <;> omega
  have he : 2*shift t d + 27*d^2 ≤ 4*n := by
    unfold threshold at hn
    unfold shift
    have := Nat.pow_le_pow_left hx 3
    have := Nat.pow_le_pow_left (show d ≤ 216*P^1600+4 by omega) 2
    omega
  obtain ⟨m,hm,h₈,h₃⟩ := h d (by simp [d,Nat.ModEq,Nat.add_mod]) (by omega)
  refine ⟨t,d,m,ht,hd,hm,by omega,h₈,?_⟩
  intro p hp hpm
  by_contra! hle
  have hge : 5 ≤ p := by
    have hlo := hp.two_le
    by_contra! he'
    interval_cases p
    · unfold split8 at h₈
      omega
    · omega
    · exact (by decide : ¬ Nat.Prime 4) hp
  have hmem : p ∈ S := mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hle,hp⟩,hge⟩
  apply hk' p hmem
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),?_⟩
  have hd' : d ≡ b+216*(k%p) [MOD p] :=
    ((show k ≡ k%p [MOD p] from (Nat.mod_mod _ _).symm).mul_left 216).add_left b
  have hzero : 9*m ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hpm 9)
  rw [hm]
  simpa only [Nat.add_zero] using (shift_mod t hd').add hzero

set_option exponentiation.threshold 5000 in
theorem threshold_upper {V : ℕ} (hV : 6 ≤ V) :
    threshold (V^1600) ≤ V^4810 := by
  let z := V^1600
  have hz : 1 ≤ z := Nat.pow_pos (by omega)
  have h₁ : 216*z+4 ≤ 220*z := by omega
  have h₂ : 8*(216*z+4)^2 ≤ (216*z+4)^3 := by
    rw [pow_succ' _ 2]
    exact Nat.mul_le_mul_right _ (by omega)
  change (216*z+4)^3 + 8*(216*z+4)^2 ≤ _
  calc
    _ ≤ 2*(220*z)^3 := by have := Nat.pow_le_pow_left h₁ 3; omega
    _ = (2*220^3)*z^3 := by rw [mul_pow,mul_assoc]
    _ ≤ V^10*z^3 := Nat.mul_le_mul_right _ ((by decide : 2*220^3 ≤ 6^10).trans
      (Nat.pow_le_pow_left hV 10))
    _ = _ := by unfold z; rw [← pow_mul,← pow_add]

set_option exponentiation.threshold 5000 in
theorem sieve_scale {n : ℕ} (hn : threshold (5^1600) ≤ n) :
    ∃ P ≥ 5, threshold (P^1600) ≤ n ∧ n < (P+1)^4810 := by
  have hbound : ∀ k : ℕ, k ≤ threshold (k^1600) := by
    intro k
    have := Nat.le_self_pow (n := 1600) (by decide) k
    have := Nat.le_self_pow (n := 3) (by decide) (216*k^1600+4)
    unfold threshold
    omega
  let f := fun k : ℕ => threshold (k^1600) ≤ n
  let P := Nat.findGreatest f n
  have h₅ := (hbound 5).trans hn
  have hf : f 5 := hn
  have hp : 5 ≤ P := Nat.le_findGreatest h₅ hf
  refine ⟨P,hp,Nat.findGreatest_spec h₅ hf,?_⟩
  apply lt_of_lt_of_le _ (threshold_upper (V := P+1) (by omega))
  by_contra! h
  exact Nat.findGreatest_is_greatest (P := f) (n := n) (show P < P+1 by omega)
    ((hbound _).trans h) h

set_option exponentiation.threshold 5000 in
theorem bounded_factors {n : ℕ} (hn : threshold (5^1600) ≤ n) :
    ∃ t d m : ℕ, (t = 0 ∨ t = 2) ∧ 2*n = shift t d + 9*m ∧ 3*d^2 ≤ 2*m ∧
      split8 m ∧ m.primeFactorsList.length < 4810 ∧
      ∀ p : ℕ, p.Prime → p ∣ m → n < p^4810 := by
  obtain ⟨P,hP,h₁,h₂⟩ := sieve_scale hn
  obtain ⟨t,d,m,ht,_,he,hm,h₈,hp⟩ := power_sieve (by omega : 2 ≤ P) h₁
  refine ⟨t,d,m,ht,he,hm,h₈,?_,fun p hpr hd => h₂.trans_le (Nat.pow_le_pow_left (hp p hpr hd) _)⟩
  have hz : m ≠ 0 := by unfold split8 at h₈; omega
  have hl := List.pow_card_le_prod m.primeFactorsList (P+1) (fun p h =>
    hp p (Nat.prime_of_mem_primeFactorsList h) (Nat.dvd_of_mem_primeFactorsList h))
  rw [Nat.prod_primeFactorsList hz] at hl
  exact (Nat.pow_lt_pow_iff_right (by omega : 1 < P+1)).mp (hl.trans_lt ((by omega : m < n).trans h₂))

open Finset Real

noncomputable def hit (h a b : ℕ) : ℝ := if a ≡ b [MOD h] then h else 0

theorem hit_symm (h a b : ℕ) : hit h a b = hit h b a := by
  unfold hit
  by_cases he : a ≡ b [MOD h]
  · rw [if_pos he,if_pos he.symm]
  · rw [if_neg he,if_neg (fun hk => he (Nat.ModEq.symm hk))]

theorem hit_nonneg (h a b : ℕ) : 0 ≤ hit h a b := by
  unfold hit
  split <;> positivity

theorem hit_range {h : ℕ} (hh : 0 < h) (a b : ℕ) :
    ∑ i ∈ range h, hit h (a+i) b = h := by
  have : NeZero h := ⟨hh.ne'⟩
  let r := ((b : ZMod h)-a).val
  have hr : r < h := ZMod.val_lt _
  have he (i : ℕ) (hi : i ∈ range h) : a+i ≡ b [MOD h] ↔ i = r := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,add_comm,← eq_sub_iff_add_eq]
    rw [← show (r : ZMod h) = (b : ZMod h)-a from ZMod.natCast_zmod_val _,
      ZMod.natCast_eq_natCast_iff]
    exact ⟨fun h => h.eq_of_lt_of_lt (mem_range.mp hi) hr,by rintro rfl; rfl⟩
  calc
    _ = ∑ i ∈ range h, if i = r then (h : ℝ) else 0 := by
      apply sum_congr rfl
      intro i hi
      simp only [hit,he i hi]
    _ = _ := by simp [mem_range.mpr hr]

theorem zero_block {h : ℕ} (f : ℕ → ℝ)
    (hf : ∀ a : ℕ, ∑ i ∈ range h, f (a+i) = 0) (M : ℕ) :
    ∑ i ∈ range M, f i = ∑ i ∈ range (M%h), f (h*(M/h)+i) := by
  have hm (q : ℕ) : ∑ i ∈ range (h*q), f i = 0 := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ,sum_range_add,ih,hf,zero_add]
  conv_lhs => arg 1; rw [← Nat.div_add_mod M h]
  rw [sum_range_add,hm,zero_add]

theorem hit_error {h : ℕ} (hh : 0 < h) (M b : ℕ) :
    |∑ i ∈ range M, (hit h i b - 1)| ≤ h := by
  have hf (a : ℕ) : ∑ i ∈ range h, (hit h (a+i) b - 1) = 0 := by
    rw [sum_sub_distrib,hit_range hh]; simp
  rw [zero_block (fun i => hit h i b - 1) hf M,sum_sub_distrib]
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
  have h₁ : (∑ i ∈ range (M%h), hit h (h*(M/h)+i) b) ≤ h :=
    (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.mod_lt M hh).le)
      (fun _ _ _ => hit_nonneg _ _ _)).trans (hit_range hh _ _).le
  rw [abs_le]
  constructor <;> linarith [sum_nonneg (s := range (M%h))
    (fun i _ => hit_nonneg h (h*(M/h)+i) b),show ((M%h:ℕ):ℝ) < h by exact_mod_cast Nat.mod_lt M hh,
    Nat.cast_nonneg (α := ℝ) (M%h)]

theorem triangle_error {h : ℕ} (hh : 0 < h) (M a : ℕ) :
    |∑ j ∈ range M, ∑ i ∈ range M, (hit h i (j+a) - 1)| ≤ (h : ℝ)^2 := by
  let f := fun j => ∑ i ∈ range M, (hit h i (j+a) - 1)
  have hf (b : ℕ) : ∑ j ∈ range h, f (b+j) = 0 := by
    dsimp [f]
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    rw [sum_sub_distrib]
    simp_rw [hit_symm h i,add_right_comm b _ a]
    rw [hit_range hh]
    simp
  change |∑ j ∈ range M, f j| ≤ _
  rw [zero_block f hf M]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j ∈ range (M%h), (h : ℝ) := sum_le_sum fun j _ => hit_error hh M _
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,sq]
      gcongr
      exact (Nat.mod_lt M hh).le

theorem modEq_lcm {d e a b : ℕ} (h : a ≡ b [MOD d]) (k : a ≡ b [MOD e]) :
    a ≡ b [MOD d.lcm e] := by
  rw [Nat.modEq_iff_dvd,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at h k ⊢
  exact Nat.lcm_dvd h k

theorem crt_pair (d e a b : ℕ) :
    ∃ c : ℕ, ∀ i j, hit d i (j+a) * hit e i (j+b) =
      hit (d.gcd e) a b * hit (d.lcm e) i (j+c) := by
  by_cases h : a ≡ b [MOD d.gcd e]
  · let c := Nat.chineseRemainder' h
    refine ⟨c.val,fun i j => ?_⟩
    have h₁ := c.property.1.add_left j
    have h₂ := c.property.2.add_left j
    have he : i ≡ j+c.val [MOD d.lcm e] ↔ i ≡ j+a [MOD d] ∧ i ≡ j+b [MOD e] := by
      constructor
      · exact fun hi => ⟨(hi.of_dvd (Nat.dvd_lcm_left _ _)).trans h₁,
          (hi.of_dvd (Nat.dvd_lcm_right _ _)).trans h₂⟩
      · exact fun ⟨ha,hb⟩ => modEq_lcm (ha.trans h₁.symm) (hb.trans h₂.symm)
    unfold hit
    rw [if_pos h]
    by_cases hi : i ≡ j+c.val [MOD d.lcm e]
    · rw [if_pos hi,if_pos (he.mp hi).1,if_pos (he.mp hi).2]
      exact_mod_cast (Nat.gcd_mul_lcm d e).symm
    · rw [if_neg hi,mul_zero]
      by_cases ha : i ≡ j+a [MOD d]
      · rw [if_neg (show ¬ i ≡ j+b [MOD e] from fun hb => hi (he.mpr ⟨ha,hb⟩)),mul_zero]
      · rw [if_neg ha,zero_mul]
  · refine ⟨0,fun i j => ?_⟩
    unfold hit
    rw [if_neg h,zero_mul]
    by_cases ha : i ≡ j+a [MOD d]
    · have hb : ¬ i ≡ j+b [MOD e] := fun hb => h (Nat.ModEq.add_left_cancel' j
        ((ha.symm.of_dvd (Nat.gcd_dvd_left d e)).trans (hb.of_dvd (Nat.gcd_dvd_right d e))))
      rw [if_neg hb,mul_zero]
    · rw [if_neg ha,zero_mul]

noncomputable def tri (M : ℕ) (f : ℕ → ℕ → ℝ) :=
  ∑ j ∈ range M, ∑ i ∈ range M, f i j

theorem tri_sub (M : ℕ) (f g : ℕ → ℕ → ℝ) :
    tri M (fun i j => f i j-g i j) = tri M f-tri M g := by
  simp [tri,sum_sub_distrib]

theorem tri_mul (M : ℕ) (c : ℝ) (f : ℕ → ℕ → ℝ) :
    tri M (fun i j => c*f i j) = c*tri M f := by
  simp [tri,mul_sum]

theorem tri_const (M : ℕ) (c : ℝ) : tri M (fun _ _ => c) = (M:ℝ)^2*c := by
  simp [tri,sq,mul_assoc]

theorem tri_product {d e : ℕ} (hd : 0 < d) (he : 0 < e) (M a b : ℕ) :
    |tri M (fun i j => hit d i (j+a)*hit e i (j+b)) - (M:ℝ)^2*hit (d.gcd e) a b| ≤
      ((d:ℝ)*e)^2 := by
  obtain ⟨c,hc⟩ := crt_pair d e a b
  simp_rw [hc]
  rw [← tri_const,← tri_sub]
  have ht : ∀ i j, hit (d.gcd e) a b * hit (d.lcm e) i (j+c) - hit (d.gcd e) a b =
      hit (d.gcd e) a b * (hit (d.lcm e) i (j+c)-1) := by intros; ring
  simp_rw [ht]
  rw [tri_mul,abs_mul,abs_of_nonneg (hit_nonneg _ _ _)]
  have hle : hit (d.gcd e) a b ≤ ((d.gcd e:ℕ):ℝ)^2 := by
    unfold hit
    split
    · exact_mod_cast Nat.le_self_pow (n := 2) (by decide) (d.gcd e)
    · positivity
  apply (mul_le_mul hle (triangle_error (Nat.lcm_pos hd he) M c) (abs_nonneg _) (sq_nonneg _)).trans
  rw [← mul_pow,← Nat.cast_mul,Nat.gcd_mul_lcm,Nat.cast_mul]

noncomputable def fluct (Q d a i j : ℕ) :=
  hit d i (j+a) - hit (d.gcd Q) i (j+a)

theorem tri_sub_left (M : ℕ) (f g k : ℕ → ℕ → ℝ) :
    tri M (fun i j => (f i j-g i j)*k i j) =
      tri M (fun i j => f i j*k i j) - tri M (fun i j => g i j*k i j) := by
  simp only [tri,sub_mul,sum_sub_distrib]

theorem tri_sub_right (M : ℕ) (f g k : ℕ → ℕ → ℝ) :
    tri M (fun i j => f i j*(g i j-k i j)) =
      tri M (fun i j => f i j*g i j) - tri M (fun i j => f i j*k i j) := by
  simp only [tri,mul_sub,sum_sub_distrib]

theorem covariance {d e : ℕ} (hd : 0 < d) (he : 0 < e) (Q M a b : ℕ) :
    |tri M (fun i j => fluct Q d a i j * fluct Q e b i j) -
      (M:ℝ)^2 * (hit (d.gcd e) a b - hit ((d.gcd e).gcd Q) a b)| ≤
      4*((d:ℝ)*e)^2 := by
  have hD := Nat.gcd_pos_of_pos_left Q hd
  have hE := Nat.gcd_pos_of_pos_left Q he
  have h₀ := tri_product hd he M a b
  have h₁ := tri_product hD he M a b
  have h₂ := tri_product hd hE M a b
  have h₃ := tri_product hD hE M a b
  have h₄ : ((d.gcd Q : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.gcd_le_left Q hd
  have h₅ : ((e.gcd Q : ℕ) : ℝ) ≤ e := by exact_mod_cast Nat.gcd_le_left Q he
  replace h₁ := h₁.trans (show (((d.gcd Q:ℕ):ℝ)*e)^2 ≤ ((d:ℝ)*e)^2 by gcongr)
  replace h₂ := h₂.trans (show ((d:ℝ)*e.gcd Q)^2 ≤ ((d:ℝ)*e)^2 by gcongr)
  replace h₃ := h₃.trans (show (((d.gcd Q:ℕ):ℝ)*e.gcd Q)^2 ≤ ((d:ℝ)*e)^2 by gcongr)
  rw [show (d.gcd Q).gcd e = (d.gcd e).gcd Q by ac_rfl] at h₁
  rw [← Nat.gcd_assoc] at h₂
  rw [show (d.gcd Q).gcd (e.gcd Q) = (d.gcd e).gcd (Q.gcd Q) by ac_rfl,Nat.gcd_self] at h₃
  unfold fluct
  rw [tri_sub_left,tri_sub_right,tri_sub_right]
  rw [abs_le] at *
  constructor <;> linarith only [h₀.1,h₀.2,h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

noncomputable def wt (d : ℕ) : ℝ := (chi d : ℝ)/d

theorem wt_mul (d e : ℕ) : wt (d*e) = wt d * wt e := by
  simp only [wt,chi_mul,Nat.cast_mul,Int.cast_mul,div_mul_div_comm]

theorem abs_wt (d : ℕ) : |wt d| ≤ 1/(d : ℝ) := by
  unfold wt
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [chi_value]
  split_ifs <;> norm_num

noncomputable def charSum (n : ℕ) : ℝ := ∑ i ∈ Icc 1 n, (chi i : ℝ)
noncomputable def seriesSum (n : ℕ) : ℝ := ∑ i ∈ Icc 1 n, wt i

theorem charSum_step (n : ℕ) : charSum (n+1) = charSum n + chi (n+1) :=
  sum_Icc_succ_top (by omega) _

theorem charSum_formula (n : ℕ) :
    charSum n = (if n%8 = 0 ∨ n%8 = 7 then 0 else
      if 3 ≤ n%8 ∧ n%8 ≤ 4 then 2 else 1) := by
  induction n with
  | zero => simp [charSum]
  | succ n ih =>
    rw [charSum_step,ih,chi_value]
    have h : n%8 < 8 := Nat.mod_lt n (by decide)
    have hr : (n+1)%8 = (n%8+1)%8 := by omega
    have he : (n+1)%2 = ((n+1)%8)%2 := by omega
    rw [he,hr]
    interval_cases n%8 <;> norm_num

theorem charSum_range (n : ℕ) : 0 ≤ charSum n ∧ charSum n ≤ 2 := by
  rw [charSum_formula]; split_ifs <;> norm_num

noncomputable def adjusted (n : ℕ) := seriesSum n - charSum n / ((n : ℝ)+1)

theorem adjusted_step (n : ℕ) : adjusted (n+1) - adjusted n =
    charSum (n+1)*(1/((n:ℝ)+1)-1/(n+2:ℝ)) := by
  have he : seriesSum (n+1) = seriesSum n + wt (n+1) := sum_Icc_succ_top (by omega) _
  unfold adjusted
  rw [he,charSum_step,wt,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem adjusted_interval {m n : ℕ} (h : m ≤ n) :
    adjusted m ≤ adjusted n ∧
      adjusted n+2/((n:ℝ)+1) ≤ adjusted m+2/((m:ℝ)+1) := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ n _ ih =>
    have hp : 0 ≤ 1/((n:ℝ)+1)-1/(n+2:ℝ) :=
      sub_nonneg.mpr (by gcongr; linarith)
    have h₁ := mul_nonneg (charSum_range (n+1)).1 hp
    have h₂ := mul_le_mul_of_nonneg_right (charSum_range (n+1)).2 hp
    rw [← adjusted_step] at h₁ h₂
    rw [mul_sub,← mul_div_assoc,← mul_div_assoc,mul_one] at h₂
    constructor
    · linarith [ih.1]
    · rw [Nat.cast_add,Nat.cast_one,add_assoc,show (1:ℝ)+1=2 by norm_num]
      linarith [ih.2]

theorem series_bounds (n : ℕ) :
    adjusted n ≤ seriesSum n ∧ seriesSum n ≤ adjusted n + 2/((n:ℝ)+1) := by
  obtain ⟨hl,hu⟩ := charSum_range n
  unfold adjusted
  exact ⟨sub_le_self _ (by positivity), by
    linarith [div_le_div_of_nonneg_right hu (by positivity : (0:ℝ) ≤ n+1)]⟩

theorem series_diff {m n : ℕ} (h : m ≤ n) :
    |seriesSum m-seriesSum n| ≤ 2/((m:ℝ)+1) := by
  obtain ⟨hl,hu⟩ := adjusted_interval h
  obtain ⟨hm,hm'⟩ := series_bounds m
  obtain ⟨hn,hn'⟩ := series_bounds n
  rw [abs_le]; constructor <;> linarith

theorem series_abs (n : ℕ) : |seriesSum n| ≤ 2 := by
  simpa [seriesSum] using series_diff (Nat.zero_le n)

theorem series_pos {n : ℕ} (hn : 1 ≤ n) : 1/2 ≤ seriesSum n := by
  have h : adjusted 1 = 1/2 := by
    norm_num [adjusted,seriesSum,charSum,wt,chi_value]
  exact h.ge.trans ((adjusted_interval hn).1.trans (series_bounds n).1)

theorem sum_multiples {g : ℕ} (hg : 0 < g) (Y : ℕ) (f : ℕ → ℝ) :
    ∑ d ∈ Icc 1 Y with g ∣ d, f d = ∑ j ∈ Icc 1 (Y/g), f (g*j) := by
  symm
  apply sum_bij (fun j _ => g*j)
  · intro i hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    rw [Nat.le_div_iff_mul_le hg,mul_comm] at hu
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hg hl,hu⟩,dvd_mul_right _ _⟩
  · exact fun i _ j _ he => Nat.eq_of_mul_eq_mul_left hg he
  · intro d hd
    obtain ⟨hd,⟨j,rfl⟩⟩ := mem_filter.mp hd
    obtain ⟨hl,hu⟩ := mem_Icc.mp hd
    exact ⟨j,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hl,(Nat.le_div_iff_mul_le hg).mpr
      (by rwa [mul_comm])⟩,rfl⟩
  · exact fun _ _ => rfl

def grid (Y : ℕ) := Icc 1 Y ×ˢ Icc 1 Y

noncomputable def coeff (Y g : ℕ) : ℝ :=
  ∑ de ∈ grid Y with Nat.gcd de.1 de.2 = g, wt de.1 * wt de.2

theorem gcd_mem {d e Y : ℕ} (h : (d,e) ∈ grid Y) : Nat.gcd d e ∈ Icc 1 Y := by
  have h₁ := mem_Icc.mp (mem_product.mp h).1
  exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ h₁.1,(Nat.gcd_le_left _ h₁.1).trans h₁.2⟩

theorem sum_gcd (Y : ℕ) (f : ℕ → ℝ) :
    ∑ de ∈ grid Y, wt de.1 * wt de.2 * f (Nat.gcd de.1 de.2) =
      ∑ g ∈ Icc 1 Y, coeff Y g * f g := by
  let z := fun de : ℕ × ℕ => de.1.gcd de.2
  have h : ∀ de ∈ grid Y, z de ∈ Icc 1 Y := fun de h => gcd_mem h
  rw [← sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro g _
  rw [coeff,sum_mul]
  exact sum_congr rfl fun de hd => by rw [show de.1.gcd de.2 = g from (mem_filter.mp hd).2]

theorem sum_coeff_multiples {g : ℕ} (hg : 0 < g) (Y : ℕ) :
    ∑ j ∈ Icc 1 (Y/g), coeff Y (g*j) = (wt g * seriesSum (Y/g))^2 := by
  rw [← sum_multiples hg Y (coeff Y),sum_filter]
  have h := sum_gcd Y (fun d => if g ∣ d then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at h
  rw [← h,← sum_filter]
  simp only [grid,Nat.dvd_gcd_iff,filter_product,sum_product]
  simp_rw [← mul_sum,← sum_mul,sum_multiples hg Y wt,wt_mul,← mul_sum]
  rw [sq,seriesSum]

theorem inverse_sq_tail (n : ℕ) :
    ∑ j ∈ Icc 2 n, 1/(j:ℝ)^2 ≤ 3/4 := by
  by_cases hn : 2 ≤ n
  · suffices h : (∑ j ∈ Icc 2 n, 1/(j:ℝ)^2) + 1/(n:ℝ) ≤ 3/4 by
      linarith [show (0:ℝ) ≤ 1/(n:ℝ) by positivity]
    induction n,hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [sum_Icc_succ_top (by omega),Nat.cast_succ,add_assoc]
      apply le_trans _ ih
      have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      apply add_le_add_right
      field_simp
      linarith
  · rw [Icc_eq_empty_of_lt (by omega : n < 2),sum_empty]; norm_num

theorem coeff_bound (Y g : ℕ) (hg : 1 ≤ g) (hy : g ≤ Y) :
    |coeff Y g| ≤ 16/(g:ℝ)^2 := by
  generalize hx : Y-g = n
  induction n using Nat.strong_induction_on generalizing g with
  | h n ih =>
    have hg₀ : (0:ℝ) < g := by exact_mod_cast (show 0 < g by omega)
    have h₁ : |(wt g * seriesSum (Y/g))^2| ≤ 4/(g:ℝ)^2 := by
      rw [abs_pow,abs_mul]
      calc
        _ ≤ (1/(g:ℝ)*2)^2 := by gcongr; exact abs_wt _; exact series_abs _
        _ = _ := by field_simp; ring
    have h₂ : |∑ j ∈ Icc 2 (Y/g), coeff Y (g*j)| ≤ 12/(g:ℝ)^2 := by
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ j ∈ Icc 2 (Y/g), 16/(g:ℝ)^2 * (1/(j:ℝ)^2) := by
          apply sum_le_sum
          intro j hj
          obtain ⟨hl,hu⟩ := mem_Icc.mp hj
          rw [Nat.le_div_iff_mul_le hg,mul_comm] at hu
          have hij : g < g*j := by nlinarith
          apply (ih (Y-g*j) (by omega) _ (by omega) hu rfl).trans
          rw [Nat.cast_mul,mul_pow,div_mul_div_comm,mul_one]
        _ ≤ 16/(g:ℝ)^2 * (3/4) := by rw [← mul_sum]; gcongr; exact inverse_sq_tail _
        _ = 12/(g:ℝ)^2 := by ring
    have h₃ := sum_coeff_multiples (g := g) hg Y
    have hs : Icc 1 (Y/g) = insert 1 (Icc 2 (Y/g)) := by
      have := Nat.div_pos hy hg
      ext; simp; omega
    rw [hs,sum_insert (by simp),mul_one] at h₃
    rw [show coeff Y g = _ from eq_sub_of_add_eq h₃]
    apply (abs_sub _ _).trans
    exact (add_le_add h₁ h₂).trans (by rw [← add_div]; norm_num)

noncomputable def dev (Y Q a i j : ℕ) :=
  ∑ d ∈ Icc 1 Y, wt d * fluct Q d a i j

theorem tri_sum {α : Type} (S : Finset α) (M : ℕ) (f : α → ℕ → ℕ → ℝ) :
    tri M (fun i j => ∑ x ∈ S, f x i j) = ∑ x ∈ S, tri M (f x) := by
  unfold tri
  simp_rw [sum_comm (s := range M) (t := S)]

theorem tri_product_sum {α : Type} (S : Finset α) (M : ℕ)
    (f g : α → ℕ → ℕ → ℝ) :
    tri M (fun i j => (∑ x ∈ S, f x i j) * (∑ y ∈ S, g y i j)) =
      ∑ xy ∈ S ×ˢ S, tri M (fun i j => f xy.1 i j * g xy.2 i j) := by
  rw [← tri_sum _ M (fun xy : α × α => fun i j => f xy.1 i j*g xy.2 i j)]
  simp only [sum_product,sum_mul]
  simp only [mul_sum]

noncomputable def deltaHit (Q g a b : ℕ) := hit g a b - hit (g.gcd Q) a b

theorem weighted_cov {Y d e : ℕ} (hd : d ∈ Icc 1 Y) (he : e ∈ Icc 1 Y)
    (M Q a b : ℕ) :
    tri M (fun i j => wt d*fluct Q d a i j * (wt e*fluct Q e b i j)) ≤
      wt d * wt e * ((M:ℝ)^2*deltaHit Q (d.gcd e) a b) + 4*(Y:ℝ)^2 := by
  obtain ⟨hd,hd'⟩ := mem_Icc.mp hd
  obtain ⟨he,he'⟩ := mem_Icc.mp he
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hp' : 0 < (e:ℝ) := by exact_mod_cast he
  simp_rw [mul_mul_mul_comm (wt d) _ (wt e)]
  rw [tri_mul]
  apply le_add_of_sub_left_le
  rw [← mul_sub,deltaHit]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul]
  apply (mul_le_mul (mul_le_mul (abs_wt d) (abs_wt e) (abs_nonneg _) (by positivity))
    (covariance hd he Q M a b) (abs_nonneg _) (by positivity)).trans
  calc
    _ = 4*((d:ℝ)*e) := by field_simp
    _ ≤ _ := by rw [sq]; gcongr

theorem dev_pair (M Y Q a b : ℕ) :
    tri M (fun i j => dev Y Q a i j * dev Y Q b i j) ≤
      (∑ g ∈ Icc 1 Y, coeff Y g * ((M:ℝ)^2*deltaHit Q g a b)) + 4*(Y:ℝ)^4 := by
  unfold dev
  rw [tri_product_sum _ _ (fun d i j => wt d * fluct Q d a i j)
    (fun e i j => wt e * fluct Q e b i j)]
  apply le_trans (sum_le_sum (s := grid Y)
    (fun de h => weighted_cov (mem_product.mp h).1 (mem_product.mp h).2 M Q a b))
  rw [sum_add_distrib,sum_gcd Y (fun g => (M:ℝ)^2*deltaHit Q g a b)]
  rw [sum_const,grid,card_product,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

def offset (t b k : ℕ) := (shift t (b+216*k)-shift t b)/9

theorem offset_eq (t b k : ℕ) :
    shift t (b+216*k) = shift t b+9*offset t b k := by
  have h : b+216*k ≡ b [MOD 9] := by unfold Nat.ModEq; omega
  have he := shift_mod t h
  have hl : shift t b ≤ shift t (b+216*k) := by unfold shift; gcongr <;> omega
  unfold Nat.ModEq at he
  unfold offset
  omega

theorem offset_congr {t b g k l : ℕ} (h : offset t b k ≡ offset t b l [MOD g]) :
    shift t (b+216*k) ≡ shift t (b+216*l) [MOD g] := by
  rw [offset_eq,offset_eq]
  exact (h.mul_left _).add_left _

theorem offset_det {t b g i j k l : ℕ}
    (hj : offset t b j ≡ offset t b i [MOD g])
    (hk : offset t b k ≡ offset t b i [MOD g])
    (hl : offset t b l ≡ offset t b i [MOD g]) :
    (g : ℤ) ∣ 2*216^3*((j:ℤ)-i)*(k-i:ℤ)*(l-i:ℤ)*(k-j:ℤ)*(l-j:ℤ)*(l-k:ℤ) := by
  have h₁ := dvd_mul_of_dvd_left (Nat.modEq_iff_dvd.mp (offset_congr hl).symm)
    (((j:ℤ)-i)*(k-i:ℤ)*(k-j:ℤ))
  have h₂ := dvd_mul_of_dvd_left (Nat.modEq_iff_dvd.mp (offset_congr hk).symm)
    (((j:ℤ)-i)*(l-i:ℤ)*(l-j:ℤ))
  have h₃ := dvd_mul_of_dvd_left (Nat.modEq_iff_dvd.mp (offset_congr hj).symm)
    (((k:ℤ)-i)*(l-i:ℤ)*(l-k:ℤ))
  convert dvd_add (dvd_sub h₁ h₂) h₃ using 1 <;> try rfl
  unfold shift
  push_cast
  ring

theorem block_diff {i j s : ℕ} (hs : 0 < s) (h : 32*i/s = 32*j/s) :
    32*((i:ℤ)-j).natAbs < s := by
  have := Nat.div_add_mod (32*i) s
  rw [h] at this
  have h₀ := Nat.div_add_mod (32*j) s
  have h₁ := Nat.mod_lt (32*i) hs
  have h₂ := Nat.mod_lt (32*j) hs
  omega

theorem offset_fiber {t b g : ℕ} (hg : 0 < g) (K u r : ℕ) :
    ((range K).filter (fun i => offset t b i ≡ u [MOD g] ∧ 32*i/block g = r)).card ≤ 3 := by
  by_contra! h
  obtain ⟨i,j,k,l,hi,hj,hk,hl,ij,ik,il,jk,jl,kl⟩ := three_lt_card_iff.mp h
  simp only [mem_filter] at hi hj hk hl
  have hd := offset_det (hj.2.1.trans hi.2.1.symm) (hk.2.1.trans hi.2.1.symm)
    (hl.2.1.trans hi.2.1.symm)
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  simp only [Int.natAbs_mul,Int.natAbs_natCast,show (2:ℤ).natAbs = 2 by decide,
    show ((216:ℤ)^3).natAbs = 216^3 by decide] at hd'
  have hp := Nat.le_of_dvd (by repeat' first | decide | apply Nat.mul_pos | omega) hd'
  obtain ⟨hs,hg',_⟩ := block_bounds hg
  have h₁ := block_diff hs (hj.2.2.trans hi.2.2.symm)
  have h₂ := block_diff hs (hk.2.2.trans hi.2.2.symm)
  have h₃ := block_diff hs (hl.2.2.trans hi.2.2.symm)
  have h₄ := block_diff hs (hk.2.2.trans hj.2.2.symm)
  have h₅ := block_diff hs (hl.2.2.trans hj.2.2.symm)
  have h₆ := block_diff hs (hl.2.2.trans hk.2.2.symm)
  have hlt := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁.le h₂.le)
    (Nat.mul_le_mul h₃.le h₄.le)) (Nat.mul_le_mul h₅.le h₆.le)
  linarith only [hp,hlt,hg',hg]

theorem offset_count {g K : ℕ} (hg : 0 < g) (hK : g ≤ K^6) (t b u : ℕ) :
    block g * ((range K).filter fun i => offset t b i ≡ u [MOD g]).card ≤ 99*K := by
  obtain ⟨hs,hg',_⟩ := block_bounds hg
  have hsk : block g ≤ K := (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp (hg'.trans hK)
  let A := (range K).filter fun i => offset t b i ≡ u [MOD g]
  let f := fun i => 32*i/block g
  have hm : Set.MapsTo f A (range (f K+1)) := by
    intro i hi
    have := mem_range.mp (mem_filter.mp hi).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : 32*i ≤ 32*K)))
  have hc : A.card ≤ (f K+1)*3 := by
    rw [card_eq_sum_card_fiberwise hm]
    apply le_trans (b := ∑ _ ∈ range (f K+1), 3)
    · apply sum_le_sum
      intro r _
      simp only [A,f,filter_filter]
      exact offset_fiber hg K u r
    · simp
  apply (Nat.mul_le_mul_left (block g) hc).trans
  unfold f
  linarith only [Nat.mul_div_le (32*K) (block g),hsk]

theorem block_mono {d e : ℕ} (h : d ≤ e) : block d ≤ block e := by
  unfold block
  exact Nat.pow_le_pow_right (by decide) (Nat.log_mono_right h)

theorem hit_bound {g h K : ℕ} (hh : 0 < h) (hhg : h ≤ g) (hK : g ≤ K^6) (t b u : ℕ) :
    ∑ i ∈ range K, hit h (offset t b i) u ≤ 6336*(K:ℝ)*block g^5 := by
  simp only [hit,← sum_filter,sum_const,nsmul_eq_mul]
  norm_cast
  let C := ((range K).filter fun i => offset t b i ≡ u [MOD h]).card
  have hc : block h*C ≤ 99*K := offset_count hh (hhg.trans hK) t b u
  have hs := (block_bounds hh).2.2
  calc
    _ ≤ C * (64*block h^6) := Nat.mul_le_mul_left C hs.le
    _ = 64*(block h*C)*block h^5 := by ring
    _ ≤ 64*(99*K)*block g^5 := by gcongr; exact block_mono hhg
    _ = _ := by ring

noncomputable def blockWt (g : ℕ) : ℝ := (block g:ℝ)^5 / (g:ℝ)^2

theorem blockWt_sum (r : ℕ) :
    ∑ g ∈ Ico (64^r) (64^(r+1)), blockWt g ≤ 64*((1:ℝ)/2)^r := by
  have hp : (0:ℝ) < 2^r := by positivity
  calc
    _ ≤ ∑ _g ∈ Ico (64^r) (64^(r+1)), 1/((2:ℝ)^r)^7 := by
      apply sum_le_sum
      intro g hg
      obtain ⟨hl,hu⟩ := mem_Ico.mp hg
      unfold blockWt block
      rw [Nat.log_eq_of_pow_le_of_lt_pow hl hu]
      push_cast
      have h : ((2:ℝ)^r)^6 ≤ g := by
        rw [← pow_mul,mul_comm, pow_mul,show (2:ℝ)^6=64 by norm_num]
        exact_mod_cast hl
      calc
        _ ≤ ((2:ℝ)^r)^5 / (((2:ℝ)^r)^6)^2 := by gcongr
        _ = _ := by field_simp
    _ ≤ (64:ℝ)^(r+1)*(1/(2^r)^7) := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
      gcongr
      exact_mod_cast Nat.sub_le _ _
    _ = _ := by
      rw [pow_succ,show (64:ℝ) = 2^6 by norm_num,← pow_mul, mul_comm 6,
        pow_mul,div_pow,one_pow]
      field_simp

theorem blockWt_interval (r m : ℕ) :
    ∑ g ∈ Ico (64^r) (64^(r+m)), blockWt g ≤
      128*(((1:ℝ)/2)^r-(1/2)^(r+m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc,← sum_Ico_consecutive _ (Nat.pow_le_pow_right (by decide)
      (Nat.le_add_right r m)) (Nat.pow_le_pow_right (by decide) (by omega))]
    apply (add_le_add ih (blockWt_sum (r+m))).trans
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem blockWt_tail (r Y : ℕ) :
    ∑ g ∈ (Icc 1 Y).filter (64^r ≤ ·), blockWt g ≤ 128*((1:ℝ)/2)^r := by
  let m := Nat.log 64 Y+1
  have hm : Y < 64^(r+m) := (Nat.lt_pow_succ_log_self (by decide : 1 < 64) Y).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  apply le_trans _ ((blockWt_interval r m).trans (by gcongr; exact sub_le_self _ (by positivity)))
  apply sum_le_sum_of_subset_of_nonneg
  · intro g hg
    obtain ⟨h,h'⟩ := mem_filter.mp hg
    exact mem_Ico.mpr ⟨h',((mem_Icc.mp h).2.trans_lt hm)⟩
  · intros; unfold blockWt; positivity


theorem delta_sum {g K : ℕ} (hg : 0 < g) (hK : g ≤ K^6) (Q t b : ℕ) :
    |∑ kl ∈ range K ×ˢ range K, deltaHit Q g (offset t b kl.1) (offset t b kl.2)| ≤
      6336*(K:ℝ)^2*block g^5 := by
  have h (h : ℕ) (hh : 0 < h) (hl : h ≤ g) :
      ∑ kl ∈ range K ×ˢ range K, hit h (offset t b kl.1) (offset t b kl.2) ≤
        6336*(K:ℝ)^2*block g^5 := by
    rw [sum_product,sum_comm]
    apply (sum_le_sum fun j _ => hit_bound hh hl hK t b (offset t b j)).trans
    rw [sum_const,card_range,nsmul_eq_mul]
    exact le_of_eq (by ring)
  simp only [deltaHit,sum_sub_distrib]
  apply abs_sub_le_iff.mpr
  constructor
  · exact (sub_le_self _ (sum_nonneg fun _ _ => hit_nonneg _ _ _)).trans (h _ hg le_rfl)
  · exact (sub_le_self _ (sum_nonneg fun _ _ => hit_nonneg _ _ _)).trans
      (h _ (Nat.gcd_pos_of_pos_left _ hg) (Nat.gcd_le_left _ hg))

theorem variance_term {g K Y Q r : ℕ} (hg : g ∈ Icc 1 Y) (hK : Y ≤ K^6)
    (hQ : ∀ h, 0 < h → h < 64^r → h ∣ Q) (M t b : ℕ) :
    (∑ kl ∈ range K ×ˢ range K, coeff Y g *
      ((M:ℝ)^2*deltaHit Q g (offset t b kl.1) (offset t b kl.2))) ≤
      if 64^r ≤ g then 101376*(K:ℝ)^2*M^2*blockWt g else 0 := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hg
  split
  · rw [← mul_sum,← mul_sum]
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (M:ℝ))]
    apply (mul_le_mul (coeff_bound Y g hl hu) (mul_le_mul_of_nonneg_left
      (delta_sum hl (hu.trans hK) Q t b) (sq_nonneg _)) (by positivity) (by positivity)).trans
    unfold blockWt
    exact le_of_eq (by ring)
  · rename_i h
    simp [deltaHit,Nat.gcd_eq_left (hQ g hl (by omega))]


theorem variance {K Y Q r : ℕ} (hK : Y ≤ K^6)
    (hQ : ∀ h, 0 < h → h < 64^r → h ∣ Q) (M t b : ℕ) :
    tri M (fun i j => (∑ k ∈ range K, dev Y Q (offset t b k) i j)^2) ≤
      (K:ℝ)^2*(4*(Y:ℝ)^4 + 12976128*(M:ℝ)^2*(1/2)^r) := by
  simp only [sq (∑ _ ∈ _, _)]
  rw [tri_product_sum _ M (fun k => dev Y Q (offset t b k))
    (fun k => dev Y Q (offset t b k))]
  apply (sum_le_sum (fun kl _ => dev_pair M Y Q (offset t b kl.1) (offset t b kl.2))).trans
  rw [sum_add_distrib,sum_const,card_product,card_range,nsmul_eq_mul,Nat.cast_mul,sum_comm]
  apply le_trans (add_le_add
    (sum_le_sum (fun g hg => variance_term hg hK hQ M t b)) le_rfl)
  rw [← sum_filter,← mul_sum]
  apply (add_le_add (mul_le_mul_of_nonneg_left (blockWt_tail r Y) (by positivity)) le_rfl).trans
  exact le_of_eq (by ring)


open Finset Filter Topology

theorem series_limit :
    ∃ L : ℝ, 1/2 ≤ L ∧ Tendsto seriesSum atTop (𝓝 L) := by
  have hc : CauchySeq seriesSum := by
    rw [Metric.cauchySeq_iff']
    intro ε he
    obtain ⟨N,hN⟩ := exists_nat_gt (2/ε)
    refine ⟨N,fun n hn => ?_⟩
    rw [dist_comm,Real.dist_eq]
    apply (series_diff hn).trans_lt
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ he] at hN
    linarith
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨L,le_of_tendsto_of_tendsto tendsto_const_nhds hL
    ((eventually_ge_atTop 1).mono fun _ h => series_pos h),hL⟩

noncomputable def loc (Y Q u : ℕ) :=
  ∑ d ∈ Icc 1 Y, wt d * hit (d.gcd Q) u 0

theorem loc_one (Y u : ℕ) : loc Y 1 u = seriesSum Y := by
  simp [loc,seriesSum,hit,Nat.modEq_zero_iff_dvd]

theorem loc_mod (Y Q u : ℕ) : loc Y Q (u%Q) = loc Y Q u := by
  unfold loc
  apply sum_congr rfl
  intro d _
  simp only [hit,Nat.ModEq,Nat.mod_mod_of_dvd u (Nat.gcd_dvd_right d Q)]
  rfl

theorem loc_div {p R u : ℕ} (hc : p.Coprime R) (hu : p ∣ u) (Y : ℕ) :
    loc Y R (u/p) = loc Y R u := by
  unfold loc
  apply sum_congr rfl
  intro d _
  have h : (d.gcd R) ∣ u/p ↔ (d.gcd R) ∣ u := by
    refine ⟨fun h => h.trans (Nat.div_dvd_of_dvd hu),fun h => ?_⟩
    apply (hc.symm.of_dvd_left (Nat.gcd_dvd_right d R)).dvd_of_dvd_mul_left
    rwa [Nat.mul_div_cancel' hu]
  simp only [hit,Nat.modEq_zero_iff_dvd,h]

theorem loc_multiple {p : ℕ} (hp : 0 < p) (Y Q u : ℕ) :
    (∑ d ∈ Icc 1 Y with p ∣ d, wt d * hit (d.gcd (p*Q)) u 0) =
      if p ∣ u then (chi p:ℝ) * loc (Y/p) Q (u/p) else 0 := by
  rw [sum_multiples hp]
  simp only [Nat.gcd_mul_left,wt_mul,hit,Nat.modEq_zero_iff_dvd]
  split
  · rename_i hu
    rw [loc,mul_sum]
    apply sum_congr rfl
    intro d _
    simp only [hit,Nat.modEq_zero_iff_dvd,Nat.dvd_div_iff_mul_dvd hu,Nat.cast_mul]
    split
    · have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
      unfold wt
      field_simp
    · ring
  · rename_i hu
    apply sum_eq_zero
    intro d _
    rw [if_neg (fun h => hu (dvd_of_mul_right_dvd h)),mul_zero]


theorem loc_step {p R : ℕ} (hp : p.Prime) (hc : p.Coprime R) (Y u e : ℕ) :
    loc Y (p^(e+1)*R) u = loc Y R u - wt p * loc (Y/p) R u +
      (if p ∣ u then (chi p:ℝ) * loc (Y/p) (p^e*R) (u/p) else 0) := by
  have h₁ : (∑ d ∈ Icc 1 Y with p ∣ d, wt d * hit (d.gcd R) u 0) =
      wt p * loc (Y/p) R u := by
    rw [sum_multiples hp.pos,loc,mul_sum]
    simp only [wt_mul,hc.gcd_mul_left_cancel,mul_assoc]
  have h₂ : (∑ d ∈ Icc 1 Y with ¬p ∣ d, wt d * hit (d.gcd (p^(e+1)*R)) u 0) =
      ∑ d ∈ Icc 1 Y with ¬p ∣ d, wt d * hit (d.gcd R) u 0 := by
    apply sum_congr rfl
    intro d hd
    have hc' := (hp.coprime_iff_not_dvd.mpr (mem_filter.mp hd).2).pow_left (e+1)
    rw [Nat.gcd_comm d _,hc'.gcd_mul_left_cancel,Nat.gcd_comm R]
  unfold loc at *
  rw [← sum_filter_add_sum_filter_not _ (p ∣ ·), h₂,pow_succ',mul_assoc p _ R,
    loc_multiple hp.pos,← h₁,← sum_filter_add_sum_filter_not (Icc 1 Y) (p ∣ ·)
      (fun d => wt d * hit (d.gcd R) u 0)]
  unfold loc
  ring

theorem div_limit {p : ℕ} (hp : 0 < p) : Tendsto (· / p) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  exact (eventually_ge_atTop (b*p)).mono fun _ h => (Nat.le_div_iff_mul_le hp).mpr h

theorem wt_bound {p : ℕ} (hp : p.Prime) :
    0 ≤ 1-1/(p:ℝ) ∧ 1-1/(p:ℝ) ≤ 1-wt p := by
  have h : (1:ℝ) ≤ p := by exact_mod_cast hp.pos
  exact ⟨sub_nonneg.mpr (div_le_self (by norm_num) h),
    sub_le_sub_left ((le_abs_self _).trans (abs_wt _)) _⟩


theorem loc_pow_limit {p R : ℕ} (hp : p.Prime) (hc : p.Coprime R) (e u : ℕ)
    {L : ℝ} (hL : Tendsto (fun Y => loc Y R u) atTop (𝓝 L)) :
    ∃ c : ℝ, 0 ≤ c ∧ (chi p = -1 → c ≤ 1-wt p) ∧
      (¬ p ∣ u → 1-1/(p:ℝ) ≤ c) ∧
      Tendsto (fun Y => loc Y (p^e*R) u) atTop (𝓝 (c*L)) := by
  obtain ⟨hl,hu⟩ := wt_bound hp
  induction e generalizing u with
  | zero =>
    refine ⟨1,by norm_num,?_,fun _ => sub_le_self _ (by positivity),by simpa using hL⟩
    intro h
    simp only [wt,h,Int.cast_neg,Int.cast_one,neg_div,sub_neg_eq_add]
    exact le_add_of_nonneg_right (by positivity)
  | succ e ih =>
    have ht : Tendsto (fun Y => loc Y R u - wt p * loc (Y/p) R u)
        atTop (𝓝 ((1-wt p)*L)) := by
      rw [sub_mul,one_mul]
      exact hL.sub ((hL.comp (div_limit hp.pos)).const_mul _)
    by_cases h : p ∣ u
    · have h' : Tendsto (fun Y => loc Y R (u/p)) atTop (𝓝 L) := by
        simp_rw [loc_div hc h]
        exact hL
      obtain ⟨c,hc₀,hc₁,_,hc₂⟩ := ih (u/p) h'
      refine ⟨1-wt p+(chi p:ℝ)*c,?_,?_,fun hn => (hn h).elim,?_⟩
      · by_cases hh : chi p = -1
        · push_cast [hh]
          linarith [hc₁ hh]
        · have hnn : (0:ℝ) ≤ (chi p:ℝ) := by
            rw [chi_value] at hh ⊢
            split_ifs at hh ⊢ <;> norm_num at *
          exact add_nonneg (hl.trans hu) (mul_nonneg hnn hc₀)
      · intro hh
        push_cast [hh]
        linarith
      · simp_rw [loc_step hp hc,if_pos h]
        rw [add_mul,mul_assoc (chi p:ℝ)]
        exact ht.add ((hc₂.comp (div_limit hp.pos)).const_mul _)
    · refine ⟨1-wt p,hl.trans hu,fun _ => le_rfl,fun _ => hu,?_⟩
      simp_rw [loc_step hp hc,if_neg h,add_zero]
      exact ht


noncomputable def unitWeight (Q : ℕ) := ∏ p ∈ Q.primeFactors, (1-1/(p:ℝ))

theorem unitWeight_nonneg (Q : ℕ) : 0 ≤ unitWeight Q :=
  prod_nonneg fun _ hp => (wt_bound (Nat.prime_of_mem_primeFactors hp)).1

theorem loc_limit {Q : ℕ} (hQ : 0 < Q) (u : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ (Q.Coprime u → unitWeight Q / 2 ≤ L) ∧
      Tendsto (fun Y => loc Y Q u) atTop (𝓝 L) := by
  induction Q using Nat.strong_induction_on with
  | h Q ih =>
    by_cases h : Q = 1
    · subst Q
      obtain ⟨L,hL,ht⟩ := series_limit
      exact ⟨L,by linarith,fun _ => by simpa [unitWeight] using hL,by simpa [loc_one] using ht⟩
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    let e := Q.factorization p
    let R := Q/p^e
    have he : 0 < e := hp.factorization_pos_of_dvd hQ.ne' hd
    have hc : p.Coprime R := Nat.coprime_ordCompl hp hQ.ne'
    have hr : 0 < R := Nat.ordCompl_pos p hQ.ne'
    have hf : p^e*R = Q := Nat.ordProj_mul_ordCompl_eq_self Q p
    have hu : R < Q := by
      have h₀ : 1 < p^e := one_lt_pow₀ hp.one_lt he.ne'
      nlinarith
    obtain ⟨A,ha,ha',ht⟩ := ih R hu hr
    obtain ⟨c,hc₀,_,hc₁,hc₂⟩ := loc_pow_limit hp hc e u ht
    rw [hf] at hc₂
    refine ⟨c*A,mul_nonneg hc₀ ha,?_,hc₂⟩
    intro hcop
    have hc' := hp.coprime_iff_not_dvd.mp (hcop.of_dvd_left hd)
    have hr' := hcop.of_dvd_left (show R ∣ Q from ⟨p^e,by rw [mul_comm,hf]⟩)
    have heq : unitWeight Q = (1-1/(p:ℝ))*unitWeight R := by
      conv => lhs; rw [← hf]
      unfold unitWeight
      rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hr.ne',
        Nat.primeFactors_prime_pow he.ne' hp,singleton_union,prod_insert]
      exact fun hm => (hp.coprime_iff_not_dvd.mp hc) (Nat.dvd_of_mem_primeFactors hm)
    rw [heq,mul_div_assoc]
    exact mul_le_mul (hc₁ hc') (ha' hr') (div_nonneg (unitWeight_nonneg R) (by norm_num)) hc₀

theorem loc_uniform {Q : ℕ} (hQ : 0 < Q) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ Y in atTop, ∀ u, (if Q.Coprime u then unitWeight Q / 2 else 0) ≤ loc Y Q u + δ := by
  have he : ∀ᶠ Y in atTop, ∀ v ∈ Set.Iio Q,
      (if Q.Coprime v then unitWeight Q / 2 else 0) ≤ loc Y Q v + δ := by
    rw [eventually_all_finite (Set.finite_Iio Q)]
    intro v _
    obtain ⟨L,hl,hu,ht⟩ := loc_limit hQ v
    filter_upwards [ht.eventually (Ioi_mem_nhds (show L-δ < L by linarith))] with Y hy
    change L-δ < loc Y Q v at hy
    split
    · rename_i h
      linarith [hu h]
    · linarith
  filter_upwards [he] with Y hY u
  have h := hY (u%Q) (Nat.mod_lt _ hQ)
  rw [loc_mod] at h
  have heq : Q.Coprime (u%Q) ↔ Q.Coprime u := by
    unfold Nat.Coprime
    rw [Nat.gcd_comm Q _,← Nat.gcd_rec]
  simpa only [heq] using h


theorem layer_lower {P : ℕ} {T : Finset ℕ} {w : ℕ → ℝ} (hP : 2 ≤ P)
    (ht : ∀ p ∈ T, Nat.Prime p ∧ P.sqrt < p ∧ p ≤ P)
    (hw : ∀ p ∈ T, 0 ≤ w p ∧ w p ≤ 3/5 ∧ w p ≤ 3/(p:ℝ)) :
    ((1:ℝ)/2)^156 ≤ ∏ p ∈ T, (1-w p) := by
  have h := sieve_weight (S := T) (ρ := w) (fun p hp => ⟨(hw p hp).1,(hw p hp).2.1⟩)
    (prime_mass hP ht fun p hp => (hw p hp).2.2)
  rw [div_pow,one_pow,div_le_iff₀' (by positivity)]
  exact (one_le_prod fun p hp => by linarith [(hw p hp).1]).trans h

def level (j : ℕ) := 2^(2^j : ℕ)

noncomputable def floorWt (j : ℕ) := ((1:ℝ)/2)^(156*(j+1))

theorem level_ge (j : ℕ) : 2 ≤ level j := by
  exact Nat.le_self_pow (by positivity) _

theorem product_lower {T : Finset ℕ} {w : ℕ → ℝ} {j : ℕ}
    (ht : ∀ p ∈ T, Nat.Prime p ∧ p ≤ level j)
    (hw : ∀ p ∈ T, 0 ≤ w p ∧ w p ≤ 3/5 ∧ w p ≤ 3/(p:ℝ)) :
    floorWt j ≤ ∏ p ∈ T, (1-w p) := by
  induction j generalizing T with
  | zero =>
    apply layer_lower (level_ge 0) _ hw
    exact fun p hp => ⟨(ht p hp).1,lt_of_le_of_lt (by norm_num [level,Nat.sqrt_le] : (level 0).sqrt ≤ 1) (ht p hp).1.one_lt,(ht p hp).2⟩
  | succ j ih =>
    let L := T.filter (· ≤ level j)
    let U := T \ L
    have hl : L ⊆ T := filter_subset _ _
    have hu : U ⊆ T := sdiff_subset
    have hd : Disjoint L U := disjoint_sdiff_self_right
    have he : L ∪ U = T := union_sdiff_of_subset hl
    have h₁ := ih (T := L) (fun p hp => ⟨(ht p (hl hp)).1,(mem_filter.mp hp).2⟩)
      fun p hp => hw p (hl hp)
    have h₂ : ((1:ℝ)/2)^156 ≤ ∏ p ∈ U, (1-w p) := by
      apply layer_lower (level_ge (j+1)) _ (fun p hp => hw p (hu hp))
      intro p hp
      obtain ⟨hpt,hn⟩ := mem_sdiff.mp hp
      refine ⟨(ht p hpt).1,?_,(ht p hpt).2⟩
      have heq : (level (j+1)).sqrt = level j := by
        unfold level
        rw [pow_succ,pow_mul,sq,Nat.sqrt_eq]
      rw [heq]
      exact lt_of_not_ge fun hc => hn (mem_filter.mpr ⟨hpt,hc⟩)
    rw [← he,prod_union hd,show floorWt (j+1) = floorWt j * ((1:ℝ)/2)^156 by
      unfold floorWt; rw [Nat.mul_add 156 (j+1),mul_one,pow_add]]
    exact mul_le_mul h₁ h₂ (by positivity) ((show 0 ≤ floorWt j by unfold floorWt; positivity).trans h₁)

theorem unitWeight_lower (j : ℕ) : floorWt j ≤ unitWeight (level j).factorial := by
  apply product_lower
  · intro p hp
    obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp hp
    exact ⟨h₁,h₁.dvd_factorial.mp h₂⟩
  · intro p hp
    have h : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact ⟨by positivity,(div_le_div_of_nonneg_left (by norm_num) (by norm_num) h).trans
      (by norm_num),by gcongr; norm_num⟩


def allowed (j n t b K : ℕ) :=
  misses (badSets (forbidden n t b) K) (range K) ((level j).primesLE.filter (5 ≤ ·))

theorem allowed_lower {j K : ℕ} (hK : level j^1600 ≤ K) (n t b : ℕ) :
    (K:ℝ)*floorWt j/2 ≤ (allowed j n t b K).card := by
  let S := (level j).primesLE.filter (5 ≤ ·)
  let R := forbidden n t b
  have hs (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 5 ≤ p ∧ p ≤ level j := by
    obtain ⟨hp,hge⟩ := mem_filter.mp hp
    exact ⟨(Nat.mem_primesLE.mp hp).2,hge,(Nat.mem_primesLE.mp hp).1⟩
  have h₁ (p : ℕ) (hp : p ∈ S) : 0 ≤ masses R p ∧ masses R p ≤ 3/(p : ℝ) := by
    unfold masses R
    refine ⟨by positivity,div_le_div_of_nonneg_right ?_ (by positivity)⟩
    exact_mod_cast forbidden_card n t b (hs p hp).1 (hs p hp).2.1
  have hk1 : level j^(4*400) ≤ K := by rw [show (4:ℕ)*400 = 1600 by decide]; exact hK
  have h := lower_sieve (level_ge j) (by decide : 400 ≤ 400) (by positivity : (0:ℝ) ≤ K)
    hs h₁ (period_model (R := R) (fun p hp => (hs p hp).1)
      (fun p _ => filter_subset _ _) hk1)
  have h₂ : floorWt j ≤ ∏ p ∈ S, (1-masses R p) := by
    apply product_lower (fun p hp => ⟨(hs p hp).1,(hs p hp).2.2⟩)
    intro p hp
    have hge : (5:ℝ) ≤ p := by exact_mod_cast (hs p hp).2.1
    exact ⟨(h₁ p hp).1,(h₁ p hp).2.trans (by gcongr),(h₁ p hp).2⟩
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) K)
  have h₄ := mul_le_mul_of_nonneg_left (show ((1:ℝ)/2)^400 ≤ 1/2 by
    exact pow_le_of_le_one (by norm_num) (by norm_num) (by decide))
    ((show 0 ≤ (K:ℝ)*floorWt j by unfold floorWt; positivity).trans h₃)
  unfold allowed
  change _ ≤ ((misses (badSets R K) (range K) S).card:ℝ)
  have hh := (abs_le.mp (h.trans h₄)).1
  linarith only [hh,h₃]

theorem allowed_coprime {j n t b K k m : ℕ} (hk : k ∈ allowed j n t b K)
    (he : 2*n = shift t (b+216*k)+9*m) (h₈ : split8 m) (h₃ : m % 3 ≠ 0) :
    (level j).factorial.Coprime m := by
  obtain ⟨h₀,hk'⟩ := mem_filter.mp hk
  apply Nat.coprime_of_dvd
  intro p hp hd hpm
  have hge : 5 ≤ p := by
    have hlo := hp.two_le
    by_contra! hc
    interval_cases p
    · unfold split8 at h₈
      omega
    · omega
    · exact (by decide : ¬ Nat.Prime 4) hp
  apply hk' p (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp.dvd_factorial.mp hd,hp⟩,hge⟩)
  refine mem_filter.mpr ⟨h₀,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),?_⟩⟩
  have hd' : b+216*k ≡ b+216*(k%p) [MOD p] :=
    ((show k ≡ k%p [MOD p] from (Nat.mod_mod _ _).symm).mul_left 216).add_left b
  have hzero : 9*m ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hpm 9)
  rw [he]
  simpa only [Nat.add_zero] using (shift_mod t hd').add hzero


noncomputable def gain (j : ℕ) := (floorWt j)^2/8

theorem gain_pos (j : ℕ) : 0 < gain j := by unfold gain floorWt; positivity

def family (n t b K : ℕ) : Prop := ∀ k ∈ range K,
    let m := residual n t (b+216*k)
    2*n = shift t (b+216*k) + 9*m ∧ split8 m ∧ m % 3 ≠ 0 ∧ score m = 0

theorem loc_lower (j : ℕ) :
    ∀ᶠ Y in atTop, ∀ n t b K, level j^1600 ≤ K → family n t b K →
      (K:ℝ)*gain j ≤ ∑ k ∈ range K, loc Y (level j).factorial (residual n t (b+216*k)) := by
  filter_upwards [loc_uniform (Nat.factorial_pos (level j)) (gain_pos j)] with Y hY
  intro n t b K hk hf
  let Q := (level j).factorial
  let m := fun k => residual n t (b+216*k)
  let A := allowed j n t b K
  have hsub : A ⊆ range K := filter_subset _ _
  have hp : 0 < floorWt j := by unfold floorWt; positivity
  have he : (K:ℝ)*gain j*2 ≤ ∑ k ∈ range K, (loc Y Q (m k)+gain j) := by
    calc
      _ = (K:ℝ)*floorWt j/2 * (floorWt j/2) := by unfold gain; ring
      _ ≤ (A.card:ℝ)*(floorWt j/2) := by gcongr; exact allowed_lower hk n t b
      _ = ∑ _ ∈ A, floorWt j/2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ k ∈ A, (loc Y Q (m k)+gain j) := by
        apply sum_le_sum
        intro k ha
        obtain ⟨he,h₈,h₃,_⟩ := hf k (hsub ha)
        have h := hY (m k)
        rw [if_pos (allowed_coprime ha he h₈ h₃)] at h
        exact (div_le_div_of_nonneg_right (unitWeight_lower j) (by norm_num : (0:ℝ) ≤ 2)).trans h
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro k _ _
        apply le_trans _ (hY (m k))
        split
        · exact div_nonneg (unitWeight_nonneg _) (by norm_num)
        · exact le_rfl
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at he
  change _ ≤ ∑ k ∈ range K, loc Y Q (m k)
  linarith

theorem common_cut {u m H Y : ℕ} (hu : 2*H^2 ≤ u) (hm : m ≤ u) (hd : u < m+H)
    (hy : Y < 2*H) (h₈ : split8 m) :
    score m = partialScore m Y + partialScore m (u/(Y+1)) := by
  rw [score_hyperbola h₈ Y]
  unfold partialScore
  congr 2
  ext d
  simp only [mem_filter,Nat.le_div_iff_mul_le (Nat.succ_pos Y)]
  constructor
  · exact fun h => ⟨h.1,h.2.trans hm⟩
  rintro ⟨h,h'⟩
  refine ⟨h,?_⟩
  by_contra! hlt
  have hge : H ≤ d := by
    by_contra! hdh
    have h₁ := Nat.mul_le_mul (show d+1 ≤ H by omega) (show Y+1 ≤ 2*H by omega)
    have h₂ := Nat.mul_le_mul (show d ≤ d+1 by omega) (show Y+1 ≤ 2*H by omega)
    nlinarith
  have hz := Nat.dvd_sub (dvd_mul_right d (Y+1)) (Nat.mem_divisors.mp h).1
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hz
  omega


theorem hit_translate (d a m l : ℕ) :
    hit d (l+(m+a)) (l+a) = hit d m 0 := by
  have he : l+(m+a) ≡ l+a [MOD d] ↔ m ≡ 0 [MOD d] := by
    rw [show l+(m+a) = m+(l+a) by omega]
    constructor
    · intro h
      exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl (l+a)) (by simpa using h)
    · intro h
      simpa using h.add_right (l+a)
  simp only [hit,he]

theorem partialScore_wt {m : ℕ} (hm : 0 < m) (Y : ℕ) :
    (partialScore m Y:ℝ) = ∑ d ∈ Icc 1 Y, wt d * hit d m 0 := by
  have he : (m.divisors.filter (· ≤ Y)) = (Icc 1 Y).filter (· ∣ m) := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm,h.2⟩,h.1.1⟩,
      fun h => ⟨⟨h.2,hm.ne'⟩,h.1.2⟩⟩
  rw [partialScore,he,Int.cast_sum,sum_filter]
  apply sum_congr rfl
  intro d hd
  simp only [hit,Nat.modEq_zero_iff_dvd,wt]
  split
  · have h : 0 < (d:ℝ) := by exact_mod_cast (mem_Icc.mp hd).1
    field_simp
  · simp

theorem dev_translate {m u a : ℕ} (hm : 0 < m) (hu : u = m+a) (Y Q l : ℕ) :
    dev Y Q a (l+u) l = (partialScore m Y:ℝ)-loc Y Q m := by
  rw [hu,partialScore_wt hm,loc,dev,← sum_sub_distrib]
  simp only [fluct,hit_translate,mul_sub]

def suitable (H n t b K : ℕ) : Prop :=
  family n t b K ∧ 2*H^2 ≤ residual n t b ∧ residual n t b ≤ 16*H^2 ∧
    ∀ k ∈ range K, offset t b k < H

theorem res_eq {n t b K : ℕ} (hf : family n t b K) {k : ℕ} (hk : k ∈ range K) :
    residual n t b = residual n t (b+216*k)+offset t b k := by
  have he := (hf k hk).1
  rw [offset_eq] at he
  conv => lhs; unfold residual
  omega

noncomputable def errSum (j K t b Y i l : ℕ) :=
  ∑ k ∈ range K, dev Y (level j).factorial (offset t b k) i l

theorem errSum_eq {H n t b K : ℕ} (hs : suitable H n t b K) (j Y l : ℕ) :
    errSum j K t b Y (l + residual n t b) l =
      (∑ k ∈ range K, (partialScore (residual n t (b+216*k)) Y:ℝ)) -
      ∑ k ∈ range K, loc Y (level j).factorial (residual n t (b+216*k)) := by
  rw [errSum,← sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  have h₈ := (hs.1 k hk).2.1
  unfold split8 at h₈
  exact dev_translate (by omega) (res_eq hs.1 hk) _ _ _


theorem companion_range {u H Y : ℕ} (hl : 2*H^2 ≤ u) (hu : u ≤ 16*H^2)
    (hy : Y ∈ Ico H (2*H)) : u/(Y+1) ∈ Icc H (16*H) := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hy
  rw [mem_Icc,Nat.le_div_iff_mul_le (Nat.succ_pos _)]
  constructor
  · nlinarith
  · exact Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans
      (show u ≤ 16*H*(Y+1) by nlinarith)) (Nat.succ_pos _)

theorem companion_gap {u H Y X : ℕ} (hl : 2*H^2 ≤ u) (hu : u ≤ 16*H^2)
    (hy : Y ∈ Ico H (2*H)) (_hx : X ∈ Ico H (2*H)) (he : u/(Y+1) = u/(X+1)) :
    X < Y+3 := by
  have h₀ := (mem_Icc.mp (companion_range hl hu hy)).1
  have h₁ := Nat.lt_div_mul_add (a := u) (Nat.succ_pos Y)
  have h₂ := Nat.div_mul_le_self u (X+1)
  rw [← he] at h₂
  have := (mem_Ico.mp hy).2
  by_contra! ha
  nlinarith

theorem companion_sum {u H : ℕ} (hl : 2*H^2 ≤ u) (hu : u ≤ 16*H^2)
    (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ Y ∈ Ico H (2*H), (f Y + f (u/(Y+1)))) ≤ 4 * ∑ Y ∈ Icc H (16*H), f Y := by
  let g (Y : ℕ) := u/(Y+1)
  have hg : ∀ Y ∈ Ico H (2*H), g Y ∈ Icc H (16*H) := fun _ => companion_range hl hu
  have hc (Z : ℕ) : ((Ico H (2*H)).filter (g · = Z)).card ≤ 3 := by
    rw [← card_range 3]
    apply card_le_card_of_injOn (· % 3)
    · intro y _
      exact mem_range.mpr (Nat.mod_lt y (by decide : 0 < 3))
    · intro y hy x hx he
      obtain ⟨hy,hy'⟩ := mem_filter.mp hy
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      have := companion_gap hl hu hy hx (hy'.trans hx'.symm)
      have := companion_gap hl hu hx hy (hx'.trans hy'.symm)
      dsimp at he
      omega
  rw [sum_add_distrib,show (4:ℝ) = 1+3 by norm_num,add_mul,one_mul,mul_sum]
  apply add_le_add
  · apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hf i)
    intro i hi
    rw [mem_Ico] at hi
    rw [mem_Icc]
    omega
  rw [← sum_fiberwise_of_maps_to hg (fun y => f (g y))]
  apply sum_le_sum
  intro z _
  calc
    _ = ∑ _ ∈ (Ico H (2*H)).filter (g · = z), f z :=
      sum_congr rfl fun _ h => congrArg f (mem_filter.mp h).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc z) (hf z)


noncomputable def energy (j K t b H i l : ℕ) :=
  ∑ Y ∈ Icc H (16*H), (errSum j K t b Y i l)^2

theorem energy_nonneg (j K t b H i l : ℕ) : 0 ≤ energy j K t b H i l :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem energy_lower (j : ℕ) :
    ∀ᶠ H in atTop, ∀ n t b K l, level j^1600 ≤ K → suitable H n t b K →
      (H:ℝ)*((K:ℝ)*gain j)^2 ≤ 2*energy j K t b H (l+residual n t b) l := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (loc_lower j)
  filter_upwards [eventually_ge_atTop N] with H hH
  intro n t b K l hk hs
  let u := residual n t b
  let E (Y : ℕ) := errSum j K t b Y (l+u) l
  have h (Y : ℕ) (hy : Y ∈ Ico H (2*H)) :
      2*((K:ℝ)*gain j)^2 ≤ (E Y)^2+(E (u/(Y+1)))^2 := by
    let Z := u/(Y+1)
    have hz := companion_range hs.2.1 hs.2.2.1 hy
    have h₁ := hN Y (hH.trans (mem_Ico.mp hy).1) n t b K hk hs.1
    have h₂ := hN Z (hH.trans (mem_Icc.mp hz).1) n t b K hk hs.1
    have he : E Y + E Z ≤ -(2*(K:ℝ)*gain j) := by
      let m (k : ℕ) := residual n t (b+216*k)
      have hadd : (∑ k ∈ range K, (partialScore (m k) Y:ℝ)) +
          ∑ k ∈ range K, (partialScore (m k) Z:ℝ) = 0 := by
        rw [← sum_add_distrib]
        apply sum_eq_zero
        intro k h
        have hr : u = m k + offset t b k := res_eq hs.1 h
        have hd := hs.2.2.2 k h
        obtain ⟨_,h₈,_,hz₀⟩ := hs.1 k h
        have hh := common_cut (u := u) (m := m k) hs.2.1 (by omega) (by omega)
          (mem_Ico.mp hy).2 h₈
        exact_mod_cast hh.symm.trans hz₀
      unfold E u
      rw [errSum_eq hs,errSum_eq hs]
      unfold m at hadd
      linarith only [hadd,h₁,h₂]
    have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (gain_pos j).le
    change _ ≤ (E Y)^2+(E Z)^2
    nlinarith only [sq_nonneg (E Y-E Z),mul_nonneg
      (show 0 ≤ -(2*(K:ℝ)*gain j)-(E Y+E Z) by linarith)
      (show 0 ≤ 2*(K:ℝ)*gain j-(E Y+E Z) by linarith)]
  have hc := (sum_le_sum h).trans (companion_sum hs.2.1 hs.2.2.1 (fun i => (E i)^2)
    (fun i => sq_nonneg _))
  rw [sum_const,Nat.card_Ico,show 2*H-H = H by omega,nsmul_eq_mul] at hc
  change _ ≤ 2*∑ Y ∈ Icc H (16*H), (E Y)^2
  linarith only [hc]


theorem cutoff_divides {j s : ℕ} (hs : 12*s ≤ 2^j) :
    ∀ h, 0 < h → h < 64^(2*s) → h ∣ (level j).factorial := by
  intro h hp hu
  apply Nat.dvd_factorial hp
  apply hu.le.trans
  rw [show (64:ℕ) = 2^6 by decide,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem energy_upper {j s H K : ℕ} (hs : 12*s ≤ 2^j) (hk : 16*H ≤ K^6)
    (hh : 0 < H) (t b : ℕ) :
    tri (2*(16*2^s*H^2)) (energy j K t b H) ≤
      1000000000000*(H:ℝ)^5*K^2 := by
  let M := 2*(16*2^s*H^2)
  have hm : (M:ℝ)^2*(1/2)^(2*s) = 1024*(H:ℝ)^4 := by
    unfold M
    push_cast
    rw [mul_comm 2 s,pow_mul,div_pow,one_pow]
    field_simp
    ring
  have h (Y : ℕ) (hy : Y ∈ Icc H (16*H)) :
      tri M (fun i l => (errSum j K t b Y i l)^2) ≤
        (K:ℝ)^2*(4*(16*(H:ℝ))^4 + 12976128*(1024*(H:ℝ)^4)) := by
    apply (variance ((mem_Icc.mp hy).2.trans hk) (cutoff_divides hs) M t b).trans
    rw [mul_assoc 12976128,hm]
    gcongr
    exact_mod_cast (mem_Icc.mp hy).2
  unfold energy
  rw [tri_sum _ _ (fun Y i l => (errSum j K t b Y i l)^2)]
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
  calc
    _ ≤ 16*(H:ℝ) * ((K:ℝ)^2*(4*(16*(H:ℝ))^4 + 12976128*(1024*(H:ℝ)^4))) := by
      gcongr
      exact_mod_cast (show 16*H+1-H ≤ 16*H by omega)
    _ = 212605075456*(H:ℝ)^5*K^2 := by ring
    _ ≤ _ := by gcongr; norm_num


theorem energy_count (j : ℕ) :
    ∀ᶠ H in atTop, ∀ s K t b (T : Finset ℕ), 12*s ≤ 2^j → 16*H ≤ K^6 →
      level j^1600 ≤ K → (∀ n ∈ T, suitable H n t b K) →
      (T.card:ℝ)*2^s*(gain j)^2 ≤ 1000000000000*(H:ℝ)^2 := by
  filter_upwards [energy_lower j,eventually_ge_atTop 1] with H hH hh
  intro s K t b T hs hk hl ht
  have hK : 0 < K := lt_of_lt_of_le (Nat.pow_pos (show 0 < level j from lt_of_lt_of_le (by decide) (level_ge j))) hl
  let M := 16*2^s*H^2
  let E := energy j K t b H
  have hm : 16*H^2 ≤ M := by
    unfold M
    have : 1 ≤ (2:ℕ)^s := Nat.pow_pos (by decide)
    gcongr
    exact Nat.le_mul_of_pos_right _ this
  have he (l : ℕ) (hll : l ∈ range M) :
      (T.card:ℝ)*((H:ℝ)*((K:ℝ)*gain j)^2) ≤ 2*∑ i ∈ range (2*M), E i l := by
    let f (n : ℕ) := l+residual n t b
    have hi : Set.InjOn f T := by
      intro n hn m hm' hnm
      have hz := mem_range.mpr hK
      have h₁ := ((ht n hn).1 0 hz).1
      have h₂ := ((ht m hm').1 0 hz).1
      simp only [mul_zero,add_zero] at h₁ h₂
      unfold f at hnm
      omega
    have hsub : T.image f ⊆ range (2*M) := by
      intro i hi
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
      have := (ht n hn).2.2.1
      have := mem_range.mp hll
      exact mem_range.mpr (by unfold f; omega)
    rw [← nsmul_eq_mul,← sum_const]
    apply (sum_le_sum (s := T) (fun n hn => hH n t b K l hl (ht n hn))).trans
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    change ∑ n ∈ T, E (f n) l ≤ _
    rw [← sum_image (f := fun i => E i l) hi]
    exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => energy_nonneg ..
  have h₁ := sum_le_sum he
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum] at h₁
  have h₂ : ∑ l ∈ range M, ∑ i ∈ range (2*M), E i l ≤ 1000000000000*(H:ℝ)^5*K^2 := by
    apply le_trans _ (energy_upper hs hk hh t b)
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun _ _ _ => sum_nonneg fun _ _ => energy_nonneg ..)
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))
  unfold M at h₃
  push_cast at h₃
  apply le_of_mul_le_mul_right _ (show 0 < (H:ℝ)^3*K^2 by positivity)
  linarith only [h₃,show 0 ≤ (H:ℝ)^5*K^2 by positivity]


theorem fourth_le (k H : ℕ) : k ≤ H.sqrt.sqrt ↔ k^4 ≤ H := by
  rw [Nat.le_sqrt,Nat.le_sqrt,show k*k*(k*k) = k^4 by ring]

theorem scale_K (B : ℕ) :
    ∀ᶠ H in atTop, ∃ K : ℕ, B ≤ K ∧ 16*H ≤ K^6 ∧ threshold (K+1) < H := by
  filter_upwards [eventually_ge_atTop ((B+1000000000)^4)] with H hH
  let K := H.sqrt.sqrt
  have h : B+1000000000 ≤ K := (fourth_le _ _).mpr hH
  have h₁ : K^4 ≤ H := (fourth_le K H).mp le_rfl
  have h₂ : H < (K+1)^4 := lt_of_not_ge fun he =>
    (Nat.not_succ_le_self K) ((fourth_le (K+1) H).mpr he)
  refine ⟨K,by omega,?_,?_⟩
  · calc
      _ ≤ 16*(2*K)^4 := Nat.mul_le_mul_left _ (h₂.le.trans (Nat.pow_le_pow_left (by omega) _))
      _ = 256*K^4 := by ring
      _ ≤ K^2*K^4 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring
  · have he : 216*(K+1)+4 ≤ 500*K := by omega
    have hf : 8*(500*K)^2 ≤ (500*K)^3 := by
      rw [pow_succ' _ 2]
      exact Nat.mul_le_mul_right _ (by omega)
    calc
      _ ≤ (500*K)^3 + 8*(500*K)^2 := by unfold threshold; gcongr
      _ ≤ 2*(500*K)^3 := by omega
      _ = 250000000*K^3 := by ring
      _ < K*K^3 := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
      _ = K^4 := by ring
      _ ≤ H := h₁


theorem suitable_exists {n K H : ℕ} (hn : a n ≤ 1) (hl : 16*H^2 ≤ n)
    (hu : n < 64*H^2) (hk : threshold (K+1) < H) :
    ∃ tb ∈ range 3 ×ˢ range 216, suitable H n tb.1 tb.2 K := by
  have h : H ≤ H^2 := Nat.le_self_pow (by decide) H
  obtain ⟨t,b,ht,hb,hf⟩ := score_family (K := K) hn (by omega)
  have hbnd (k : ℕ) (h₀ : k ≤ K) : shift t (b+216*k) ≤ 2*threshold (K+1) := by
    have hx : t^2+(b+216*k) ≤ 216*(K+1)+4 := by rcases ht with rfl | rfl <;> omega
    unfold shift threshold
    have := Nat.pow_le_pow_left hx 3
    have := Nat.pow_le_pow_left (show b+216*k ≤ 216*(K+1)+4 by omega) 2
    omega
  have h₀ := hbnd 0 (by omega)
  simp only [mul_zero,add_zero] at h₀
  refine ⟨(t,b),mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),mem_range.mpr hb⟩,
    fun k h => hf k (mem_range.mp h).le,?_,?_,?_⟩
  · dsimp [residual]; omega
  · dsimp [residual]; omega
  · intro k h
    have := hbnd k (mem_range.mp h).le
    dsimp [offset]
    omega

noncomputable def exceptions (T : Finset ℕ) := T.filter (fun n => a n ≤ 1)

set_option maxRecDepth 8192 in
theorem dyadic_bound {j s : ℕ} (hs : 12*s ≤ 2^j) :
    ∀ᶠ H in atTop, ((exceptions (Ico (16*H^2) (64*H^2))).card:ℝ)*2^s*(gain j)^2 ≤
      1000000000000000*(H:ℝ)^2 := by
  classical
  filter_upwards [energy_count j,scale_K (level j^1600)] with H hh hh'
  obtain ⟨K,h₁,h₂,h₃⟩ := hh'
  let T := exceptions (Ico (16*H^2) (64*H^2))
  let F (tb : ℕ × ℕ) := T.filter fun n => suitable H n tb.1 tb.2 K
  let S := range 3 ×ˢ range 216
  have hsub : T ⊆ S.biUnion F := by
    intro n hn
    have hm := hn
    simp only [T,exceptions,mem_filter,mem_Ico] at hm
    have ha : a n ≤ 1 := hm.2
    obtain ⟨tb,htb,hf⟩ := suitable_exists ha hm.1.1 hm.1.2 h₃
    exact mem_biUnion.mpr ⟨tb,htb,mem_filter.mpr ⟨hn,hf⟩⟩
  have hsum (tb : ℕ × ℕ) (_ : tb ∈ S) :=
    hh s K tb.1 tb.2 (F tb) hs h₂ h₁ (fun _ h => (mem_filter.mp h).2)
  have he := sum_le_sum hsum
  rw [← sum_mul,← sum_mul,sum_const,nsmul_eq_mul,
    show S.card = 648 by simp [S]] at he
  have hcard : (T.card:ℝ) ≤ ∑ tb ∈ S, ((F tb).card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcard (by positivity : (0:ℝ) ≤ 2^s)) (sq_nonneg (gain j)))
  apply he.trans
  push_cast
  linarith [sq_nonneg (H:ℝ)]


theorem gain_scale (j : ℕ) :
    (2:ℝ)^(j+(624*(j+1)+6))*(gain j)^2 = 2^j := by
  unfold gain floorWt
  rw [div_pow,← pow_mul,← pow_mul,div_pow,one_pow,
    show 156*(j+1)*(2*2) = 624*(j+1) by omega,pow_add,pow_add]
  field_simp
  ring

theorem scale_large {j : ℕ} (hj : 16000 ≤ j) :
    12*(j+(624*(j+1)+6)) ≤ 2^j := by
  have h : j^2 ≤ 2^j := by
    have hj' : 4 ≤ j := by omega
    clear hj
    induction j, hj' using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ 2]
      nlinarith
  nlinarith

theorem dyadic_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H in atTop, ((exceptions (Ico (16*H^2) (64*H^2))).card:ℝ) ≤ δ*(H:ℝ)^2 := by
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (1000000000000000/δ) (by norm_num : (1:ℝ) < 2)
  let j := i+16000
  have hj : 1000000000000000 ≤ δ*(2:ℝ)^j := by
    rw [← div_le_iff₀' hδ]
    exact hi.le.trans (pow_le_pow_right₀ (by norm_num) (by unfold j; omega))
  filter_upwards [dyadic_bound (scale_large (j := j) (by unfold j; omega))] with H hh
  rw [mul_assoc, gain_scale] at hh
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^j by positivity)
  apply hh.trans
  rw [mul_right_comm δ]
  exact mul_le_mul_of_nonneg_right hj (sq_nonneg _)


theorem range_split {N H : ℕ} (hu : N ≤ 64*H^2) :
    (exceptions (range N)).card ≤
      (exceptions (range (16*H^2))).card+(exceptions (Ico (16*H^2) (64*H^2))).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro n hn
  simp only [exceptions,mem_filter,mem_range,mem_Ico,mem_union] at hn ⊢
  by_cases h : n < 16*H^2
  · exact Or.inl ⟨h,hn.2⟩
  · exact Or.inr ⟨⟨by omega,hn.1.trans_le hu⟩,hn.2⟩

theorem global_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ N : ℕ, ((exceptions (range N)).card:ℝ) ≤ C + δ*N := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (dyadic_small hδ)
  let A := 32*((B+3)*(B+3))
  refine ⟨(A:ℝ),?_⟩
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hn : N ≤ A
    · have he : (exceptions (range N)).card ≤ A := by
        apply le_trans (card_filter_le _ _)
        rwa [card_range]
      exact (show ((exceptions (range N)).card:ℝ) ≤ A by exact_mod_cast he).trans
        (le_add_of_nonneg_right (by positivity))
    let H := (N/32).sqrt
    have h : B+3 ≤ H := by
      rw [Nat.le_sqrt,Nat.le_div_iff_mul_le (by norm_num)]
      unfold A at hn
      rw [mul_comm]
      omega
    have hl : 32*H^2 ≤ N := by
      rw [sq,mul_comm,← Nat.le_div_iff_mul_le (by decide : 0 < 32)]
      exact Nat.sqrt_le _
    have hu : N ≤ 64*H^2 := by
      have h₀ := (Nat.div_lt_iff_lt_mul (by decide : 0 < 32)).mp (Nat.lt_succ_sqrt' (N/32))
      change N < (H+1)^2 * 32 at h₀
      nlinarith
    have h₁ := ih (16*H^2) (by nlinarith)
    have h₂ := hB H (by omega)
    have h₃ : ((exceptions (range N)).card:ℝ) ≤
        (exceptions (range (16*H^2))).card + ((exceptions (Ico (16*H^2) (64*H^2))).card:ℝ) :=
      by exact_mod_cast range_split hu
    have h₄ : 17*(H:ℝ)^2 ≤ N := by exact_mod_cast (show 17*H^2 ≤ N by omega)
    push_cast at h₁
    linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left h₄ hδ.le]

theorem density_one :
    Tendsto (fun N : ℕ => ((exceptions (range N)).card:ℝ)/N) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C,hC⟩ := global_small (show 0 < ε/2 by positivity)
  obtain ⟨B,hB⟩ := exists_nat_gt (C/(ε/2))
  filter_upwards [eventually_ge_atTop (B+1)] with N hN
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h : C/(ε/2) < N := hB.trans (by exact_mod_cast (show B < N by omega))
  rw [div_lt_iff₀ (by positivity)] at h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ hp]
  linarith [hC N]


open Finset ArithmeticFunction Filter

noncomputable def invSum (n : ℕ) (f : ℕ → ℝ) :=
  ∑ d ∈ n.divisors, (moebius (n/d):ℝ)*f d

theorem invSum_iff (f g : ℕ → ℝ) :
    (∀ n > 0, ∑ d ∈ n.divisors, f d = g n) ↔ ∀ n > 0, invSum n g = f n := by
  rw [sum_eq_iff_sum_mul_moebius_eq]
  simp_rw [Nat.sum_divisorsAntidiagonal' (fun i j => (moebius i:ℝ)*g j)]
  rfl

noncomputable def ram (h a b : ℕ) := invSum h (fun d => hit d a b)

theorem ram_divisors {h : ℕ} (hh : 0 < h) (a b : ℕ) :
    ∑ d ∈ h.divisors, ram d a b = hit h a b :=
  ((invSum_iff (fun d => ram d a b) (fun d => hit d a b)).mpr (fun _ _ => rfl)) h hh

theorem ram_gcd {h : ℕ} (hh : 0 < h) (e a b : ℕ) :
    invSum h (fun d => hit (d.gcd e) a b) = if h ∣ e then ram h a b else 0 := by
  apply (invSum_iff (fun r => if r ∣ e then ram r a b else 0)
    (fun d => hit (d.gcd e) a b)).mp _ h hh
  intro n hn
  have he : (n.divisors.filter (· ∣ e)) = (n.gcd e).divisors := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,hn.ne',
      (Nat.gcd_pos_of_pos_left e hn).ne',ne_eq,not_false_eq_true,and_true]
  rw [← sum_filter,he,ram_divisors (Nat.gcd_pos_of_pos_left _ hn)]

theorem ram_diag {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (a b : ℕ) :
    invSum h (fun e => invSum g (fun d => hit (d.gcd e) a b)) =
      if h = g then ram g a b else 0 := by
  simp_rw [ram_gcd hg]
  apply (invSum_iff (fun e => if e = g then ram g a b else 0)
    (fun e => if g ∣ e then ram g a b else 0)).mp _ h hh
  intro n hn
  rw [sum_ite_eq']
  simp [Nat.mem_divisors,hn.ne']

theorem divisor_sq (g : ℕ) :
    ∑ d ∈ g.divisors, (d:ℝ)^2 ≤ 2*(g:ℝ)^2 := by
  rw [← Nat.sum_div_divisors g (fun d => (d:ℝ)^2)]
  have he : ∑ d ∈ g.divisors, 1/(d:ℝ)^2 ≤ 2 := by
    have ht : g.divisors ⊆ insert 1 (Icc 2 g) := by
      intro d hd
      have := Nat.pos_of_mem_divisors hd
      have := Nat.divisor_le hd
      simp; omega
    apply (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => by positivity)).trans
    rw [sum_insert (by simp)]
    rw [show (1:ℝ)/(↑(1:ℕ):ℝ)^2 = 1 by norm_num]
    linarith [inverse_sq_tail g]
  apply le_trans _ (mul_le_mul_of_nonneg_right he (sq_nonneg (g:ℝ)))
  rw [sum_mul]
  apply sum_le_sum
  intro d hd
  have hp : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hp.ne',div_pow]
  exact le_of_eq (by ring)


theorem inv_error (h M : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (g : ℕ → ℝ)
    {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ d > 0, |tri M (f d) - (M:ℝ)^2*g d| ≤ (d:ℝ)^2*C) :
    |tri M (fun i j => invSum h (fun d => f d i j)) - (M:ℝ)^2*invSum h g| ≤
      2*(h:ℝ)^2*C := by
  unfold invSum
  rw [tri_sum _ _ (fun d i j => (moebius (h/d):ℝ)*f d i j),mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (divisor_sq h) hc)
  rw [sum_mul]
  apply sum_le_sum
  intro d hd
  rw [tri_mul,mul_left_comm ((M:ℝ)^2),← mul_sub,abs_mul]
  have hw : |(moebius (h/d):ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := h/d))
  exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans (hf d (Nat.pos_of_mem_divisors hd))

theorem inv_mul (h : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    invSum h f * x = invSum h (fun d => f d * x) := by
  simp only [invSum,sum_mul,mul_assoc]

theorem mul_inv (h : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    x * invSum h f = invSum h (fun d => x * f d) := by
  rw [mul_comm,inv_mul]
  simp_rw [mul_comm _ x]

theorem ram_product {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (M a b : ℕ) :
    |tri M (fun i j => ram g i (j+a)*ram h i (j+b)) -
      (M:ℝ)^2*(if h = g then ram g a b else 0)| ≤ 4*(g:ℝ)^2*h^2 := by
  have he (e : ℕ) (he : 0 < e) :
      |tri M (fun i j => ram g i (j+a)*hit e i (j+b)) -
        (M:ℝ)^2*invSum g (fun d => hit (d.gcd e) a b)| ≤ 2*(g:ℝ)^2*e^2 := by
    simp only [ram,inv_mul]
    apply inv_error g M (fun d i j => hit d i (j+a)*hit e i (j+b)) _ (sq_nonneg _)
    intro d hd
    simpa only [mul_pow] using tri_product hd he M a b
  simp_rw [show ∀ i j, ram h i (j+b) = invSum h (fun e => hit e i (j+b)) from fun _ _ => rfl,
    mul_inv]
  rw [← ram_diag hg hh]
  rw [show 4*(g:ℝ)^2*h^2 = 2*(h:ℝ)^2*(2*(g:ℝ)^2) by ring]
  apply inv_error h M (fun e i j => ram g i (j+a)*hit e i (j+b)) _ (by positivity)
  intro e he'
  rw [mul_comm ((e:ℝ)^2)]
  exact he e he'


noncomputable def ramPair (g K t b : ℕ) :=
  ∑ kl ∈ range K ×ˢ range K, ram g (offset t b kl.1) (offset t b kl.2)

theorem ramPair_nonneg {g : ℕ} (hg : 0 < g) (K t b : ℕ) : 0 ≤ ramPair g K t b := by
  have h (M : ℕ) : 0 ≤ (M:ℝ)^2*ramPair g K t b + (K:ℝ)^2*(4*(g:ℝ)^2*g^2) := by
    let f (k i j : ℕ) := ram g i (j+offset t b k)
    have h₀ : 0 ≤ tri M (fun i j => (∑ k ∈ range K, f k i j)^2) :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    simp only [sq (∑ _ ∈ _, _)] at h₀
    rw [tri_product_sum _ M f f] at h₀
    have he (kl : ℕ × ℕ) (_ : kl ∈ range K ×ˢ range K) :
        tri M (fun i j => f kl.1 i j*f kl.2 i j) ≤
          (M:ℝ)^2*ram g (offset t b kl.1) (offset t b kl.2)+4*(g:ℝ)^2*g^2 := by
      have hh := (abs_le.mp (ram_product hg hg M (offset t b kl.1) (offset t b kl.2))).2
      rw [if_pos rfl] at hh
      exact sub_le_iff_le_add'.mp hh
    have hl := h₀.trans (sum_le_sum he)
    rw [sum_add_distrib,← mul_sum,sum_const,card_product,card_range,nsmul_eq_mul,
      Nat.cast_mul,← sq] at hl
    exact hl
  by_contra! hn
  obtain ⟨M,hM⟩ := exists_nat_gt ((K:ℝ)^2*(4*(g:ℝ)^2*g^2)/(-ramPair g K t b))
  rw [div_lt_iff₀ (by linarith)] at hM
  have he : (M:ℝ) ≤ (M:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) M
  linarith only [hM,mul_le_mul_of_nonneg_right he (neg_nonneg.mpr hn.le),h M]

theorem ramPair_le {g K : ℕ} (hg : 0 < g) (hk : g ≤ K^6) (t b : ℕ) :
    ramPair g K t b ≤ 6336*(K:ℝ)^2*block g^5 := by
  have hl : ramPair g K t b ≤ ∑ d ∈ g.divisors, ramPair d K t b :=
    single_le_sum (fun d hd => ramPair_nonneg (Nat.pos_of_mem_divisors hd) _ _ _)
      (Nat.mem_divisors.mpr ⟨dvd_refl _,hg.ne'⟩)
  apply hl.trans
  unfold ramPair
  rw [sum_comm]
  simp_rw [ram_divisors hg]
  rw [sum_product,sum_comm]
  apply (sum_le_sum fun j _ => hit_bound hg le_rfl hk t b (offset t b j)).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)


noncomputable def rwt (Y g : ℕ) := wt g * seriesSum (Y/g)

theorem rwt_bound (Y g : ℕ) : |rwt Y g| ≤ 2/(g:ℝ) := by
  rw [rwt,abs_mul]
  exact (mul_le_mul (abs_wt g) (series_abs _) (abs_nonneg _) (by positivity)).trans
    (by exact le_of_eq (by ring))

theorem ram_expand (Y u a : ℕ) :
    ∑ g ∈ Icc 1 Y, rwt Y g * ram g u a =
      ∑ d ∈ Icc 1 Y, wt d * hit d u a := by
  have he (g : ℕ) (hg : g ∈ Icc 1 Y) :
      rwt Y g = ∑ d ∈ Icc 1 Y with g ∣ d, wt d := by
    rw [sum_multiples (mem_Icc.mp hg).1]
    simp only [rwt,seriesSum,wt_mul,mul_sum]
  simp_rw [sum_congr rfl (fun g hg => congrArg (· * ram g u a) (he g hg))]
  simp only [sum_mul,sum_filter,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  have heq : (Icc 1 Y).filter (· ∣ d) = d.divisors := by
    ext e
    rw [mem_filter,mem_Icc,Nat.mem_divisors]
    have ⟨hl,hu⟩ := mem_Icc.mp hd
    exact ⟨fun h => ⟨h.2,by omega⟩,fun h =>
      ⟨⟨Nat.pos_of_dvd_of_pos h.1 hl,(Nat.le_of_dvd hl h.1).trans hu⟩,h.1⟩⟩
  rw [← sum_filter,heq,← mul_sum,ram_divisors (mem_Icc.mp hd).1]

noncomputable def rterm (Y g K t b i l : ℕ) :=
  rwt Y g * ∑ k ∈ range K, ram g i (l+offset t b k)

theorem term_cov {Y g h : ℕ} (hg : g ∈ Icc 1 Y) (hh : h ∈ Icc 1 Y) (K t b M : ℕ) :
    tri M (fun i l => rterm Y g K t b i l * rterm Y h K t b i l) ≤
      (if h = g then ((rwt Y g)^2 * (M:ℝ)^2)*ramPair g K t b else 0) +
        (K:ℝ)^2*(16*(Y:ℝ)^2) := by
  let f (d k i l : ℕ) := ram d i (l+offset t b k)
  have h₁ := (mem_Icc.mp hg).1
  have h₂ := (mem_Icc.mp hh).1
  have hp : 0 < (g:ℝ) := by exact_mod_cast h₁
  have hq : 0 < (h:ℝ) := by exact_mod_cast h₂
  let c := rwt Y g * rwt Y h
  have he (kl : ℕ × ℕ) (_ : kl ∈ range K ×ˢ range K) :
      c * tri M (fun i l => f g kl.1 i l * f h kl.2 i l) ≤
      c*((M:ℝ)^2*(if h = g then ram g (offset t b kl.1) (offset t b kl.2) else 0)) +
        16*(Y:ℝ)^2 := by
    apply sub_le_iff_le_add'.mp
    rw [← mul_sub]
    apply (le_abs_self _).trans
    unfold c
    rw [abs_mul,abs_mul]
    apply (mul_le_mul (mul_le_mul (rwt_bound Y g) (rwt_bound Y h) (abs_nonneg _) (by positivity))
      (ram_product h₁ h₂ M (offset t b kl.1) (offset t b kl.2)) (abs_nonneg _) (by positivity)).trans
    calc
      _ = 16*((g:ℝ)*h) := by field_simp; norm_num
      _ ≤ _ := by rw [sq]; gcongr; exact (mem_Icc.mp hg).2; exact (mem_Icc.mp hh).2
  unfold rterm
  simp_rw [mul_mul_mul_comm (rwt Y g) _ (rwt Y h)]
  rw [tri_mul,tri_product_sum _ _ (f g) (f h),mul_sum]
  apply (sum_le_sum he).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,card_product,card_range,nsmul_eq_mul,
    Nat.cast_mul,← sq]
  by_cases e : h = g
  · subst h
    simp only [if_true,c,ramPair,sq,mul_assoc]
    exact le_rfl
  · simp [e]


noncomputable def band (T : Finset ℕ) (Y K t b i l : ℕ) :=
  ∑ d ∈ T, rterm Y d K t b i l

theorem band_variance {T : Finset ℕ} {Y r K : ℕ} (ht : T ⊆ Icc 1 Y)
    (hr : ∀ d ∈ T, 64^r ≤ d) (hk : Y ≤ K^6) (M t b : ℕ) :
    tri M (fun i l => (band T Y K t b i l)^2) ≤
      (K:ℝ)^2*(16*(Y:ℝ)^4+3244032*(M:ℝ)^2*(1/2)^r) := by
  have hc : T.card ≤ Y := by simpa using card_le_card ht
  let f (g : ℕ) := (rwt Y g)^2*(M:ℝ)^2*ramPair g K t b
  have hf : ∑ g ∈ T, f g ≤ 3244032*(K:ℝ)^2*M^2*(1/2)^r := by
    have hb : ∑ g ∈ T, blockWt g ≤ 128*((1:ℝ)/2)^r := by
      apply le_trans _ (blockWt_tail r Y)
      apply sum_le_sum_of_subset_of_nonneg (fun d hd => mem_filter.mpr ⟨ht hd,hr d hd⟩)
      intros; unfold blockWt; positivity
    calc
      _ ≤ ∑ g ∈ T, 25344*(K:ℝ)^2*M^2*blockWt g := by
        apply sum_le_sum
        intro g hg
        obtain ⟨hl,hu⟩ := mem_Icc.mp (ht hg)
        unfold f
        rw [← sq_abs]
        apply (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
          (rwt_bound Y g) 2) (sq_nonneg _)) (ramPair_le hl (hu.trans hk) t b)
          (ramPair_nonneg hl _ _ _) (by positivity)).trans
        unfold blockWt
        exact le_of_eq (by ring)
      _ ≤ _ := by
        rw [← mul_sum]
        apply (mul_le_mul_of_nonneg_left hb (by positivity)).trans
        exact le_of_eq (by ring)
  unfold band
  simp only [sq (∑ _ ∈ _, _)]
  rw [tri_product_sum _ M (fun d => rterm Y d K t b) (fun d => rterm Y d K t b)]
  rw [sum_product]
  have h (g : ℕ) (hg : g ∈ T) :
      (∑ h ∈ T, tri M (fun i l => rterm Y g K t b i l*rterm Y h K t b i l)) ≤
        f g+(Y:ℝ)*((K:ℝ)^2*(16*(Y:ℝ)^2)) := by
    apply (sum_le_sum fun h hh => term_cov (ht hg) (ht hh) K t b M).trans
    rw [sum_add_distrib,sum_ite_eq',if_pos hg,sum_const,nsmul_eq_mul]
    unfold f; gcongr
  apply (sum_le_sum h).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  apply (add_le_add hf (mul_le_mul_of_nonneg_right (show (T.card:ℝ) ≤ Y by exact_mod_cast hc)
    (by positivity))).trans
  exact le_of_eq (by ring)


open ArithmeticFunction Finset Real Filter

def multi (f : ℕ → ℝ) := f 1 = 1 ∧
  ∀ m n, 0 < m → 0 < n → m.Coprime n → f (m*n) = f m*f n

noncomputable def gross (f : ℕ → ℝ) (n : ℕ) := |f n| *((9:ℝ)/8)^cardFactors n

def model (f : ℕ → ℝ) : Prop := multi f ∧ ∀ p : ℕ, p.Prime → ∀ E : ℕ,
    1/5 ≤ ∑ d ∈ (p^E).divisors, f d ∧
    1-4/(p:ℝ) ≤ ∑ d ∈ (p^E).divisors, f d ∧
    ∑ d ∈ (p^E).divisors, gross f d ≤ 1+250/(p:ℝ)

theorem gross_multi {f : ℕ → ℝ} (h : multi f) : multi (gross f) := by
  refine ⟨by simp [gross,h.1],fun m n hm hn hc => ?_⟩
  rw [gross,h.2 m n hm hn hc,abs_mul,cardFactors_mul hm.ne' hn.ne',pow_add,gross,gross]
  ring

theorem gross_nonneg (f : ℕ → ℝ) (d : ℕ) : 0 ≤ gross f d := by unfold gross; positivity

theorem divprod {m n : ℕ} {f : ℕ → ℝ} (hf : multi f) (hc : m.Coprime n) :
    ∑ d ∈ (m*n).divisors, f d = (∑ d ∈ m.divisors, f d)*(∑ d ∈ n.divisors, f d) := by
  rw [hc.divisors_mul,sum_map,sum_mul_sum,← sum_product' _ _ (fun a b => f a * f b),
    ← sum_attach (m.divisors ×ˢ n.divisors)]
  apply sum_congr rfl
  intro d _
  obtain ⟨hm,hn⟩ := mem_product.mp d.property
  exact hf.2 _ _ (Nat.pos_of_mem_divisors hm) (Nat.pos_of_mem_divisors hn)
    ((hc.of_dvd_left (Nat.dvd_of_mem_divisors hm)).of_dvd_right (Nat.dvd_of_mem_divisors hn))

def modulus (S : Finset ℕ) (E : ℕ) := ∏ p ∈ S, p^E

theorem mod_pos {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) (E : ℕ) :
    0 < modulus S E := prod_pos fun p hp => pow_pos (hs p hp).pos _

theorem mod_coprime {S T : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    (ht : ∀ p ∈ T, Nat.Prime p) (hd : Disjoint S T) (E : ℕ) :
    (modulus S E).Coprime (modulus T E) := by
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  exact (((Nat.coprime_primes (hs _ hp) (ht _ hq)).mpr
    (fun he => disjoint_left.mp hd hp (he.symm ▸ hq))).pow_left _).pow_right _

theorem mod_prod {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) (E : ℕ)
    {f : ℕ → ℝ} (hf : multi f) : ∑ d ∈ (modulus S E).divisors, f d =
      ∏ p ∈ S, ∑ d ∈ (p^E).divisors, f d := by
  induction S using Finset.induction_on with
  | empty => simp [modulus,hf.1]
  | @insert p S hp ih =>
    have hs' : ∀ p ∈ S, Nat.Prime p := fun _ h => hs _ (mem_insert_of_mem h)
    have h : p.Prime := hs p (mem_insert_self ..)
    have hc := mod_coprime (S := {p}) (by simpa using h) hs' (by simpa) E
    rw [show modulus (insert p S) E = p^E*modulus S E by simp [modulus,hp],
      prod_insert hp,divprod hf (by simpa [modulus] using hc),ih hs']


theorem mod_lower {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) (E : ℕ)
    {f : ℕ → ℝ} (hf : model f) :
    exp (-(∑ p ∈ S, 20/(p:ℝ))) ≤ ∑ d ∈ (modulus S E).divisors, f d := by
  rw [mod_prod hs E hf.1,← sum_neg_distrib,Real.exp_sum]
  apply prod_le_prod (fun _ _ => (exp_pos _).le)
  intro p hp
  obtain ⟨hl,hu,_⟩ := hf.2 p (hs p hp) E
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have hw : 1 ≤ (20/(p:ℝ)+1) * ∑ d ∈ (p^E).divisors, f d := by
    have ha := mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ 20/p)
    simp only [div_eq_mul_inv] at ha hu ⊢
    linarith only [ha,hu]
  rw [mul_comm _ (exp _)]
  exact hw.trans (mul_le_mul_of_nonneg_right (add_one_le_exp _) (le_trans (by norm_num) hl))

theorem layer_stats {S : Finset ℕ} {P : ℕ} (hP : 2 ≤ P)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ P.sqrt < p ∧ p ≤ P) (E : ℕ)
    {f : ℕ → ℝ} (hf : model f) :
    exp (-80) ≤ ∑ d ∈ (modulus S E).divisors, f d ∧
    ∑ d ∈ (modulus S E).divisors, gross f d ≤ exp 1000 := by
  have hp (p : ℕ) (h : p ∈ S) := (hs p h).1
  have hm := prime_mass hP hs (ρ := fun p => 3/(p:ℝ)) fun _ _ => le_rfl
  have he (c : ℝ) : (∑ p ∈ S, c/(p:ℝ)) = c/3*∑ p ∈ S, 3/(p:ℝ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intros; ring
  constructor
  · apply le_trans _ (mod_lower hp E hf)
    rw [exp_le_exp,he]; linarith
  · rw [mod_prod hp E (gross_multi hf.1)]
    calc
      _ ≤ ∏ p ∈ S, exp (250/(p:ℝ)) := by
        apply prod_le_prod (fun p _ => sum_nonneg fun _ _ => gross_nonneg _ _)
        intro p h
        exact (hf.2 p (hp p h) E).2.2.trans (by rw [add_comm]; exact add_one_le_exp _)
      _ ≤ exp 1000 := by rw [← Real.exp_sum,exp_le_exp,he]; linarith


theorem layer_omega {S : Finset ℕ} {P : ℕ}
    (hs : ∀ p ∈ S, Nat.Prime p ∧ P.sqrt < p ∧ p ≤ P) {E d : ℕ}
    (hd : d ∈ (modulus S E).divisors) :
    P.sqrt^cardFactors d ≤ d ∧ d ≤ P^cardFactors d := by
  have h₀ := Nat.pos_of_mem_divisors hd
  have hh : ∀ p ∈ d.primeFactorsList, P.sqrt ≤ p ∧ p ≤ P := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := (Nat.mem_primeFactorsList h₀.ne').mp hp
    have h₃ := h₂.trans (Nat.dvd_of_mem_divisors hd)
    by_cases h : p ∈ S
    · exact ⟨(hs p h).2.1.le,(hs p h).2.2⟩
    have hc : p.Coprime (modulus S E) := Nat.Coprime.prod_right fun q hq =>
      ((Nat.coprime_primes h₁ (hs q hq).1).mpr (fun he => h (he.symm ▸ hq))).pow_right _
    exact (h₁.ne_one (hc.eq_one_of_dvd h₃)).elim
  rw [cardFactors_apply]
  suffices he : ∀ l : List ℕ, (∀ p ∈ l, P.sqrt ≤ p ∧ p ≤ P) →
      P.sqrt^l.length ≤ l.prod ∧ l.prod ≤ P^l.length by
    simpa [Nat.prod_primeFactorsList h₀.ne'] using he d.primeFactorsList hh
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro ha
    obtain ⟨hl,hu⟩ := ha a (by simp)
    obtain ⟨hl',hu'⟩ := ih (fun p hp => ha p (by simp [hp]))
    simp only [List.length_cons,List.prod_cons,pow_succ']
    exact ⟨Nat.mul_le_mul hl hl',Nat.mul_le_mul hu hu'⟩


def joinPeriods (U : Finset ℕ) (V : ℕ → Finset ℕ) :=
  U.biUnion fun d => (V d).image (d*·)

theorem join_sum {U : Finset ℕ} {V : ℕ → Finset ℕ} {m n : ℕ} (hc : m.Coprime n)
    (hu : U ⊆ m.divisors) (hv : ∀ d ∈ U, V d ⊆ n.divisors)
    {f : ℕ → ℝ} (hf : multi f) :
    ∑ a ∈ joinPeriods U V, f a = ∑ d ∈ U, f d * ∑ e ∈ V d, f e := by
  have h (d : ℕ) (hd : d ∈ U) (a : ℕ) (ha : a ∈ (V d).image (d*·)) : a.gcd m = d := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    have h₁ := hc.symm.of_dvd_left (Nat.dvd_of_mem_divisors (hv d hd he))
    rw [h₁.gcd_mul_right_cancel,Nat.gcd_eq_left (Nat.dvd_of_mem_divisors (hu hd))]
  have hdis : (U : Set ℕ).PairwiseDisjoint (fun d => (V d).image (d*·)) := by
    intro d hd e he hne
    exact disjoint_left.mpr fun a ha hb => hne ((h d hd a ha).symm.trans (h e he a hb))
  rw [joinPeriods,sum_biUnion hdis]
  apply sum_congr rfl
  intro d hd
  have hd₀ := Nat.pos_of_mem_divisors (hu hd)
  rw [sum_image (fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_left hd₀ heq),mul_sum]
  apply sum_congr rfl
  intro e he
  exact hf.2 d e hd₀ (Nat.pos_of_mem_divisors (hv d hd he))
    ((hc.of_dvd_left (Nat.dvd_of_mem_divisors (hu hd))).of_dvd_right
      (Nat.dvd_of_mem_divisors (hv d hd he)))

noncomputable def epsR (r : ℕ) := ((97:ℝ)/100)^r

theorem epsR_pos (r : ℕ) : 0 < epsR r := by unfold epsR; positivity

theorem epsR_anti : Antitone epsR :=
  fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem epsR_mul (r s : ℕ) : epsR (r+s) = epsR r * epsR s := pow_add .. 

theorem epsR_penalty {r d : ℕ} (h : r ≤ cardFactors d) (f : ℕ → ℝ) :
    |f d| ≤ epsR (r+r)*gross f d := by
  unfold epsR gross
  rw [mul_left_comm]
  apply le_mul_of_one_le_right (abs_nonneg _)
  have h₁ : (1:ℝ) ≤ ((97/100)^2 * (9/8))^r := one_le_pow₀ (by norm_num)
  rw [mul_pow,← pow_mul,two_mul] at h₁
  apply h₁.trans
  gcongr
  norm_num


theorem join_est {V : ℕ → Finset ℕ} {m n r A : ℕ} (hc : m.Coprime n)
    (hv : ∀ d ∈ m.divisors, V d ⊆ n.divisors)
    {f : ℕ → ℝ} (hf : multi f)
    (hl : exp (-80) ≤ ∑ d ∈ m.divisors, f d)
    (hu : ∑ d ∈ m.divisors, gross f d ≤ exp 1000)
    (hn : 0 ≤ ∑ e ∈ n.divisors, f e) (ha : epsR A * exp 1000 ≤ exp (-80))
    (he : ∀ d ∈ m.divisors,
      |f d * (∑ e ∈ V d, f e) - f d * (∑ e ∈ n.divisors, f e)| ≤
      gross f d * (epsR (r+A) * ∑ e ∈ n.divisors, f e)) :
    |(∑ a ∈ joinPeriods m.divisors V, f a) - ∑ a ∈ (m*n).divisors, f a| ≤
      epsR r * ∑ a ∈ (m*n).divisors, f a := by
  rw [join_sum hc (Subset.refl _) hv hf,divprod hf hc]
  conv => lhs; rw [sum_mul,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum he).trans
  rw [← sum_mul,epsR_mul]
  have h := (mul_le_mul_of_nonneg_left hu (epsR_pos A).le).trans (ha.trans hl)
  convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hn) (epsR_pos r).le using 1
  ring

theorem mod_bounds {S : Finset ℕ} {L : ℕ} (hl : 2 ≤ L)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ (L^2).sqrt < p ∧ p ≤ L^2) {E d : ℕ}
    (hd : d ∈ (modulus S E).divisors) (r : ℕ) (hu : d ≤ (L^2)^r) :
    let s := (cardFactors d+2)/3
    L^s ≤ d ∧ d ≤ L^(6*s) ∧ 3*s ≤ 2*r+2 := by
  obtain ⟨h₁,h₂⟩ := layer_omega hs hd
  rw [sq,Nat.sqrt_eq] at h₁
  rw [← pow_mul] at h₂ hu
  have h₃ := (pow_le_pow_iff_right₀ (show 1 < L by omega)).mp (h₁.trans hu)
  dsimp
  exact ⟨(Nat.pow_le_pow_right (by omega) (by omega)).trans h₁,
    h₂.trans (Nat.pow_le_pow_right (by omega) (by omega)),by omega⟩


def selection (Q P r : ℕ) (T : Finset ℕ) : Prop :=
  T ⊆ Q.divisors ∧ (∀ d ∈ Q.divisors, d ≤ P^r → d ∈ T) ∧
  (∀ d ∈ T, d ≤ P^(6*r)) ∧
  ∀ f, model f → |(∑ d ∈ T, f d)-(∑ d ∈ Q.divisors, f d)| ≤
    epsR r * ∑ d ∈ Q.divisors, f d

def smallStep (r d : ℕ) := 2*r-(cardFactors d+2)/3

theorem selection_join {A r P L m n : ℕ} {V : ℕ → Finset ℕ} (_hp : 2 ≤ P)
    (hr : 3*A+2 ≤ r) (ha : epsR A * exp 1000 ≤ exp (-80))
    (hc : m.Coprime n)
    (hm : ∀ f, model f → exp (-80) ≤ ∑ d ∈ m.divisors, f d ∧
      ∑ d ∈ m.divisors, gross f d ≤ exp 1000)
    (hn : ∀ f, model f → 0 ≤ ∑ e ∈ n.divisors, f e)
    (hbig : ∀ d ∈ m.divisors, ¬ d ≤ P^r → V d = ∅ ∧ r ≤ cardFactors d)
    (ht : ∀ d ∈ m.divisors, d ≤ P^r →
      selection n L (smallStep r d) (V d) ∧ r+A ≤ smallStep r d ∧
      P^r ≤ d*L^(smallStep r d) ∧ d*L^(6*smallStep r d) ≤ P^(6*r)) :
    selection (m*n) P r (joinPeriods m.divisors V) := by
  have hv : ∀ d ∈ m.divisors, V d ⊆ n.divisors := by
    intro d hd
    by_cases he : d ≤ P^r
    · exact (ht d hd he).1.1
    · rw [(hbig d hd he).1]; exact empty_subset _
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha'
    obtain ⟨d,hd,h⟩ := mem_biUnion.mp ha'
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hd)
      (Nat.dvd_of_mem_divisors (hv d hd he)),mul_ne_zero (Nat.mem_divisors.mp hd).2
        (Nat.mem_divisors.mp (hv d hd he)).2⟩
  · intro a ha' hle
    obtain ⟨h,he⟩ := Nat.mem_divisors.mp ha'
    obtain ⟨d,e,hd',he',rfl⟩ := Nat.dvd_mul.mp h
    have hd := Nat.mem_divisors.mpr ⟨hd',left_ne_zero_of_mul he⟩
    have h₀ := Nat.mem_divisors.mpr ⟨he',right_ne_zero_of_mul he⟩
    have h₁ := ht d hd ((Nat.le_mul_of_pos_right _ (Nat.pos_of_mem_divisors h₀)).trans hle)
    refine mem_biUnion.mpr ⟨d,hd,mem_image.mpr ⟨e,h₁.1.2.1 _ h₀ ?_,rfl⟩⟩
    exact Nat.le_of_mul_le_mul_left (hle.trans h₁.2.2.1) (Nat.pos_of_mem_divisors hd)
  · intro a ha'
    obtain ⟨d,hd,h⟩ := mem_biUnion.mp ha'
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    have hu : d ≤ P^r := by
      by_contra h₀
      rw [(hbig d hd h₀).1] at he
      exact notMem_empty _ he
    have h₁ := ht d hd hu
    exact (Nat.mul_le_mul_left d (h₁.1.2.2.1 e he)).trans h₁.2.2.2
  intro f hf
  have hn' := hn f hf
  apply join_est hc hv hf.1 (hm f hf).1 (hm f hf).2 hn' ha
  intro d hd
  by_cases he : d ≤ P^r
  · obtain ⟨h₁,h₂,_⟩ := ht d hd he
    rw [← mul_sub,abs_mul]
    apply mul_le_mul _ ((h₁.2.2.2 f hf).trans
      (mul_le_mul_of_nonneg_right (epsR_anti h₂) hn')) (abs_nonneg _) (gross_nonneg ..)
    exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by norm_num))
  · obtain ⟨h₁,h₂⟩ := hbig d hd he
    rw [h₁,sum_empty,mul_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg hn',← mul_assoc,
      mul_comm (gross f d)]
    apply mul_le_mul_of_nonneg_right _ hn'
    exact (epsR_penalty h₂ f).trans (mul_le_mul_of_nonneg_right
      (epsR_anti (by omega)) (gross_nonneg ..))


theorem layer_select {A r P : ℕ} {S : Finset ℕ} (E : ℕ) (hp : 2 ≤ P)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ P.sqrt < p ∧ p ≤ P)
    (hr : 3*A+2 ≤ r) (ha : epsR A * exp 1000 ≤ exp (-80)) :
    ∃ T, selection (modulus S E) P r T := by
  let Q := modulus S E
  refine ⟨Q.divisors.filter (· ≤ P^r),filter_subset _ _,fun _ h h' => mem_filter.mpr ⟨h,h'⟩,
    fun d h => (mem_filter.mp h).2.trans (Nat.pow_le_pow_right (by omega) (by omega)),?_⟩
  intro f hf
  obtain ⟨hl,hu⟩ := layer_stats hp hs E hf
  change |(∑ d ∈ Q.divisors with d ≤ P^r, f d)-(∑ d ∈ Q.divisors, f d)| ≤ _
  conv => lhs; rhs; rw [← sum_filter_add_sum_filter_not Q.divisors (· ≤ P^r)]
  rw [show ∀ x y : ℝ, x-(x+y) = -y by intros; ring,abs_neg]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ d ∈ Q.divisors with ¬ d ≤ P^r, epsR (r+r)*gross f d := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hd,he⟩ := mem_filter.mp hd
      apply epsR_penalty
      exact le_of_not_ge fun h => he ((layer_omega hs hd).2.trans
        (Nat.pow_le_pow_right (by omega) h))
    _ ≤ ∑ d ∈ Q.divisors, epsR (r+r)*gross f d :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d _ _ =>
        mul_nonneg (epsR_pos _).le (gross_nonneg ..)
    _ ≤ _ := by
      rw [← mul_sum,epsR_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul (epsR_anti (show A ≤ r by omega)) hu
        (sum_nonneg fun _ _ => gross_nonneg ..) (epsR_pos _).le).trans (ha.trans hl)) (epsR_pos r).le

theorem level_succ (j : ℕ) : level (j+1) = (level j)^2 := by
  unfold level
  rw [pow_succ,pow_mul]

theorem full_select {A r j : ℕ} {S : Finset ℕ} (E : ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ p ≤ level j)
    (hr : 3*A+2 ≤ r) (ha : epsR A * exp 1000 ≤ exp (-80)) :
    ∃ T, selection (modulus S E) (level j) r T := by
  classical
  induction j generalizing r S with
  | zero =>
    apply layer_select E (level_ge 0) _ hr ha
    exact fun p hp => ⟨(hs p hp).1,lt_of_le_of_lt
      (by norm_num [level,Nat.sqrt_le] : (level 0).sqrt ≤ 1) (hs p hp).1.one_lt,(hs p hp).2⟩
  | succ j ih =>
    let L := level j
    let P := level (j+1)
    have hP : P = L^2 := level_succ j
    have hp := level_ge (j+1)
    let U := S.filter (· ≤ L)
    let W := S \ U
    have hu : U ⊆ S := filter_subset _ _
    have hw : W ⊆ S := sdiff_subset
    have h₁ (p : ℕ) (h : p ∈ U) : p.Prime ∧ p ≤ level j :=
      ⟨(hs p (hu h)).1,(mem_filter.mp h).2⟩
    have h₂ (p : ℕ) (h : p ∈ W) : p.Prime ∧ P.sqrt < p ∧ p ≤ P := by
      obtain ⟨hm,hn⟩ := mem_sdiff.mp h
      refine ⟨(hs p hm).1,?_,(hs p hm).2⟩
      rw [hP,sq,Nat.sqrt_eq]
      exact lt_of_not_ge (fun he => hn (mem_filter.mpr ⟨hm,he⟩))
    have hd : Disjoint W U := disjoint_sdiff_self_left
    have he : modulus S E = modulus W E * modulus U E := by
      unfold modulus
      rw [← prod_union hd,sdiff_union_of_subset hu]
    have h₃ (d : ℕ) (h : d ∈ (modulus W E).divisors) (he : d ≤ P^r) :
        L^((cardFactors d+2)/3) ≤ d ∧ d ≤ L^(6*((cardFactors d+2)/3)) ∧
        3*((cardFactors d+2)/3) ≤ 2*r+2 := by
      rw [hP] at h₂ he
      exact mod_bounds (level_ge j) h₂ h r he
    have h₄ (d : ℕ) (h : d ∈ (modulus W E).divisors) (he : d ≤ P^r) :
        r+A ≤ smallStep r d := by
      have := (h₃ d h he).2.2
      unfold smallStep; omega
    have hex : ∀ d : ℕ, ∃ V : Finset ℕ, (¬ d ≤ P^r → V = ∅) ∧
        (d ∈ (modulus W E).divisors → d ≤ P^r → selection (modulus U E) L (smallStep r d) V) := by
      intro d
      by_cases hd' : d ∈ (modulus W E).divisors ∧ d ≤ P^r
      · obtain ⟨V,hV⟩ := ih (r := smallStep r d) h₁
          (le_trans (by omega : 3*A+2 ≤ r+A) (h₄ d hd'.1 hd'.2))
        exact ⟨V,fun h => (h hd'.2).elim,fun _ _ => hV⟩
      exact ⟨∅,fun _ => rfl,fun h h' => (hd' ⟨h,h'⟩).elim⟩
    choose V hV hV' using hex
    rw [he]
    have hs' := fun p h => (h₁ p h).1
    refine ⟨_,selection_join (V := V) (L := L) hp hr ha
      (mod_coprime (fun p h => (h₂ p h).1) hs' hd E) (fun f hf => layer_stats hp h₂ E hf)
      (fun f hf => (exp_pos _).le.trans (mod_lower hs' E hf)) ?_ ?_⟩
    · intro d h h'
      exact ⟨hV d h',le_of_not_ge fun hle => h' ((layer_omega h₂ h).2.trans
        (Nat.pow_le_pow_right (by omega) hle))⟩
    intro d h h'
    obtain ⟨hl,hu',hc⟩ := h₃ d h h'
    refine ⟨hV' d h h',h₄ d h h',?_,?_⟩
    · change P^r ≤ _
      rw [hP,← pow_mul]
      apply le_trans _ (Nat.mul_le_mul_right _ hl)
      rw [← pow_add]
      exact le_of_eq (congrArg (L^·) (by unfold smallStep; omega))
    · change _ ≤ P^(6*r)
      rw [hP,← pow_mul]
      apply le_trans (Nat.mul_le_mul_right _ hu')
      rw [← pow_add]
      exact le_of_eq (congrArg (L^·) (by unfold smallStep; omega))


theorem offset_mod {k l g : ℕ} (h : k ≡ l [MOD g]) (t b : ℕ) :
    offset t b k ≡ offset t b l [MOD 24*g] := by
  have he := shift_mod t ((h.mul_left' 216).add_left b)
  rw [offset_eq,offset_eq,show 216*g = 9*(24*g) by omega] at he
  exact Nat.ModEq.mul_left_cancel' (by decide : 9 ≠ 0) (Nat.ModEq.add_left_cancel
    (Nat.ModEq.refl _) he)

theorem offset_period {k l g : ℕ} (h : k ≡ l [MOD g]) (t b : ℕ) :
    offset t b k ≡ offset t b l [MOD g] := (offset_mod h t b).of_mul_left 24

def roots (t b u g : ℕ) := (range g).filter fun k => offset t b k ≡ u [MOD g]

noncomputable def rootSize (t b u g : ℕ) : ℝ := (roots t b u g).card

theorem root_one (t b u : ℕ) : rootSize t b u 1 = 1 := by
  simp [rootSize,roots,Nat.ModEq,Nat.mod_one]

theorem root_multi (t b u : ℕ) : multi (rootSize t b u) := by
  refine ⟨root_one ..,fun m n hm hn hc => ?_⟩
  unfold rootSize
  rw [← Nat.cast_mul,← card_product]
  congr 1
  have h (k p : ℕ) : offset t b (k%p) ≡ offset t b k [MOD p] :=
    offset_period (Nat.mod_mod k p) t b
  apply card_bij (fun k _ => (k%m,k%n))
  · intro k hk
    obtain ⟨h₁,h₂⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr (mem_filter.mp hk).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),(h k m).trans h₁⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hn),(h k n).trans h₂⟩⟩
  · intro i hi j hj he
    have hh := (Nat.modEq_and_modEq_iff_modEq_mul (a := i) (b := j) hc).mp
      ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
    exact hh.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)
  · rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    obtain ⟨hi,h₁⟩ := mem_filter.mp hi
    obtain ⟨hj,h₂⟩ := mem_filter.mp hj
    let k := Nat.chineseRemainder hc i j
    have he := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨(offset_period k.property.1 t b).trans h₁,(offset_period k.property.2 t b).trans h₂⟩
    refine ⟨k.val,mem_filter.mpr ⟨mem_range.mpr (Nat.chineseRemainder_lt_mul hc i j
      hm.ne' hn.ne'),he⟩,?_⟩
    exact Prod.ext (Eq.trans k.property.1 (Nat.mod_eq_of_lt (mem_range.mp hi)))
      (Eq.trans k.property.2 (Nat.mod_eq_of_lt (mem_range.mp hj)))

noncomputable def localTerm (t b u g : ℕ) := wt g * invSum g (rootSize t b u)

theorem inv_multi {f : ℕ → ℝ} (hf : multi f) : multi (fun d => invSum d f) := by
  let F : ArithmeticFunction ℝ := ⟨fun n => if n = 0 then 0 else f n, by simp⟩
  have hm : F.IsMultiplicative := by
    refine ⟨by simp [F,hf.1],fun {m n} hc => ?_⟩
    by_cases h : m = 0 ∨ n = 0
    · rcases h with rfl|rfl <;> simp
    push Not at h
    simp [F,h.1,h.2,hf.2 _ _ (Nat.pos_of_ne_zero h.1) (Nat.pos_of_ne_zero h.2) hc]
  let G : ArithmeticFunction ℝ := (moebius : ArithmeticFunction ℝ)*F
  have hg : G.IsMultiplicative := isMultiplicative_moebius.intCast.mul hm
  have he (n : ℕ) : invSum n f = G n := by
    unfold G invSum
    rw [mul_apply,Nat.sum_divisorsAntidiagonal' (fun a b => (moebius : ArithmeticFunction ℝ) a * F b)]
    apply sum_congr rfl
    intro d hd
    simp [F,(Nat.pos_of_mem_divisors hd).ne']
  simp_rw [he]
  exact ⟨hg.1,fun _ _ _ _ hc => hg.2 hc⟩

theorem local_multi (t b u : ℕ) : multi (localTerm t b u) := by
  have h := inv_multi (root_multi t b u)
  unfold multi at h
  dsimp only at h
  refine ⟨?_,fun m n hm hn hc => ?_⟩
  · rw [localTerm,h.1]; norm_num [wt,chi_value]
  · rw [localTerm,wt_mul,h.2 m n hm hn hc,localTerm,localTerm]; ring


theorem copower_product {p m n a b : ℕ} (hp : p.Prime)
    (hm : ¬ p^(a+1) ∣ m) (hn : ¬ p^(b+1) ∣ n) : ¬ p^(a+b+1) ∣ m*n := by
  have hm' : m ≠ 0 := by rintro rfl; simp at hm
  have hn' : n ≠ 0 := by rintro rfl; simp at hn
  rw [hp.pow_dvd_iff_le_factorization hm'] at hm
  rw [hp.pow_dvd_iff_le_factorization hn'] at hn
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero hm' hn'),Nat.factorization_mul hm' hn',
    Finsupp.add_apply]
  omega

theorem root_fiber {p : ℕ} (hp : p.Prime) (hge : 5 ≤ p) (t b u e r : ℕ) :
    ((roots t b u (p^(e+1))).filter (fun i => i/p^(e/6+1) = r)).card ≤ 3 := by
  by_contra! h
  obtain ⟨i,j,k,l,hi,hj,hk,hl,ij,ik,il,jk,jl,kl⟩ := three_lt_card_iff.mp h
  simp only [roots,mem_filter] at hi hj hk hl
  have hd := offset_det (hj.1.2.trans hi.1.2.symm) (hk.1.2.trans hi.1.2.symm)
    (hl.1.2.trans hi.1.2.symm)
  have hn := Int.natAbs_dvd_natAbs.mpr hd
  simp only [Int.natAbs_mul,Int.natAbs_natCast,show (2:ℤ).natAbs = 2 by decide,
    show ((216:ℤ)^3).natAbs = 216^3 by decide] at hn
  have h₀ : ¬ p^(0+1) ∣ 2*216^3 := by
    rw [pow_one]
    have h₂ : ¬p ∣ 2 := fun h => (show ¬p ≤ 2 by omega) (Nat.le_of_dvd (by decide) h)
    have h₃ : ¬p ∣ 3 := fun h => (show ¬p ≤ 3 by omega) (Nat.le_of_dvd (by decide) h)
    rw [show 216 = 2^3*3^3 by decide]
    intro h
    rcases hp.dvd_mul.mp h with h|h
    · exact h₂ h
    rcases hp.dvd_mul.mp (hp.dvd_of_dvd_pow h) with h|h
    · exact h₂ (hp.dvd_of_dvd_pow h)
    · exact h₃ (hp.dvd_of_dvd_pow h)
  have hn' {x y : ℕ} (hx : x/p^(e/6+1) = r) (hy : y/p^(e/6+1) = r) (hne : x ≠ y) :
      ¬ p^(e/6+1) ∣ ((y:ℤ)-x).natAbs := by
    intro h
    have he : x ≡ y [MOD p^(e/6+1)] := Nat.modEq_iff_dvd.mpr
      (Int.natAbs_dvd_natAbs.mp (by simpa using h))
    exact hne (by
      calc
        x = _ := (Nat.div_add_mod x (p^(e/6+1))).symm
        _ = y := by rw [hx,show x%p^(e/6+1) = y%p^(e/6+1) from he,← hy,Nat.div_add_mod])
  have h₁ := copower_product hp h₀ (hn' hi.2 hj.2 ij)
  have h₂ := copower_product hp h₁ (hn' hi.2 hk.2 ik)
  have h₃ := copower_product hp h₂ (hn' hi.2 hl.2 il)
  have h₄ := copower_product hp h₃ (hn' hj.2 hk.2 jk)
  have h₅ := copower_product hp h₄ (hn' hj.2 hl.2 jl)
  have h₆ := copower_product hp h₅ (hn' hk.2 hl.2 kl)
  exact h₆ (Nat.pow_dvd_of_le_of_pow_dvd (by omega) hn)

noncomputable def rootFreq (t b u p e : ℕ) := rootSize t b u (p^e)/(p:ℝ)^e

theorem rootFreq_zero (t b u p : ℕ) : rootFreq t b u p 0 = 1 := by simp [rootFreq,root_one]

theorem rootFreq_nn (t b u p e : ℕ) : 0 ≤ rootFreq t b u p e := by
  unfold rootFreq rootSize; positivity

theorem rootFreq_anti {p : ℕ} (hp : p.Prime) (t b u : ℕ) :
    Antitone (rootFreq t b u p) := by
  apply antitone_nat_of_succ_le
  intro e
  have hh : (roots t b u (p^(e+1))).card ≤ ((roots t b u (p^e)) ×ˢ range p).card := by
    apply card_le_card_of_injOn (fun k => (k%p^e,k/p^e))
    · intro k hk
      obtain ⟨h,he⟩ := mem_filter.mp hk
      have h₁ := (offset_period (show k%p^e ≡ k [MOD p^e] from Nat.mod_mod ..) t b).trans
        (he.of_dvd (pow_dvd_pow p (Nat.le_succ _)))
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos _)),h₁⟩,
        mem_range.mpr ((Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr ?_)⟩
      simpa [pow_succ'] using mem_range.mp h
    · intro k _ l _ h
      dsimp at h
      simp only [Prod.mk.injEq] at h
      calc
        k = _ := (Nat.div_add_mod k (p^e)).symm
        _ = l := by rw [h.1,h.2,Nat.div_add_mod]
  rw [card_product,card_range] at hh
  have h : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [rootFreq,rootFreq,pow_succ,div_le_div_iff₀ (by positivity) (by positivity)]
  unfold rootSize
  have hc : ((roots t b u (p^(e+1))).card:ℝ) ≤ (roots t b u (p^e)).card * (p:ℝ) := by
    exact_mod_cast hh
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq (by ring))


theorem rootFrac_bound {p u : ℕ} (hp : p.Prime) (hu : Nat.Coprime 6 u) (t b e : ℕ) :
    rootFreq t b u p (e+1) ≤ 3/(p:ℝ) * (1/5)^(e/6) := by
  have h₀ : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  by_cases hge : 5 ≤ p
  · have h : (roots t b u (p^(e+1))).card ≤ 3 * p^(e-e/6) := by
      rw [← card_range (p^(e-e/6))]
      apply card_le_mul_card_image_of_maps_to (f := fun i => i/p^(e/6+1)) _
        _ (fun r _ => root_fiber hp hge t b u e r)
      intro i hi
      rw [mem_range,Nat.div_lt_iff_lt_mul (pow_pos hp.pos _),← pow_add,
        show e-e/6+(e/6+1) = e+1 by omega]
      exact mem_range.mp (mem_filter.mp hi).1
    have h₁ : (5:ℝ) ≤ p := by exact_mod_cast hge
    have hh : rootSize t b u (p^(e+1)) ≤ 3*(p:ℝ)^(e-e/6) := by
      unfold rootSize
      exact_mod_cast h
    unfold rootFreq
    rw [div_le_iff₀ (by positivity)]
    apply hh.trans
    calc
      _ = 3/(p:ℝ) * (1/(p:ℝ))^(e/6) * (p:ℝ)^(e+1) := by
        rw [pow_succ,div_pow,one_pow,pow_sub₀ _ h₀.ne' (by omega : e/6 ≤ e)]
        field_simp
      _ ≤ _ := by gcongr
  have hd : p ∣ 6 := by
    have := hp.two_le
    interval_cases p
    · decide
    · decide
    · exact (by decide : ¬ Nat.Prime 4) hp |>.elim
  have he : roots t b u (p^(e+1)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro k hk
    have h₁ := (mem_filter.mp hk).2.of_dvd (dvd_pow_self p (Nat.succ_ne_zero e))
    have h₂ := offset_mod (show k ≡ 0 [MOD 1] by simp [Nat.ModEq,Nat.mod_one]) t b
    have h₃ := h₁.symm.trans (h₂.of_dvd (hd.trans (by decide : 6 ∣ 24*1)))
    have h₄ : p ∣ u := Nat.modEq_zero_iff_dvd.mp (by simpa [offset] using h₃)
    exact hp.ne_one ((hu.of_dvd_left hd).eq_one_of_dvd h₄)
  unfold rootFreq rootSize
  rw [he,card_empty,Nat.cast_zero,zero_div]
  positivity

theorem rootFrac_decay {p u : ℕ} (hp : p.Prime) (hu : Nat.Coprime 6 u) (t b e : ℕ) :
    rootFreq t b u p (e+1) ≤ 12/(p:ℝ) * (4/5)^e := by
  apply (rootFrac_bound hp hu t b e).trans
  have h : ((1:ℝ)/5)^(e/6) ≤ ((4/5)^6)^(e/6) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [← pow_mul] at h
  have hh : ((1:ℝ)/5)^(e/6) ≤ 4*(4/5)^e := by
    apply h.trans
    have h' := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num)
      (show e ≤ 6*(e/6)+5 by omega)
    rw [pow_add] at h'
    linarith [show (0:ℝ) ≤ (4/5)^(6*(e/6)) by positivity]
  apply (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 3/p)).trans
  exact le_of_eq (by ring)

theorem inv_prime {p : ℕ} (hp : p.Prime) (e : ℕ) (f : ℕ → ℝ) :
    invSum (p^(e+1)) f = f (p^(e+1)) - f (p^e) := by
  have he (k : ℕ) : ∑ i ∈ range (k+1), invSum (p^i) f = f (p^k) := by
    rw [← Nat.sum_divisors_prime_pow (k := k) (f := fun i => invSum i f) hp]
    exact (invSum_iff (fun i => invSum i f) f).mpr (fun _ _ => rfl) _ (pow_pos hp.pos _)
  have h := he (e+1)
  rw [sum_range_succ,he e] at h
  linarith

theorem local_prime {p : ℕ} (hp : p.Prime) (t b u e : ℕ) :
    localTerm t b u (p^(e+1)) = (chi p:ℝ)^(e+1) *
      (rootFreq t b u p (e+1) - rootFreq t b u p e / p) := by
  have h : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [localTerm,inv_prime hp,wt,chi_pow,rootFreq,rootFreq,Int.cast_pow,Nat.cast_pow,pow_succ (p:ℝ)]
  field_simp


theorem alt_lower (r : ℕ → ℝ) (hn : ∀ i, 0 ≤ r i) (ha : Antitone r) (E : ℕ) :
    r 0 - r 1 ≤ ∑ i ∈ range (E+1), (-1:ℝ)^i*r i := by
  suffices h : ∀ m n : ℕ, Even m → 0 ≤ ∑ i ∈ range n, (-1:ℝ)^(m+i)*r (m+i) by
    cases E with
    | zero => simpa using hn 1
    | succ E =>
      rw [show E+1+1 = 2+E by omega,sum_range_add]
      have h₁ : ∑ i ∈ range 2, (-1:ℝ)^i*r i = r 0-r 1 := by
        simp [sum_range_succ,sub_eq_add_neg]
      rw [h₁]
      exact le_add_of_nonneg_right (h 2 E (by decide))
  intro m n
  induction n using Nat.twoStepInduction generalizing m with
  | zero => simp
  | one =>
    intro hm
    simpa [hm.neg_one_pow] using hn m
  | more n ih _ =>
    intro hm
    rw [show n+2 = 2+n by omega,sum_range_add]
    simp only [← Nat.add_assoc]
    apply add_nonneg _ (ih (m+2) (hm.add (by decide)))
    simp only [sum_range_succ,sum_range_zero,zero_add,add_zero,pow_succ,hm.neg_one_pow]
    linarith [ha (show m ≤ m+1 by omega)]

theorem local_sum {p : ℕ} (hp : p.Prime) (t b u E : ℕ) :
    ∑ d ∈ (p^E).divisors, localTerm t b u d =
      (∑ i ∈ range (E+1), (chi p:ℝ)^i*rootFreq t b u p i) -
      (chi p:ℝ)/p * (∑ i ∈ range E, (chi p:ℝ)^i*rootFreq t b u p i) := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction E with
  | zero => simp [rootFreq_zero,(local_multi t b u).1]
  | succ e ih =>
    rw [sum_range_succ,ih,local_prime hp,sum_range_succ _ (e+1),sum_range_succ _ e]
    ring

theorem local_lower {p u : ℕ} (hp : p.Prime) (hu : Nat.Coprime 6 u) (t b E : ℕ) :
    1/5 ≤ ∑ d ∈ (p^E).divisors, localTerm t b u d ∧
    1-4/(p:ℝ) ≤ ∑ d ∈ (p^E).divisors, localTerm t b u d := by
  have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [local_sum hp]
  by_cases h : chi p = -1
  · rw [h,Int.cast_neg,Int.cast_one]
    have h₀ : (5:ℝ) ≤ p := by
      have hlo := hp.two_le
      suffices he : 5 ≤ p by exact_mod_cast he
      by_contra! h₀
      interval_cases p <;> norm_num [chi_value] at h
    have h' (e : ℕ) := alt_lower _ (rootFreq_nn t b u p) (rootFreq_anti hp t b u) e
    simp only [rootFreq_zero] at h'
    have h₁ : rootFreq t b u p 1 ≤ 3/(p:ℝ) := by simpa using rootFrac_bound hp hu t b 0
    have h₃ : 3/(p:ℝ) ≤ 3/5 := by gcongr
    have h₄ : 0 ≤ (∑ i ∈ range E, (-1:ℝ)^i*rootFreq t b u p i) := by
      cases E with
      | zero => simp
      | succ e => exact le_trans (by linarith) (h' e)
    have hn := mul_nonpos_of_nonpos_of_nonneg (show (-1:ℝ)/p ≤ 0 by
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) h₄
    have h₅ : 3/(p:ℝ) ≤ 4/(p:ℝ) := by gcongr; norm_num
    constructor <;> linarith [h' E]
  have h₀ : (0:ℝ) ≤ (chi p:ℝ) ∧ (chi p:ℝ) ≤ 1 := by
    rw [chi_value] at h ⊢
    split_ifs at h ⊢ <;> norm_num at *
  let g (i : ℕ) := (chi p:ℝ)^i*rootFreq t b u p i
  have hg (i : ℕ) : 0 ≤ g i := mul_nonneg (pow_nonneg h₀.1 _) (rootFreq_nn ..)
  have ha : 1 ≤ ∑ i ∈ range (E+1), g i := by
    simpa [g,rootFreq_zero] using single_le_sum (s := range (E+1)) (f := g) (fun i _ => hg i)
      (mem_range.mpr (by omega : 0 < E+1))
  have hb : (chi p:ℝ)/p ≤ 1/(p:ℝ) := by gcongr; exact h₀.2
  have hc : 1/(p:ℝ) ≤ 1/2 := by gcongr
  have hd := mul_le_mul hb (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.le_succ E)) (f := g) (fun i _ _ => hg i))
    (sum_nonneg (fun i _ => hg i)) (by positivity)
  have he := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1-1/(p:ℝ) by linarith)
  have h₅ : 1/(p:ℝ) ≤ 4/(p:ℝ) := by gcongr; norm_num
  unfold g at *
  constructor <;> linarith


theorem gross_local {p u : ℕ} (hp : p.Prime) (hu : Nat.Coprime 6 u) (t b e : ℕ) :
    gross (localTerm t b u) (p^(e+1)) ≤ 14/(p:ℝ)*(9/10)^e := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h₁ : rootFreq t b u p e / p ≤ 12/(p:ℝ)*(4/5)^e := by
    cases e with
    | zero => rw [rootFreq_zero,pow_zero,mul_one]; gcongr; norm_num
    | succ e =>
      apply (div_le_div_of_nonneg_right (rootFrac_decay hp hu t b e) (by positivity)).trans
      rw [div_le_iff₀ (by positivity),pow_succ,mul_assoc _ _ (p:ℝ),mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_mul_of_one_le_right (by positivity)
      linarith
  have h₂ : |rootFreq t b u p (e+1) - rootFreq t b u p e / (p:ℝ)| ≤ 12/p*(4/5)^e := by
    rw [abs_le]
    constructor <;> linarith [rootFrac_decay hp hu t b e,rootFreq_nn t b u p (e+1),
      div_nonneg (rootFreq_nn t b u p e) (Nat.cast_nonneg (α := ℝ) p)]
  have h₃ : |(chi p:ℝ)| ≤ 1 := by
    rw [chi_value]; split_ifs <;> norm_num
  rw [gross,local_prime hp,abs_mul,abs_pow,cardFactors_apply_prime_pow hp]
  apply (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _)
    (pow_le_one₀ (abs_nonneg _) h₃)).trans h₂) (by positivity : (0:ℝ) ≤ (9/8)^(e+1))).trans
  calc
    _ = (27/2)/(p:ℝ)*(9/10)^e := by
      rw [pow_succ,mul_assoc,← mul_assoc (((4:ℝ)/5)^e),← mul_pow]
      norm_num; ring
    _ ≤ _ := by gcongr; norm_num

theorem local_model {u : ℕ} (hu : Nat.Coprime 6 u) (t b : ℕ) : model (localTerm t b u) := by
  refine ⟨local_multi ..,fun p hp E => ⟨(local_lower hp hu t b E).1,(local_lower hp hu t b E).2,?_⟩⟩
  rw [Nat.sum_divisors_prime_pow hp,sum_range_succ',pow_zero,(gross_multi (local_multi t b u)).1,
    add_comm]
  apply add_le_add le_rfl
  apply (sum_le_sum fun e _ => gross_local hp hu t b e).trans
  rw [← mul_sum]
  have h : ∑ i ∈ range E, ((9:ℝ)/10)^i ≤ 10 := by
    have he := geom_sum_mul ((9:ℝ)/10) E
    linarith [show (0:ℝ) ≤ (9/10)^E by positivity]
  apply (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 14/p)).trans
  rw [div_mul_eq_mul_div]
  gcongr
  norm_num


theorem full_mass {j : ℕ} {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p ∧ p ≤ level j) :
    ∑ p ∈ S, 20/(p:ℝ) ≤ 80*((j:ℝ)+1) := by
  have he (P : ℕ) (hP : 2 ≤ P) (T : Finset ℕ)
      (ht : ∀ p ∈ T, Nat.Prime p ∧ P.sqrt < p ∧ p ≤ P) : ∑ p ∈ T, 20/(p:ℝ) ≤ 80 := by
    have h := prime_mass hP ht (ρ := fun p => 3/(p:ℝ)) (fun _ _ => le_rfl)
    rw [show ∑ p ∈ T, 20/(p:ℝ) = 20/3 * ∑ p ∈ T, 3/(p:ℝ) by
      rw [mul_sum]; apply sum_congr rfl; intros; ring]
    linarith
  induction j generalizing S with
  | zero =>
    norm_num
    apply he _ (level_ge 0) S
    exact fun p hp => ⟨(hs p hp).1,lt_of_le_of_lt
      (by norm_num [level,Nat.sqrt_le] : (level 0).sqrt ≤ 1) (hs p hp).1.one_lt,(hs p hp).2⟩
  | succ j ih =>
    let T := S.filter (· ≤ level j)
    have ht : T ⊆ S := filter_subset _ _
    have h₁ := ih (S := T) (fun p h => ⟨(hs _ (ht h)).1,(mem_filter.mp h).2⟩)
    have h₂ : ∑ p ∈ S \ T, 20/(p:ℝ) ≤ 80 := by
      apply he _ (level_ge (j+1))
      intro p h
      obtain ⟨hm,hn⟩ := mem_sdiff.mp h
      refine ⟨(hs p hm).1,?_,(hs p hm).2⟩
      rw [level_succ,sq,Nat.sqrt_eq]
      exact lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hm,h⟩)
    rw [← sum_sdiff ht,Nat.cast_succ]
    linarith

theorem all_gain {j : ℕ} {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p ∧ p ≤ level j)
    (E : ℕ) {f : ℕ → ℝ} (hf : model f) :
    8*gain j ≤ ∑ d ∈ (modulus S E).divisors, f d := by
  have h : exp (∑ p ∈ S, 20/(p:ℝ)) ≤ (2:ℝ)^(156*(j+1)*2) := by
    calc
      _ ≤ exp (↑(80*(j+1) : ℕ)*1) := by
        rw [exp_le_exp]; push_cast; linarith [full_mass hs]
      _ = exp 1 ^ (80*(j+1)) := by rw [exp_nat_mul]
      _ ≤ ((2:ℝ)^2)^(80*(j+1)) := by gcongr; linarith [exp_one_lt_three]
      _ ≤ _ := by rw [← pow_mul]; apply pow_le_pow_right₀ (by norm_num); omega
  apply le_trans _ (mod_lower (fun p hp => (hs p hp).1) E hf)
  rw [exp_neg,gain,floorWt,← pow_mul,div_pow,one_pow,mul_div_cancel₀ _ (by norm_num),one_div]
  simpa [one_div] using one_div_le_one_div_of_le (by positivity) h

theorem small_divides {P d : ℕ} (hd : d ∈ Icc 1 P) :
    d ∈ (modulus P.primesLE P).divisors := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hd
  refine Nat.mem_divisors.mpr ⟨?_,(mod_pos
    (fun p hp => (Nat.mem_primesLE.mp hp).2) _).ne'⟩
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  by_cases h : k = 0
  · simp [h]
  have h₀ := Nat.le_of_dvd hl hk
  have h₁ : p ≤ P := (Nat.le_self_pow h p).trans (h₀.trans hu)
  have h₂ : k ≤ P := (Nat.lt_two_pow_self (n := k)).le.trans
    ((Nat.pow_le_pow_left hp.two_le k).trans (h₀.trans hu))
  exact (pow_dvd_pow p h₂).trans (dvd_prod_of_mem (fun q => q^P)
    (Nat.mem_primesLE.mpr ⟨h₁,hp⟩))


theorem select_main :
    ∃ R : ℕ, 6 ≤ R ∧ ∀ j : ℕ, ∃ T : Finset ℕ, Icc 1 (level j) ⊆ T ∧
      T ⊆ Icc 1 ((level j)^R) ∧
      ∀ t b u : ℕ, Nat.Coprime 6 u → 4*gain j ≤ ∑ g ∈ T, localTerm t b u g := by
  obtain ⟨A,hA⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < exp (-80)/exp 1000 by positivity)
    (show (97:ℝ)/100 < 1 by norm_num)
  change epsR A < exp (-80)/exp 1000 at hA
  rw [lt_div_iff₀ (by positivity)] at hA
  let r := 3*A+2
  have hr : 1 ≤ r := by unfold r; omega
  refine ⟨6*r,by omega,fun j => ?_⟩
  let P := level j
  have hs : ∀ p ∈ P.primesLE, Nat.Prime p ∧ p ≤ level j := fun p hp =>
    ⟨(Nat.mem_primesLE.mp hp).2,(Nat.mem_primesLE.mp hp).1⟩
  obtain ⟨T,ht⟩ := full_select (r := r) P hs le_rfl hA.le
  refine ⟨T,fun d hd => ht.2.1 d (small_divides hd)
    ((mem_Icc.mp hd).2.trans (Nat.le_self_pow (by omega) P)),
    fun d hd => mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (ht.1 hd),ht.2.2.1 d hd⟩,?_⟩
  intro t b u hu
  have h₀ := local_model hu t b
  have h₁ := all_gain hs P h₀
  have h₂ := ht.2.2.2 _ h₀
  have h₃ : epsR r ≤ 1/2 := by
    apply (epsR_anti (show A ≤ r by unfold r; omega)).trans
    apply (le_of_mul_le_mul_right _ (exp_pos 1000))
    apply hA.le.trans
    have h₄ : exp (-80) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
    linarith [add_one_le_exp 1000]
  have h₄ := mul_le_mul_of_nonneg_right h₃
    ((show 0 ≤ 8*gain j from mul_nonneg (by norm_num) (gain_pos j).le).trans h₁)
  linarith [(abs_le.mp (h₂.trans h₄)).1]

theorem hit_period (t b u d a : ℕ) :
    ∑ k ∈ range d, hit d u (offset t b (a+k)) = (d:ℝ)*rootSize t b u d := by
  let f (k : ℕ) := hit d u (offset t b k)
  have hs (k : ℕ) : f (k+d) = f k := by
    have he := offset_period (show k+d ≡ k [MOD d] by simp [Nat.ModEq]) t b
    have h : u ≡ offset t b (k+d) [MOD d] ↔ u ≡ offset t b k [MOD d] :=
      ⟨fun h => h.trans he,fun h => h.trans he.symm⟩
    simp [f,hit,h]
  have h : ∑ k ∈ range d, f (a+k) = ∑ k ∈ range d, f k := by
    have he : ∑ k ∈ range (a+d), f k = ∑ k ∈ range (d+a), f k := by rw [add_comm]
    rw [sum_range_add,sum_range_add] at he
    simp_rw [add_comm d _,hs] at he
    linarith
  apply h.trans
  unfold f
  simp_rw [hit_symm d u]
  simp only [hit,← sum_filter,sum_const,nsmul_eq_mul,rootSize,roots]
  rw [mul_comm]


theorem rootSize_le (t b u d : ℕ) : rootSize t b u d ≤ d := by
  have hh : (roots t b u d).card ≤ d := (card_filter_le _ _).trans (card_range _).le
  unfold rootSize
  exact_mod_cast hh

theorem hit_sampling {d : ℕ} (hd : 0 < d) (K t b u : ℕ) :
    |(∑ k ∈ range K, hit d u (offset t b k)) - (K:ℝ)*rootSize t b u d| ≤ (d:ℝ)^2 := by
  let f (k : ℕ) := hit d u (offset t b k) - rootSize t b u d
  have h (a : ℕ) : ∑ k ∈ range d, f (a+k) = 0 := by
    unfold f
    rw [sum_sub_distrib,hit_period,sum_const,card_range,nsmul_eq_mul,sub_self]
  have he : (∑ k ∈ range K, hit d u (offset t b k)) - (K:ℝ)*rootSize t b u d =
      ∑ k ∈ range K, f k := by simp [f,sum_sub_distrib]
  rw [he,zero_block f h]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ range (K%d), (d:ℝ) := by
      apply sum_le_sum
      intro k _
      unfold f
      apply abs_sub_le_iff.mpr
      constructor
      · apply (sub_le_self _ (show 0 ≤ rootSize t b u d by unfold rootSize; positivity)).trans
        unfold hit; split <;> simp
      · exact (sub_le_self _ (hit_nonneg ..)).trans (rootSize_le ..)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_range,sq]
      gcongr
      exact (Nat.mod_lt _ hd).le

theorem inv_est (g : ℕ) (f : ℕ → ℝ) (hf : ∀ d > 0, |f d| ≤ (d:ℝ)^2) :
    |invSum g f| ≤ 2*(g:ℝ)^2 := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (divisor_sq g)
  apply sum_le_sum
  intro d hd
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (show |(moebius (g/d):ℝ)| ≤ 1 by exact_mod_cast (abs_moebius_le_one (n := g/d)))).trans
    (hf d (Nat.pos_of_mem_divisors hd))

theorem ram_sampling (g K t b u l : ℕ) :
    |(∑ k ∈ range K, ram g (l+u) (l+offset t b k)) -
      (K:ℝ)*invSum g (rootSize t b u)| ≤ 2*(g:ℝ)^2 := by
  have he (a d : ℕ) : hit d (l+u) (l+a) = hit d u a := by
    have h : l+u ≡ l+a [MOD d] ↔ u ≡ a [MOD d] :=
      ⟨Nat.ModEq.add_left_cancel (Nat.ModEq.refl _),Nat.ModEq.add_left _⟩
    simp [hit,h]
  apply le_trans _ (inv_est g (fun d => (∑ k ∈ range K, hit d u (offset t b k)) -
    (K:ℝ)*rootSize t b u d) (fun d hd => hit_sampling hd K t b u))
  rw [mul_inv]
  unfold ram invSum
  rw [sum_comm]
  simp only [he,← mul_sum,mul_sub,sum_sub_distrib]
  exact le_rfl

theorem series_rescale {K Y g : ℕ} (hk : K ≤ Y) (hg : 0 < g) :
    |(K:ℝ)*(seriesSum (Y/g)-seriesSum Y)| ≤ 2*g := by
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  apply (mul_le_mul_of_nonneg_left (series_diff (Nat.div_le_self Y g)) (by positivity)).trans
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have h : (K:ℝ) ≤ g*((Y/g:ℕ)+1:ℝ) := by exact_mod_cast (hk.trans (Nat.lt_mul_div_succ Y hg).le)
  linarith


theorem rterm_mean {K Y g : ℕ} (hk : K ≤ Y) (hg : 0 < g) (t b u l : ℕ) :
    |rterm Y g K t b (l+u) l - (K:ℝ)*seriesSum Y*localTerm t b u g| ≤ 8*(g:ℝ)^2 := by
  let N := invSum g (rootSize t b u)
  let B := ∑ k ∈ range K, ram g (l+u) (l+offset t b k)
  have hn : |N| ≤ 2*(g:ℝ)^2 := by
    apply inv_est
    intro d hd
    rw [abs_of_nonneg (show 0 ≤ rootSize t b u d by unfold rootSize; positivity)]
    exact (rootSize_le ..).trans (by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) d)
  have hp : 0 < (g:ℝ) := by exact_mod_cast hg
  have h₁ : |rwt Y g * (B-(K:ℝ)*N)| ≤ 4*(g:ℝ)^2 := by
    rw [abs_mul]
    apply (mul_le_mul (rwt_bound Y g) (ram_sampling g K t b u l)
      (abs_nonneg _) (by positivity)).trans
    have h : 2/(g:ℝ) ≤ 2 := div_le_self (by norm_num) (by exact_mod_cast hg)
    apply (mul_le_mul_of_nonneg_right h (by positivity)).trans
    exact le_of_eq (by ring)
  have h₂ : |wt g * ((K:ℝ)*(seriesSum (Y/g)-seriesSum Y)) * N| ≤ 4*(g:ℝ)^2 := by
    rw [abs_mul,abs_mul]
    apply (mul_le_mul (mul_le_mul (abs_wt g) (series_rescale hk hg) (abs_nonneg _) (by positivity))
      hn (abs_nonneg _) (by positivity)).trans
    exact le_of_eq (by field_simp; ring)
  have he : rterm Y g K t b (l+u) l - (K:ℝ)*seriesSum Y*localTerm t b u g =
      rwt Y g * (B-(K:ℝ)*N) + wt g * ((K:ℝ)*(seriesSum (Y/g)-seriesSum Y)) * N := by
    unfold rterm rwt localTerm B N
    ring
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans (by linarith))

theorem band_main {j D K Y u : ℕ} {T : Finset ℕ} (ht : T ⊆ Icc 1 D)
    (hk : K ≤ Y) (hy : 1 ≤ Y) (hbig : 8*(D:ℝ)^3 ≤ (K:ℝ)*gain j)
    (t b l : ℕ) (hu : 4*gain j ≤ ∑ g ∈ T, localTerm t b u g) :
    (K:ℝ)*gain j ≤ band T Y K t b (l+u) l := by
  have hc : (T.card:ℝ) ≤ D := by
    exact_mod_cast (show T.card ≤ D by simpa using card_le_card ht)
  have he : |band T Y K t b (l+u) l - (K:ℝ)*seriesSum Y*∑ g ∈ T, localTerm t b u g| ≤
      (K:ℝ)*gain j := by
    rw [band,mul_sum,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ hbig
    calc
      _ ≤ ∑ _ ∈ T, 8*(D:ℝ)^2 := by
        apply sum_le_sum
        intro g hg
        obtain ⟨h₀,h₁⟩ := mem_Icc.mp (ht hg)
        apply (rterm_mean hk h₀ t b u l).trans
        gcongr
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq (by ring))
  have h₀ := mul_le_mul (mul_le_mul_of_nonneg_left (series_pos hy)
    (Nat.cast_nonneg (α := ℝ) K)) hu (mul_nonneg (by norm_num) (gain_pos _).le)
    (mul_nonneg (by positivity) (by linarith [series_pos hy]))
  linarith only [(abs_le.mp he).1,h₀]


noncomputable def rest (T : Finset ℕ) (Y K t b i l : ℕ) :=
  band (Icc 1 Y \ T) Y K t b i l

theorem split_band {T : Finset ℕ} {Y : ℕ} (ht : T ⊆ Icc 1 Y)
    (K t b u l : ℕ) : rest T Y K t b (l+u) l + band T Y K t b (l+u) l =
      ∑ k ∈ range K, ∑ d ∈ Icc 1 Y, wt d * hit d (l+u) (l+offset t b k) := by
  unfold rest band
  rw [sum_sdiff ht]
  unfold rterm
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => ram_expand Y (l+u) (l+offset t b k)

theorem full_zero {H n t b K Y : ℕ} (hs : suitable H n t b K)
    (hy : Y ∈ Ico H (2*H)) (l : ℕ) :
    let u := residual n t b
    (∑ k ∈ range K, ∑ d ∈ Icc 1 Y, wt d * hit d (l+u) (l+offset t b k)) +
      (∑ k ∈ range K, ∑ d ∈ Icc 1 (u/(Y+1)), wt d * hit d (l+u) (l+offset t b k)) = 0 := by
  intro u
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro k hk
  let m := residual n t (b+216*k)
  have hr : u = m + offset t b k := res_eq hs.1 hk
  have hd := hs.2.2.2 k hk
  obtain ⟨_,h₈,_,hz₀⟩ := hs.1 k hk
  have hh := common_cut (u := u) (m := m) hs.2.1 (by omega) (by omega) (mem_Ico.mp hy).2 h₈
  have hp : 0 < m := by change split8 m at h₈; unfold split8 at h₈; omega
  have he (d : ℕ) : hit d (l+u) (l+offset t b k) = hit d m 0 := by
    rw [hr,hit_translate]
  simp_rw [he,← partialScore_wt hp]
  exact_mod_cast hh.symm.trans hz₀

theorem family_coprime {n t b K : ℕ} (hf : family n t b K) (hk : 0 < K) :
    Nat.Coprime 6 (residual n t b) := by
  obtain ⟨_,h₈,h₃,_⟩ := hf 0 (mem_range.mpr hk)
  simp only [mul_zero,add_zero,split8] at h₈ h₃
  apply Nat.coprime_of_dvd
  intro p hp hd hm
  have hp' := hp.two_le
  have hd' := Nat.le_of_dvd (by decide : 0 < 6) hd
  interval_cases p <;> omega

def covered (j H K : ℕ) (T : Finset ℕ) : Prop :=
  0 < K ∧ K ≤ H ∧ 16*H ≤ K^6 ∧ threshold (K+1) < H ∧ Icc 1 (level j) ⊆ T ∧
    ∃ D : ℕ, D ≤ K ∧ T ⊆ Icc 1 D ∧ 8*(D:ℝ)^3 ≤ K*gain j ∧
      ∀ t b u : ℕ, Nat.Coprime 6 u → 4*gain j ≤ ∑ g ∈ T, localTerm t b u g

theorem exception_discrepancy {j H K t b n Y : ℕ} {T : Finset ℕ}
    (hc : covered j H K T) (hs : suitable H n t b K) (hy : Y ∈ Ico H (2*H)) (l : ℕ) :
    let u := residual n t b
    rest T Y K t b (l+u) l + rest T (u/(Y+1)) K t b (l+u) l ≤ -(2*(K:ℝ)*gain j) := by
  intro u
  obtain ⟨h₀,h₁,_,_,_,D,hd,ht,hb,hf⟩ := hc
  have he (Z : ℕ) (hz : H ≤ Z) :
      rest T Z K t b (l+u) l + (K:ℝ)*gain j ≤
        ∑ k ∈ range K, ∑ d ∈ Icc 1 Z, wt d * hit d (l+u) (l+offset t b k) := by
    rw [← split_band (T := T) (ht.trans (Icc_subset_Icc le_rfl (hd.trans (h₁.trans hz))))]
    exact add_le_add le_rfl (band_main ht (h₁.trans hz) ((h₀.trans_le h₁).trans_le hz)
      hb t b l (hf t b u (family_coprime hs.1 h₀)))
  have heq := full_zero hs hy l
  dsimp only at heq
  have hx := add_le_add (he Y (mem_Ico.mp hy).1)
    (he _ (mem_Icc.mp (companion_range hs.2.1 hs.2.2.1 hy)).1)
  rw [heq] at hx
  linarith


open Filter Finset Real

noncomputable def restEnergy (U : Finset ℕ) (K t b H i l : ℕ) :=
  ∑ Y ∈ Icc H (16*H), (rest U Y K t b i l)^2

theorem restEnergy_nn (U : Finset ℕ) (K t b H i l : ℕ) : 0 ≤ restEnergy U K t b H i l :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem restEnergy_lower {j H K n t b : ℕ} {U : Finset ℕ}
    (hu : covered j H K U) (hs : suitable H n t b K) (l : ℕ) :
    (H:ℝ)*((K:ℝ)*gain j)^2 ≤ 2*restEnergy U K t b H (l+residual n t b) l := by
  let u := residual n t b
  let E (Y : ℕ) := rest U Y K t b (l+u) l
  have h (Y : ℕ) (hy : Y ∈ Ico H (2*H)) :
      2*((K:ℝ)*gain j)^2 ≤ (E Y)^2+(E (u/(Y+1)))^2 := by
    let Z := u/(Y+1)
    have he : E Y + E Z ≤ -(2*(K:ℝ)*gain j) := exception_discrepancy hu hs hy l
    have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (gain_pos j).le
    change _ ≤ (E Y)^2+(E Z)^2
    nlinarith only [sq_nonneg (E Y-E Z),mul_nonneg
      (show 0 ≤ -(2*(K:ℝ)*gain j)-(E Y+E Z) by linarith)
      (show 0 ≤ 2*(K:ℝ)*gain j-(E Y+E Z) by linarith)]
  have hc := (sum_le_sum h).trans (companion_sum hs.2.1 hs.2.2.1 (fun i => (E i)^2)
    (fun i => sq_nonneg _))
  rw [sum_const,Nat.card_Ico,show 2*H-H = H by omega,nsmul_eq_mul] at hc
  change _ ≤ 2*∑ Y ∈ Icc H (16*H), (E Y)^2
  linarith only [hc]


theorem restEnergy_upper {j s H K : ℕ} {U : Finset ℕ} (hu : Icc 1 (level j) ⊆ U) (hs : 12*s ≤ 2^j) (hk : 16*H ≤ K^6)
    (hh : 0 < H) (t b : ℕ) :
    tri (2*(16*2^s*H^2)) (restEnergy U K t b H) ≤
      1000000000000*(H:ℝ)^5*K^2 := by
  let M := 2*(16*2^s*H^2)
  have hm : (M:ℝ)^2*(1/2)^(2*s) = 1024*(H:ℝ)^4 := by
    unfold M
    push_cast
    rw [mul_comm 2 s,pow_mul,div_pow,one_pow]
    field_simp
    ring
  have h (Y : ℕ) (hy : Y ∈ Icc H (16*H)) :
      tri M (fun i l => (rest U Y K t b i l)^2) ≤
        (K:ℝ)^2*(16*(16*(H:ℝ))^4 + 3244032*(1024*(H:ℝ)^4)) := by
    have hr : ∀ d ∈ Icc 1 Y \ U, 64^(2*s) ≤ d := by
      intro d hd
      obtain ⟨hm,hn⟩ := mem_sdiff.mp hd
      have hi : level j < d := lt_of_not_ge fun h => hn (hu (mem_Icc.mpr ⟨(mem_Icc.mp hm).1,h⟩))
      apply le_trans _ hi.le
      rw [show (64:ℕ) = 2^6 by decide,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    apply (band_variance sdiff_subset hr ((mem_Icc.mp hy).2.trans hk) M t b).trans
    rw [mul_assoc 3244032,hm]
    gcongr
    exact_mod_cast (mem_Icc.mp hy).2
  unfold restEnergy
  rw [tri_sum _ _ (fun Y i l => (rest U Y K t b i l)^2)]
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
  calc
    _ ≤ 16*(H:ℝ) * ((K:ℝ)^2*(16*(16*(H:ℝ))^4 + 3244032*(1024*(H:ℝ)^4))) := by
      gcongr
      exact_mod_cast (show 16*H+1-H ≤ 16*H by omega)
    _ = 53166997504*(H:ℝ)^5*K^2 := by ring
    _ ≤ _ := by gcongr; norm_num


theorem restEnergy_count {j H K s t b : ℕ} {U T : Finset ℕ}
    (hu : covered j H K U) (hs : 12*s ≤ 2^j) (ht : ∀ n ∈ T, suitable H n t b K) :
    (T.card:ℝ)*2^s*(gain j)^2 ≤ 1000000000000*(H:ℝ)^2 := by
  have hK := hu.1
  have hh := hu.1.trans_le hu.2.1
  let M := 16*2^s*H^2
  let E := restEnergy U K t b H
  have hm : 16*H^2 ≤ M := by
    unfold M
    have : 1 ≤ (2:ℕ)^s := Nat.pow_pos (by decide)
    gcongr
    exact Nat.le_mul_of_pos_right _ this
  have he (l : ℕ) (hll : l ∈ range M) :
      (T.card:ℝ)*((H:ℝ)*((K:ℝ)*gain j)^2) ≤ 2*∑ i ∈ range (2*M), E i l := by
    let f (n : ℕ) := l+residual n t b
    have hi : Set.InjOn f T := by
      intro n hn m hm' hnm
      have hz := mem_range.mpr hK
      have h₁ := ((ht n hn).1 0 hz).1
      have h₂ := ((ht m hm').1 0 hz).1
      simp only [mul_zero,add_zero] at h₁ h₂
      unfold f at hnm
      omega
    have hsub : T.image f ⊆ range (2*M) := by
      intro i hi
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
      have := (ht n hn).2.2.1
      have := mem_range.mp hll
      exact mem_range.mpr (by unfold f; omega)
    rw [← nsmul_eq_mul,← sum_const]
    apply (sum_le_sum (s := T) (fun n hn => restEnergy_lower hu (ht n hn) l)).trans
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    change ∑ n ∈ T, E (f n) l ≤ _
    rw [← sum_image (f := fun i => E i l) hi]
    exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => restEnergy_nn ..
  have h₁ := sum_le_sum he
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum] at h₁
  have h₂ : ∑ l ∈ range M, ∑ i ∈ range (2*M), E i l ≤ 1000000000000*(H:ℝ)^5*K^2 := by
    apply le_trans _ (restEnergy_upper hu.2.2.2.2.1 hs hu.2.2.1 hh t b)
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun _ _ _ => sum_nonneg fun _ _ => restEnergy_nn ..)
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))
  unfold M at h₃
  push_cast at h₃
  apply le_of_mul_le_mul_right _ (show 0 < (H:ℝ)^3*K^2 by positivity)
  linarith only [h₃,show 0 ≤ (H:ℝ)^5*K^2 by positivity]




set_option maxRecDepth 8192 in
theorem level_count {j H K s : ℕ} {U : Finset ℕ}
    (hc : covered j H K U) (hs : 12*s ≤ 2^j) :
    ((exceptions (Ico (16*H^2) (64*H^2))).card:ℝ)*2^s*(gain j)^2 ≤
      1000000000000000*(H:ℝ)^2 := by
  classical
  have h₃ := hc.2.2.2.1
  let T := exceptions (Ico (16*H^2) (64*H^2))
  let F (tb : ℕ × ℕ) := T.filter fun n => suitable H n tb.1 tb.2 K
  let S := range 3 ×ˢ range 216
  have hsub : T ⊆ S.biUnion F := by
    intro n hn
    have hm := hn
    simp only [T,exceptions,mem_filter,mem_Ico] at hm
    have ha : a n ≤ 1 := hm.2
    obtain ⟨tb,htb,hf⟩ := suitable_exists ha hm.1.1 hm.1.2 h₃
    exact mem_biUnion.mpr ⟨tb,htb,mem_filter.mpr ⟨hn,hf⟩⟩
  have hsum (tb : ℕ × ℕ) (_ : tb ∈ S) :=
    restEnergy_count (T := F tb) (t := tb.1) (b := tb.2) hc hs (fun _ h => (mem_filter.mp h).2)
  have he := sum_le_sum hsum
  rw [← sum_mul,← sum_mul,sum_const,nsmul_eq_mul,
    show S.card = 648 by simp [S]] at he
  have hcard : (T.card:ℝ) ≤ ∑ tb ∈ S, ((F tb).card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcard (by positivity : (0:ℝ) ≤ 2^s)) (sq_nonneg (gain j)))
  apply he.trans
  push_cast
  linarith [sq_nonneg (H:ℝ)]


theorem level_mul (j : ℕ) : level (j+5) = (level j)^32 := by
  unfold level
  rw [pow_add,← pow_mul,show (2:ℕ)^5 = 32 by decide]

def tilt (j : ℕ) := 2^j+(624*((j+5)+1)+6)

theorem tilt_bound {j : ℕ} (h : 16000 ≤ j) : 12*tilt j ≤ 2^(j+5) := by
  have h₁ := scale_large h
  rw [pow_add,show (2:ℕ)^5 = 32 by decide]
  unfold tilt
  linarith

theorem tilt_eq (j : ℕ) : (2:ℝ)^tilt j * gain (j+5)^2 = (level j:ℝ) := by
  unfold tilt level gain floorWt
  push_cast
  rw [div_pow,← pow_mul,← pow_mul,div_pow,one_pow,
    show 156*(j+5+1)*(2*2) = 624*(j+5+1) by omega,pow_add,pow_add]
  field_simp
  ring

theorem level_gain {j : ℕ} (h : 16000 ≤ j) : (8:ℝ) ≤ level (j+5)*gain (j+5) := by
  have ha := tilt_bound h
  have h₁ : gain (j+5) ≤ 1 := by
    have h₀ : floorWt (j+5) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h₂ : 0 ≤ floorWt (j+5) := by unfold floorWt; positivity
    unfold gain
    nlinarith
  have h₂ : (4:ℝ)*2^tilt j ≤ level (j+5) := by
    unfold level
    push_cast
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    have : 1 ≤ tilt j := le_trans (Nat.pow_pos (by decide : 0 < 2)) (Nat.le_add_right (2^j) _)
    omega
  calc
    _ ≤ 4*(level j:ℝ) := by
      have h' : (2:ℝ) ≤ level j := by exact_mod_cast level_ge j
      linarith
    _ = 4*2^tilt j*gain (j+5)^2 := by rw [mul_assoc,tilt_eq]
    _ ≤ _ := mul_le_mul h₂ (by nlinarith [gain_pos (j+5)]) (sq_nonneg _) (by positivity)


theorem scale_fixed {B H : ℕ} (hH : (B+1000000000)^4 ≤ H) :
    ∃ K, B ≤ K ∧ K ≤ H ∧ 16*H ≤ K^6 ∧ threshold (K+1) < H := by
  let K := H.sqrt.sqrt
  have h : B+1000000000 ≤ K := (fourth_le _ _).mpr hH
  have h₁ : K^4 ≤ H := (fourth_le K H).mp le_rfl
  have h₂ : H < (K+1)^4 := lt_of_not_ge fun he =>
    (Nat.not_succ_le_self K) ((fourth_le (K+1) H).mpr he)
  refine ⟨K,by omega,(Nat.le_self_pow (by decide : 4 ≠ 0) K).trans h₁,?_,?_⟩
  · calc
      _ ≤ 16*(2*K)^4 := Nat.mul_le_mul_left _ (h₂.le.trans (Nat.pow_le_pow_left (by omega) _))
      _ = 256*K^4 := by ring
      _ ≤ K^2*K^4 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring
  · have he : 216*(K+1)+4 ≤ 500*K := by omega
    have hf : 8*(500*K)^2 ≤ (500*K)^3 := by
      rw [pow_succ' _ 2]
      exact Nat.mul_le_mul_right _ (by omega)
    calc
      _ ≤ (500*K)^3 + 8*(500*K)^2 := by unfold threshold; gcongr
      _ ≤ 2*(500*K)^3 := by omega
      _ = 250000000*K^3 := by ring
      _ < K*K^3 := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
      _ = K^4 := by ring
      _ ≤ H := h₁


def periodChoice (R j : ℕ) (T : Finset ℕ) :=
  Icc 1 (level j) ⊆ T ∧ T ⊆ Icc 1 ((level j)^R) ∧
    ∀ t b u : ℕ, Nat.Coprime 6 u → 4*gain j ≤ ∑ g ∈ T, localTerm t b u g

theorem cover_fixed {R j H : ℕ} {T : Finset ℕ} (hr : 6 ≤ R) (hj : 16000 ≤ j)
    (ht : periodChoice R (j+5) T) (hH : (level j)^(32*R*20) ≤ H) :
    ∃ K, covered (j+5) H K T := by
  let P := level (j+5)
  let D := P^R
  have hp : 2 ≤ P := level_ge _
  have hd : P ≤ D := Nat.le_self_pow (by omega) _
  have hD : 1000000000 ≤ D := by
    apply le_trans _ hd
    change _ ≤ 2^(2^(j+5) : ℕ)
    apply le_trans (by decide : 1000000000 ≤ (2:ℕ)^30)
    apply Nat.pow_le_pow_right (by decide)
    exact le_trans (by omega : 30 ≤ j+5) (Nat.lt_two_pow_self).le
  have he : D^20 ≤ H := by
    unfold D P; rw [level_mul,← pow_mul,← pow_mul,← Nat.mul_assoc]; exact hH
  have hb : (D^4+1000000000)^4 ≤ H := by
    have h₀ : D ≤ D^4 := Nat.le_self_pow (by decide) D
    have h₁ : D^4+1000000000 ≤ D^5 := by
      rw [pow_succ D 4]
      have := Nat.mul_le_mul_left (D^4) (show 2 ≤ D by omega)
      omega
    exact (Nat.pow_le_pow_left h₁ 4).trans (by rw [← pow_mul]; exact he)
  obtain ⟨K,h₁,h₂,h₃,h₄⟩ := scale_fixed hb
  have hk : D ≤ K := (Nat.le_self_pow (by decide : 4 ≠ 0) D).trans h₁
  refine ⟨K,by omega,h₂,h₃,h₄,ht.1,D,hk,ht.2.1,?_,ht.2.2⟩
  have h₅ : (8:ℝ) ≤ (D:ℝ)*gain (j+5) := (level_gain hj).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (gain_pos _).le)
  calc
    _ ≤ ((D:ℝ)*gain (j+5))*D^3 := mul_le_mul_of_nonneg_right h₅ (by positivity)
    _ = (D:ℝ)^4*gain (j+5) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h₁) (gain_pos _).le

theorem power_window {R j H : ℕ} {T : Finset ℕ} (hr : 6 ≤ R) (hj : 16000 ≤ j)
    (ht : periodChoice R (j+5) T) (hH : (level j)^(32*R*20) ≤ H) :
    (exceptions (Ico (16*H^2) (64*H^2))).card * level j ≤ 1000000000000000*H^2 := by
  obtain ⟨K,hk⟩ := cover_fixed hr hj ht hH
  have hh := level_count hk (tilt_bound hj)
  rw [mul_assoc,tilt_eq] at hh
  exact_mod_cast hh


theorem power_prefix {B P : ℕ} (hb : 3 ≤ B)
    (hw : ∀ H ≥ B, (exceptions (Ico (16*H^2) (64*H^2))).card * P ≤ 1000000000000000*H^2)
    (N : ℕ) : (exceptions (range N)).card * P ≤ 32*B^2*P + 1000000000000000*N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hn : N ≤ 32*B^2
    · have he : (exceptions (range N)).card ≤ 32*B^2 := by
        apply le_trans (card_filter_le _ _)
        rwa [card_range]
      exact (Nat.mul_le_mul_right P he).trans (Nat.le_add_right ..)
    let H := (N/32).sqrt
    have h : B ≤ H := by
      rw [Nat.le_sqrt,Nat.le_div_iff_mul_le (by norm_num),mul_comm _ 32,← sq]
      omega
    have hl : 32*H^2 ≤ N := by
      rw [sq,mul_comm,← Nat.le_div_iff_mul_le (by decide : 0 < 32)]
      exact Nat.sqrt_le _
    have hu : N ≤ 64*H^2 := by
      have h₀ := (Nat.div_lt_iff_lt_mul (by decide : 0 < 32)).mp (Nat.lt_succ_sqrt' (N/32))
      change N < (H+1)^2 * 32 at h₀
      nlinarith
    have h₁ := ih (16*H^2) (by nlinarith)
    have h₂ := hw H h
    have h₃ := Nat.mul_le_mul_right P (range_split hu)
    rw [add_mul] at h₃
    omega

theorem level_big {j : ℕ} (h : 16000 ≤ j) : 3 ≤ level j := by
  apply le_trans (by decide : 3 ≤ (2:ℕ)^2)
  exact Nat.pow_le_pow_right (by decide) ((show 2 ≤ j by omega).trans Nat.lt_two_pow_self.le)

theorem power_level {R j N : ℕ} {T : Finset ℕ} (hr : 6 ≤ R) (hj : 16000 ≤ j)
    (ht : periodChoice R (j+5) T) (hn : level j^(32*R*20*2+1) ≤ N) :
    (exceptions (range N)).card * level j ≤ 1000000000000032*N := by
  have hb : 3 ≤ (level j)^(32*R*20) := (level_big hj).trans (Nat.le_self_pow (by omega) _)
  have h := power_prefix hb (fun _ hh => power_window hr hj ht hh) N
  rw [pow_succ,pow_mul] at hn
  rw [mul_assoc 32] at h
  omega


theorem between_levels {E J N : ℕ} (he : 0 < E) (hn : (level J)^E ≤ N) :
    ∃ j ≥ J, (level j)^E ≤ N ∧ N < (level j)^(2*E) := by
  let p (j : ℕ) := (level j)^E ≤ N
  let j := Nat.findGreatest p N
  have h (i : ℕ) (hi : p i) : i ≤ N := by
    have he' : E ≠ 0 := by omega
    exact Nat.lt_two_pow_self.le.trans (Nat.lt_two_pow_self.le.trans
      ((Nat.le_self_pow he' (level i)).trans hi))
  refine ⟨j,Nat.le_findGreatest (P := p) (h J hn) hn,Nat.findGreatest_spec (P := p) (h J hn) hn,?_⟩
  by_contra! h₁
  have h₂ : p (j+1) := by unfold p; rw [level_succ,← pow_mul]; exact h₁
  exact Nat.findGreatest_is_greatest (P := p) (n := N)
    (show j < j+1 by omega) (h _ h₂) h₂

theorem powered_count :
    ∃ E : ℕ, 0 < E ∧ ∀ᶠ N in atTop,
      (exceptions (range N)).card^E * N ≤ (1000000000000032*N)^E := by
  obtain ⟨R,hr,hR⟩ := select_main
  let e := 32*R*20*2+1
  have he : 0 < e := Nat.succ_pos _
  refine ⟨2*e,by omega,?_⟩
  filter_upwards [eventually_ge_atTop (level 16000 ^ e)] with N hn
  obtain ⟨j,hj,hlo,hhi⟩ := between_levels he hn
  obtain ⟨T,ht⟩ := hR (j+5)
  have h := power_level hr hj (T := T) ht hlo
  apply le_trans (Nat.mul_le_mul_left _ hhi.le)
  rw [← mul_pow]
  exact Nat.pow_le_pow_left h _

theorem exceptional_power_saving :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ᶠ N in atTop,
      ((range N).filter (fun n => a n ≤ 1)).card^E * N ≤ N^E := by
  obtain ⟨e,he,h⟩ := powered_count
  refine ⟨e*2,by omega,?_⟩
  filter_upwards [h,eventually_ge_atTop ((1000000000000032:ℕ)^(e*2))] with N hn hN
  change (exceptions (range N)).card^(e*2) * N ≤ _
  by_cases h₀ : N = 0
  · simp [h₀]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero h₀)
  rw [mul_assoc,← sq]
  have h₁ := Nat.pow_le_pow_left hn 2
  rw [mul_pow,← pow_mul,← pow_mul,mul_pow] at h₁
  exact h₁.trans (by rw [mul_comm _ (N^(e*2))]; exact Nat.mul_le_mul_left _ hN)


end A275299
#print axioms A275299.exceptional_power_saving
