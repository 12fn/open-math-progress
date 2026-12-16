import OMAStatements.S_oeis_a275299

-- Problem: A275299: Number of ordered ways to write n as x^3 + y^2 + z^2 + w^2 with x + y - z a square, where x,y,z,w are nonnegative integers with y 
-- Upstream: formal-conjectures statements/oeis-a275299.lean:0 (declaration OMA.S_oeis_a275299.main)

-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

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


def listedInputs : Finset ℕ :=
  {0, 5, 8, 20, 24, 59, 71, 79, 119, 184, 575, 743, 764, 1471, 2759}

def digitQuad (c : ℕ) : Quad :=
  let t := c/64%4
  let d := c%64
  let y := c/256%256
  (t^2+d,y,y+d,c/65536%256)

def quadValue (q : Quad) : ℕ := q.1^3+q.2.1^2+q.2.2.1^2+q.2.2.2^2

def smallSquare (q : Quad) := q.1+q.2.1 ≤ q.2.2.1+1

def pairOK (n : ℕ) : Prop :=
  ∃ q ∈ reps n, ∃ r ∈ reps n, (q ≠ r ∨ n ∈ listedInputs) ∧
    (5519 < n → smallSquare q ∧ smallSquare r)

def pairTest (n c d : ℕ) : Bool :=
  let q := digitQuad c
  let r := digitQuad d
  quadValue q == n && quadValue r == n &&
    (!(q.1 == r.1 && q.2.1 == r.2.1 && q.2.2.1 == r.2.2.1 && q.2.2.2 == r.2.2.2) ||
      decide (n ∈ listedInputs)) &&
    (decide (n ≤ 5519) || (decide (c/64%4 ≤ 1) && decide (d/64%4 ≤ 1)))

def verifyPairs (lo : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, z => pairTest (lo+k) (z/281474976710656^k) (z/281474976710656^k/16777216) &&
      verifyPairs lo k z

def sectionOK (lo hi : ℕ) := ∀ n, lo ≤ n → n < hi → pairOK n

theorem digit_mem {n c : ℕ} (h : quadValue (digitQuad c) = n) : digitQuad c ∈ reps n := by
  let t := c/64%4
  let d := c%64
  let y := c/256%256
  refine ⟨Nat.le_add_right y d,⟨(t:ℤ),?_⟩,h⟩
  change ((t^2+d:ℕ):ℤ) + y - ((y+d:ℕ):ℤ) = (t:ℤ)*t
  push_cast; ring

theorem digit_small {c : ℕ} (h : c/64%4 ≤ 1) : smallSquare (digitQuad c) := by
  have := Nat.pow_le_pow_left h 2
  simp only [smallSquare,digitQuad]
  omega

theorem pair_sound {n c d : ℕ} (h : pairTest n c d) : pairOK n := by
  simp only [pairTest,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨h₁,h₂⟩,hne⟩,hs⟩ := h
  refine ⟨_,digit_mem h₁,_,digit_mem h₂,?_,?_⟩
  · rcases hne with h|h
    · left
      intro he
      rw [he] at h
      simp at h
    · exact Or.inr h
  intro hn
  obtain ⟨h₃,h₄⟩ := hs.resolve_left hn.not_ge
  exact ⟨digit_small h₃,digit_small h₄⟩

theorem decodeSound (lo k z : ℕ) (h : verifyPairs lo k z) : sectionOK lo (lo+k) := by
  induction k with
  | zero => intro n hn hx; omega
  | succ k ih =>
    rw [verifyPairs,Bool.and_eq_true] at h
    intro n hn hx
    by_cases he : n = lo+k
    · rw [he]; exact pair_sound h.1
    exact ih h.2 n hn (by omega)

theorem joinCert {l m r : ℕ} (h₁ : sectionOK l m) (h₂ : sectionOK m r) : sectionOK l r :=
  fun n hl hr => if h : n < m then h₁ n hl h else h₂ n (by omega) hr



theorem pair_conclusion {n : ℕ} (h : pairOK n) :
    0 < a n ∧ (a n = 1 → n ∈ listedInputs) := by
  obtain ⟨q,hq,r,hr,hqr,_⟩ := h
  refine ⟨(Set.ncard_pos (finite_reps n)).mpr ⟨q,hq⟩,fun he => ?_⟩
  refine hqr.resolve_left fun hne => ?_
  have hh : 1 < a n := (Set.one_lt_ncard (finite_reps n)).mpr ⟨q,hq,r,hr,hne⟩
  omega

theorem pair_restricted {n : ℕ} (h : pairOK n) (hn : 5519 < n) :
    1 < (reps n ∩ {q | smallSquare q}).ncard := by
  obtain ⟨q,hq,r,hr,hqr,hs⟩ := h
  have hnot : n ∉ listedInputs := by
    simp only [listedInputs,Finset.mem_insert,Finset.mem_singleton]
    omega
  exact (Set.one_lt_ncard ((finite_reps n).subset (Set.inter_subset_left ..))).mpr
    ⟨q,⟨hq,(hs hn).1⟩,r,⟨hr,(hs hn).2⟩,hqr.resolve_right hnot⟩

theorem finish_tail (h : sectionOK 0 16384)
    (ht : ∀ n : ℕ, 16384 ≤ n → 1 < a n) :
    ∀ n : ℕ, 0 < a n ∧ (a n = 1 → n ∈ listedInputs) := by
  intro n
  rcases lt_or_ge n 16384 with hn|hn
  · exact pair_conclusion (h n (Nat.zero_le _) hn)
  · have := ht n hn
    exact ⟨by omega,fun _ => by omega⟩



section

set_option maxRecDepth 8192 in
private theorem cert0_128 : sectionOK 0 128 :=
  decodeSound 0 128 3222905918105242261531727790378264191409698070073383404048613911532404873804372147830463701662173021435428928627286492917302179353975754188399818052313560733778142365678973239492257852039825198549911265039140740237375169620347808349701958456011445513005462672379812835003510202686062046845285849026984594454851062509287343310389498666390310816524169450481737783016867513777397972611488971723429443792898188324125367654491031517012324114784159713451269481369388110356594314584413984512021421626066741486026246866998224229507176416481563694795848958101368035203182478541395078389632044199264544529777690624200055512968029518078888441763155925872215120890249278214982761460785141572644523695611613806686552159242935858952328485151071940278734470129734845694017995397969872012941432985512406321204871819604101321742909168418716555874866461899280629798619021047462930539514061456704278426836557146722005754878106681205406594409644015024930776384601731713675985785614887490988779107060154767356600543389738489409760034468840133849147773917480138343149093831735838797882397231418707956196153504108293692322576425147084864151982346551475978729991650255422485313578199950529461378969083279976161530599975929181207970468893220074323760961101256115167146572401320423461145076903145403311809304428528540447491335964735316846331437174325932786789459783158213818629628669295336880446996191346477915224219616433548250826768343952181788032459683851011023827529537628109612522608216967401931153448300062127857277841844640494124450324812888367291210791824509025668390756487664816992630216197253586351570654095269658051222807424675979318324780090792692064402503349806080635652733331154145986365847601984743090629816777172047868474628405185271482584395971081014126701242304037978801103348493122677298371714239202618032753559437344605788350070533962883525755141095424 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert128_256 : sectionOK 128 256 :=
  decodeSound 128 128 1058987993412343528630235159160722407394645722032158356679441689529793179038384327419495875468405746009638933307971699969317780507422278673779064434695702257124393521439399785483785906671076128253405988506141768012091585736435809714359078902413328532825754956595963319210652215472942245456768959564814840297427332963327704674768562373374327836913492058313920939602445898250085799510585770904836298976516400386481775682446701319944650853392608112166636672627327463762063628980150382726802998779278852870251955401156442641454036909603932120908601788872048739989791808326920683154781308144253934747213742417323915454339215528462826209469932673395613456869020910173191215035718637995626124937681025746663070558190862828167493124208462279757586010908978382863706119818406030531473661768860587001622038602576572238714228809766362880650419907360566711633822865740528189194383815487596491836670867370899636360221514845426750984589939316078522448334556587912907029995045784908975515956583824126140193158004697132940286984741577253082955205741651479130120060001450925818296462940381775668106214601247396313266653976873937287916935349943394247042452827639897335204795727497151828933486561015361057414737687801461794876801304750266329426155717712483230562474626200554886329986919044361353627131579527807845819442205802767083647266546681236401363092318750096951318840062854066861021993034648787907061427419400900854190527422041395550282971664778170272671799550821519636552674465887561842004042618284639880292788460446157464058333295075765690461377435184023264945228459665010150227461963043003571504378271227102828189791715994104770775428012241203555084510394349497478167098811494479498214805902371086039443839877995985113090259145735804364303522517674868846976252750381613428396679571300682588678590855158849960374060596088207121334049012641233313954510556628992 (by decide +kernel)

private theorem cert0_256 : sectionOK 0 256 := joinCert cert0_128 cert128_256

set_option maxRecDepth 8192 in
private theorem cert256_384 : sectionOK 256 384 :=
  decodeSound 256 128 2112692972823042404957117121140513532338433231752912322671710565098026746457423448663691819847952370373345518579369206711526080662135296421820067395664669934957632915548376810138787748644422822842868564517045628684991739877564628075343524066319920551068599139989872505578599399795588498304511662932298855787636512721663420936817304618906507806992283854121680429931975535640154662099379982148578363464638734303240082889064794497665153721081840946783558431163024195759929780975127598054791177592069608786789550434024395431236460208528068404660097552072968473805507569010111466970976164763109313676704867081816830167369003474803424201753627735654626742165925840389733840918117728606177282527056260030259791042365875962638370047295261519645792648007083293828146534431970841350828676005949254459957772815782213892619265001081366751944855136898354155379246768080742069275435261724450777717197794629695619053247279132424020059574175247128278577393838026066007934124343386380005796488704668268300033199262033092628025192323750065432284833769667006334861404239978888022048292703545659876585199943450199465729439052176136532990605674454260066741566856458410462602465524456778548361289971018461298844851503812226365415466149850948714526408139188041473106768568123963146738678317920374283765900688077771597861381697702556984200229159287205573095083601196188420594597644221440195477480445092391576330135808376077639910173253477546859242873377966067349479708576682441446890247648684405501901869921068364514529390245819641793211601127226114897525914383062133252680201766119541743433475531256632473905710453665302985142730848485296537798335202988230604214726875576915277430019907461665873993973944549933088043381069597623513442342663374307792954437544959261282388933499255621844344935689978633009502597349070139224314048927841811719048826349156443730956303517876224 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert384_512 : sectionOK 384 512 :=
  decodeSound 384 128 2505005952821937332850722106543409868889162365118893858345387131662973890815192397869607115222818146751027807254272554716722334872178746496963354061114927446656396206458627438960426780888672342070775159754432131112258923172230130957945917494989209824093384182501012167299345997653220435611562342741733359333559999803155786706098652465825489281002932395680116401394831507946963979954317790180297507142241721870228491013004311216365454472962620485412958318201524682057286522174706591891459982855435764357400567491910604721003346144884403975826256502892941610634060324608160656718082968568433699628676510157639045593329818291170133500035990056432107707098703663433524014427622650213350920373469209298648068851082160917937674922894631221722764561907925047711501913480205929412851749630628294031022417703103327500095869482775404062863069073010308830278035753350333131955290932953194589279558186924127445207184840550526963907737342271889126157866467454420688037636923132742823651428764506843631086835045384793613062737343699209480362987664346457980537470566878716957795452527550420010104100811870746844996522817924802989974390769316026781859556331938798871169843109817890316499173780800779264959362621160806382807612227486523293564738147185152843484929305678410336495356033337344913547219455792204291330890419636669844801850608973086699596881854803302240420967129751148589084286551233243492712157014581186967458766495526143440597015087583891792840704758232355757295681345051209364912704495898625890815584608693187894575212231522658376105025599745678164465345115500860707264976663499301870350621272941290092157293149858721602950802762133064578687524348471152206403474267476551637194668532978764489185114149996565680576599465650488001881917750911994540014453974843901828420338595620634815130457726608079024836142673390574685479728016039337485621722302384128 (by decide +kernel)

private theorem cert256_512 : sectionOK 256 512 := joinCert cert256_384 cert384_512

private theorem cert0_512 : sectionOK 0 512 := joinCert cert0_256 cert256_512

set_option maxRecDepth 8192 in
private theorem cert512_640 : sectionOK 512 640 :=
  decodeSound 512 128 667966743827875312074918457049187807703858206436119025514887141076592133250538148701573695309104443892174594483257712801411771943570166826173662101905496000226859623622907786752016450424608439791971257184207318182342916841664090762016439289091196332555981400143180118507071264986445598897671168798726527029840770304740992582228139664214635563538006995158858049325524563019938142252904677842711215007817767971177864043835514906370837703470420628940549575820707842982192742359962146862447191674406447071001373458555870950750972400029069951151008467123372163290037236786822234071595282887194348585807447346071623012036267449219197865221440192723374008453403502050116093771232857375943839527223387114835884635642813771273555558528160309309044014067538839375370633660978148548028924908972019285197774223093383118580487495250054255405095279448230358801954039260599097280920759006921388232432223405897334300838373903660205013415202933657729221939997522641088198031941900383650151859261809928704445301594858897338574155732780356743143163421045590732195911649999676344176673273667835480113020810153012728283110500011578116711738636182183258235805684753487709560221555480758118304439236254948084693488129015181161794596189331439568878242731450836878412424993478882428342617096002207367615825144529964195826501797637774778230779552780735228765916387650559157507162585050022237201821032405942626610996547166479313805108972819199571190723416197277619486004043190803164256159619066189065891210113968817006141852262980259290300977328877814344462243505629625225922982619279020246466744050941396060738642180945161329211408289692037977293117763728591128473454710807407395836119543890817163625544901621406527461668000959055847326791664702386745413364629691937404845459177746716105839725548745955918746521450145503749276907178478359905631446874834498125893349125656576 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert640_768 : sectionOK 640 768 :=
  decodeSound 640 128 3168458076187059976855752635904292358970117746145928800039546499857040306346284002142701197729956875939457915612569779471975139057952278543614338377976278943116247939119387062297802653894211227773540424278792641668282212269120795095705941902668356448261628588661049014551432918974750512651062721844801627111282779155913118025814296891459707294401652797814493521877854319902811883812018271849510148785440091980970163797218651995412772071243023086870189582235064740798635580839206971012544488646651502434410428408906953414151069848160198579494515870987762514890344292787234970070825770186290221675181666305551580208322312480227411533964489724546026658393390933599752317252293430477282466206063415793340742195115129630224731491835222008146718777363618951784397228627913631288335546769812639039013783421703747568867072254976560778295484035585889388617429977664079807542174248002861976554848955295618062969109547411379005631389246029357742006128416279788097031515967597630807816314440015431919452939709489088934995651623471536132134924521623754868343130996243364808041432045173700490785526152310810386500094139520223122379440204982669279846808261838257267652817673739526237827271229104603854409068497188141789314127875520563886185257768421039344130389165340748535133632862480814667073047103965213076792281987917590595607873492080177051385084069672087298810853101030864586326348014048951343256805787751346660713360274473432246895877202086501161592193329899087733403407655830329345722817512462776250241075551503482161864236480570253154005426185436554993583918139654065563687912754742806083354461042485672292317420436339878318454808076669046067891953449746733105910475975790855882418117319166274926025157212079122955451290967431932389131753753061829429995353900042777007906295013257582537222451892168983901856068123073249741833486503743038362642333919874819 (by decide +kernel)

private theorem cert512_768 : sectionOK 512 768 := joinCert cert512_640 cert640_768

set_option maxRecDepth 8192 in
private theorem cert768_896 : sectionOK 768 896 :=
  decodeSound 768 128 1591505674191203681198567296427233351576046229895551512215224655428730920016032763579953632507666347364708947325854054875158338474167675210361247791693104629386870844274452181249138599779707490935518652121617698518122274179672765454212581804843587611965156120991540548056906942399482063868945161019866182619048477651989038081164943395661670767099216383920585581564741748187011226385006024951425740394234110355367461756849335436097269700143066623136178527594555674870824497288141920640076905444068584288326369890779437658287796818779619093605569677904041630289283375818000476276239304123241682444769265900602247903640458317374360732778610135623684528035550956805640002883980745954596829676006918120894352282660036590924223834672840349923044944239217593520778970742954175520347192477378783931469188175607138138499197176287694907651445942583977840706755924102156712135148961147354545093356365488184160210879794387050988224798839841634112605573189589178628782090584874905846062509934216555176264937196569206137097071046276822402692224209784760914672996840688520710873204379733335054598831910072246180842753689521133481520708736084514620186249972813875292899975979785371593449457197704554110096272618743782535287524435893656024772742949518388848625074131158777788695095070846678420863516827636145675086205411086609590755538793386959922956161785486952221603061428002564092113118688539828735037860789323366307086907457563208159431412287827117898127083519947232219597749744705376258061570051142923130330945104407949144475728387987374844959387721251178163054125573927767435861849728604214671541429748601245513201398486824304113414478254891247735081347299158926938642355091812711539147156834273254698235255266494157316192123247143727081381491273572047322020541366151020079115374594082301504610165048691523974856629383792706246817209859249601524242134508507136 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert896_1024 : sectionOK 896 1024 :=
  decodeSound 896 128 3828051903014060695530598288086081324178863106706082043952146535912745914756824821951922164437640912493272834595056114096082979694854089678663340961632798175368518702327209708777532367269213078186364288583752389059863488395391341936698836186246182162245995691172814755578383053902156373777030391271248753866461279805945095378306854055629947091413328244266485634610270003918845565455239551404920819550600286813455717044971897887093275132012654924167222061130977788926359403595873568621931139143679078886055497192161275892075831333322202730879551084914457833345139636279350676612450180077997045440181830143783929450037807487448693515970368629738043571624076155677074282088599931476597524541605217797299588086248431621835896418077950686425722131855704929075287235194969469800785818424692961623917024047636000204899034306286244267366802881946933897619632490846704320892399134240910040985765166927307741315517756047690931277847557787907886997801669330312126013188888921689517926779405910188591570033783193313222503482399459217241812251010518326545659882076275035033166457043139059201684729249430358245021699328114159578875350629519990758020544734470528494087951927917179558293548843703375040536936966138861078466490779919669509158806601899663637491649860049621450722644921677626491307782578807719282163863054993218619758419846597941105689600037412134013241805318674067115069324774191775529417281173808355169782574917926498086681274221804021934217791317619243507109329267171286226294473244727329785823982299988759750676328559470782673204737417820835243076110860302501843648587428637136920507985988866095924307294878654446834080102944634206846264028371137654947179529468344742000029374002192872284777036317325470292902550080576338664277757456026261494500901781267886406591025930320995177577040737404436676264312185937657996745017786918331908555476104778754 (by decide +kernel)

private theorem cert768_1024 : sectionOK 768 1024 := joinCert cert768_896 cert896_1024

private theorem cert512_1024 : sectionOK 512 1024 := joinCert cert512_768 cert768_1024

private theorem cert0_1024 : sectionOK 0 1024 := joinCert cert0_512 cert512_1024

set_option maxRecDepth 8192 in
private theorem cert1024_1152 : sectionOK 1024 1152 :=
  decodeSound 1024 128 3566943191260913603445834609327411673962356919750084732940137281080334075412532301561080621263113792088435709889221626075948344234857668787155269346225277362345125815547495951133643398948023732643721513493091679084623766651445042759736989130519394804183702915579132085626104202494799916941516552765699586087321285592084604980541408572542588705930903973561236268945162140473690594043718580279339688016063168351370951407625919756507906199502040829378954051714638772525629119892704684541396953950503498956855889744071060103093119960077246801963928684782944830355229400943637244831830677478230750529388742700956253551126913920361198392062647229585628184989724333738567615630396807104718373717720238699656402715091034472349701442693388018253571055977816271067022015751085077034781918988531585266833369590984196946273304909687138656563336968579114755661683384666590785771828365927371884844322389600918335301642081307667897720032522641082470107047598712741468164874425410979423946035285766355927405260496139759203417684041684361265522538014825360136256044493423600835714629366019154996639169665630845620153328672451845149156818215611396026938415567973149657408262195643082500564395337480365074746992806670970020727337284278912032955912235282646657488917130393050691891942945492001187876171171736664955611954718948027706925792129713586147249689871804709461862574127687493238059509477589738071158172341500671125928262744172247636277061203180996464086578674932686750276824326103235515097283732301498379364778709836645668610865602479502830595621379220181726057667378309623973797078028108134922637837012552438103974908115880072827704184672006302836939608636132699661193001232973857617512030200631560036375054192125446299364791514905617990293620056126586829805063280513331309288217743859470056508635769182656620299099018012126893974093477314092646227934854512640 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert1152_1280 : sectionOK 1152 1280 :=
  decodeSound 1152 128 3040098701487922906555365445586041184986658355165952777774344950564242632848649010079739815152786391793536921138001795292091406745323715262515385005417944151357677357328448364430334638413891471776356703132199139968005025293123470923179157574397725289476876648488845086236091605183830807771334586481848501828317197548135633087049433689116376869629849980829253372913136634606996138652694167008316998744630860895961131671803800853295722626229061728887007704968981788065705318166160766266789766635491713233470781783006179993448392932509575531190782742200738531951228377265430873736673673966981324533006441731293486703994426023397576619643978504214866560450744318960028919206469823359448656574818930095794597085798332253753973862652781860548503113966859003261661230881951213593702272183313084331802943415227377852810661615028143309449724263665616091529466391125955342513426512176086032971092964366713191637014569596229314310701103219175944812976763487985972402090259148574263113016101402921935492006357598751988545543189733254771509587278625440358561193595002423543718744483452376633541110113892928701420609817493832905066369142236446124899801575493911228361197768093856663704760049479478061176746718918354734335072038810383420756879504364025030003834794043832383633829610351195421612777188498686634931969703428275909684205335204378078097362034559439902614604414284642382997868564799611184659588888775360289256640254476743412187892339946646461717293566719312693979162707191555090485954212992822245668600527614151598490099471080298881320066643765205772802585813194993051337713690782019244346701407629138903688360427342065595816550574191128811728245814370148925858161435825005060611926552520962422896686614225443745797720556452044443857990858183992624022885136518578934344556703263064024391680057694571093941744217507470328345039831973275351741495609657344 (by decide +kernel)

private theorem cert1024_1280 : sectionOK 1024 1280 := joinCert cert1024_1152 cert1152_1280

set_option maxRecDepth 8192 in
private theorem cert1280_1408 : sectionOK 1280 1408 :=
  decodeSound 1280 128 145234360334773858028298146060062150474813499098288489039607749085131931607169940593575552749771781065676891866271742914272256680304550456484694447054892920574527748446324890063135984153645223128457124356289513922200516650909102052711941519389118548359304002708934012877412145480173667473833432265001788514831852325931055246573896230622730971600527934529933002231132725073626077265906008369939296761000736530410616264553098618587423706558173053643767431816127619341447653397864102766596635028716171890712350745978648688156882471266193335525273747457383807199092626544156285660137034445003969881464162437991868142829343537563785773858344433808737525130346455622141186972535450371241392604731979672382345717303296077164873961778597146638443974757646808218702897423337851383949595139951747521929109648566228857664768265613445821276629805367189926440214024670862111307861369612689224531884008881391933370982263879235629175855039566332808076493649759778581705810517330354750146216538793006725095120949185722320574764302184839059984850875730655625543527287167185917719252653549074321672133665481556448892406014989160331426528344050146903838022460071169651464278559041405304476121434697406923602815026028034767196905439254978519341554647104328069599303291461485378270606946247983151900081781083033308896703565668060751919196097256038827837085474044633057548261703510580642831789710718891575842516903483259323579250582825441564196899308748203992563765964773934888405653043876648903410596124041272381498425380575765827436066302676292432114086305833795141313204622833128134189247954278774876080141960785574176046198857141212536981448853888019902243538801492344941733912598440732729947429744056715888809949291712260733869777423267768608810905303997036117540945316039900517013456701692820174241188404992037237388434479953042438044036378332741852758706115187715 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert1408_1536 : sectionOK 1408 1536 :=
  decodeSound 1408 128 1193805454229000334956331546604600289800972821235576545104742188391013330155157338085688088625283547127724227017976494324598944110126217796678154092508692191994257993489425246342344904736993625692780723220455584319389171054073353582601869826339397581313626238829741902138550508583545494660553914051541485010529677544109946445135321199726071306768020062190425149877508751498382744399237552712987754172814202887749481914096156431840926238202369181841328251849690450869477549079550861351094416664180440578934431334888641624505536103937376209991272694550437604409238244729752643706423449631513039518982598337020494695795533373293327065264082194428208765350944262239087027286647440851781539211096853547326587491014713533122279677821790387465409900514069802909919478943094873350147256609901004123162724686182294110516569333500546835464169780324709236432225992207938097220885048099581892383919159695131960786617396599453539964266970049480205567733889781022332986570083767182183318858960368885724634793815268804929923927705419609504016808554275362084735861179376135935440713537450822101579716436666347239944560014215679037908035204881070122947758910411845360182057622418484254055732893976180515996321622220927193796312479497428590075478618050055854660153223470841850079587666364956088357350508988516435565690504987207127403981725587807221571507834982478727297652967243605293103183409958960472807727455064612195661634984277771312559899144760936263057635028304988429570849148088042735517678927635961094803842946238808329805770958168934689646047028234466301010427085344944829834938060163518415245401455018058939312014299757496662243823990008429702765927829418575696013171653849366108168935660586075495102454629934067217149254532765911891713042851542881295919963879625221050783083574720054835131246879655973814309369078597373832214974646551639686999297208883200 (by decide +kernel)

private theorem cert1280_1536 : sectionOK 1280 1536 := joinCert cert1280_1408 cert1408_1536

private theorem cert1024_1536 : sectionOK 1024 1536 := joinCert cert1024_1280 cert1280_1536

set_option maxRecDepth 8192 in
private theorem cert1536_1664 : sectionOK 1536 1664 :=
  decodeSound 1536 128 3831664907781308138482261890689760007385760370493079923816775284528894604895335511901064236002706048207050886179634537808279170469082969071775349963376843545515045424168881815589071593651580047951300664777008976373417778607533180723031705201556923860117058466142454330314301973358544437632004305548139198250543347750114711467532481901845713740229164110148384994989857071064901581363519022876438906799625886714689646162225878035405556720437641760743209650302104042914179258430681517289944232531604562276085748983070427079319745310654864507519310251445850009919728194527939410075501482690902757223604311125030253624935585126629304804680655093599153743388379855393977089926659968025044827269093180137373384682076211564203531358673583718541466441845097566309983251345397610404416930568208444056508086911732877315410263795722962993989757645832673891285431988352483315205369027893811804439929861603856705557046484887305190228766179211162144528712112715983739787779471197864811087549475564335892035037966177807061728402325992382178699929379445155327467610054194807500923061396244966338840869736980737655715607114877971101030675832984366591692745005340056233960938236376012535399161738489068566921807821369878684823856661806026254049467491657597057304425705407308739870299176262816302331240158255488218397419909233914270792350494467637840056428620556063505632423983905679041953453016849517090556590310329931958277945950421095962753783494255613267153015023224355482865778677928557936873135724309001974798001053716157726514968980624737686208811832726773116943220475892943447262307838737356981677362528283201880949258456402637563109803027647445746476526084534097112803384472404849833282554688720751921103573655549808827620223715389884105482056784154938515105624033271815325010985789276261477695430968556861296334679902788886750591941782794063370816760380919808 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert1664_1792 : sectionOK 1664 1792 :=
  decodeSound 1664 128 937830690951023402665136282083689406666622385012951200557072483515279319791511144771597628653426764493024937854642040105966096663199833293869374571037097945900471935454337425349001305941408850188217885400995354926914544337324538794566706572540261631027778949042355199064377898896689290276343114325588547773837722020273759192927591296409981783029586028728803836162589986838566795026140604513145423928263724473920804365718263573546703665138872115403226812243729003171557049820230907478060297886275574111781328215393461361265814376049622926597723709056259375650146821706375652033883513987260221630595207320861250308360541429507881323607665821795406397481706417045491545664960807556326955616133001583790268623860956967915279341299503427706380593827437711120152091610856441899171114185568889336414049759959451812357948525898089613005997344632899968448729205884789827951059279836026596598435367890161120974917528960679059725200457870656978425010085215946190648508394608177026585596604991195063205150340593987420236577290216246914313389578956471365260767831615870894790375977685919718795201879299312681286845103756728456450527451806856550403973127207818228945869470153330522603586563080452943648597815492961454707044291338056462441620644249912116821872932195182928879320724422835821305942554369100197860904768773177609390325607135136511307754849988768451660514783191094324719894811801989667286102612860802927110366855936508192320071290108745800496376492145733508219994420207026363825636814619120994462326482825678295183082474909311256416839468866859384059657870613064834258491499398506635359489954659360052842855524983708358377050879148311005495283192865341904893471151291636658199413672624195331811710008426860071940008755445522786835362592824107692335998709802994525473056887532989714513244683906911368848464506075439169850463513765454221331128862513666 (by decide +kernel)

private theorem cert1536_1792 : sectionOK 1536 1792 := joinCert cert1536_1664 cert1664_1792

set_option maxRecDepth 8192 in
private theorem cert1792_1920 : sectionOK 1792 1920 :=
  decodeSound 1792 128 3564899255710801293000691369985950315247715312111736615593934534559081834926334431877880646172442812198094372555833497112007853782147230236626578988103564646551535145661460493706427240224467206407893883737136214099083655904172596765141020724804584829864512807459599227099223919253471360230504702437744642100221809260475762276960728293544663848265155182487456708462429087370285806853432719300126711310122878345855159719549240159385361183960537537284498041098951199819417102992405310414015276649120682345544296093461696971764782507049867740413764933567517930858911198357697122483729402658745729845249632508978093657255597418338094542338048546673382846623552216434148141625855008813010713035573468760401701597469392014925571610146120932293572830442278816791333089496790162320024519416189522914519156959609204877226757610864286959089541914761418422898319790188011190654005836185186990358834210856589809446231326194567377110879384100693814452743527304498210225820542833690052284724376642025065294274975718189826933788999654126821483204777851913900692991750361091913024680679921621544798967619405767688076684917464006335758439729514019320639367530113992582505950078971632014676328841066528734452046334875624323485460800603712119517709066657939462070455569143608034495783804067185383463833149083966559322988329919293455875097369025813149573977252701254262445386194873199434478901802603932754955167890632936254193126788776258159515602447047203985340682477394291763024720634946853761380851036702163196625709069681485294992734576300522149793647433531509477380076905521065840802604770525930412963611520704072209523840450640151799810066922783335204205959617880281660554006590743374103046044069854741173158038401932106524753476489626534038630273412860764517059244737557705049068325374607196249289086501133119793695294177654776654001639113572371156644885795832322 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert1920_2048 : sectionOK 1920 2048 :=
  decodeSound 1920 128 5670756334331263534978771520387871507644017192767769019446673491270108333531102456468367146186747276546807680675097021656051981049701411210161975681290679022138538896384619817564946856085574055788016917569399562994559250111688936715910167562875332746604194439784903904617883071965490243619213496516920698899064292814601758694379720344397638308040301087281486822425786124353633643587257944573662499253177653445496279881309833822361542132790844945413194941992064698104303727545095881380176830693944351594111727548687003685394654844897882013963523688844093198650719294177684792255185525518741534668648745745743262987351736298196858690848092734647289508006779469633592086330156091645973294959931809494229507125496403506490133759662508269944280532195597952822801988580091541406933190762100482261254006125832707791801281269937987175501204383382672275831495670137338552455348773615208708056794977949229574770568586674043344848354006908571447553766520407292348698920762649459208731526712386840305540954654453550383825413677311723025727005925432661252421348978039662593084091957072227157218723800277324610633518448097227534303417724710554225578252829436393509031824786274119969220634602905207978616044358903065751056238618264573823477172806930102245868153478081848389078760706714643784562484156565536135776982009418537501526310519275605620869152942655278350366595789554673989207218685792784935495592011930339233448659109802044851827883781984786975085719810489360114486950908147787754712260360164542883232817310599842572821820540974581163641652197094434567782328790232440746196830042951666131468868621396311894522895063642609736177194516497338004992730757444419990630335334311756917940907195745691108573189440117273406056361818678779922820413428335728956168664288821860194246114406621746011196013899196510624463708074699269407088951909087785539165539282982403 (by decide +kernel)

private theorem cert1792_2048 : sectionOK 1792 2048 := joinCert cert1792_1920 cert1920_2048

private theorem cert1536_2048 : sectionOK 1536 2048 := joinCert cert1536_1792 cert1792_2048

private theorem cert1024_2048 : sectionOK 1024 2048 := joinCert cert1024_1536 cert1536_2048

private theorem cert0_2048 : sectionOK 0 2048 := joinCert cert0_1024 cert1024_2048

set_option maxRecDepth 8192 in
private theorem cert2048_2176 : sectionOK 2048 2176 :=
  decodeSound 2048 128 4617059370140180254217965187991813643191723479484969277970183560373835852397528432164477209248054614526426952614608805103109599992462710426621395738044963794212791701184323066536702834396475304341248388734442170530215885527336614944130908572927702586407867947621063740609540536373180172036171224482897536902141944293752508509904160474192628440879386041830867667833970415069945404807884415749549212197628929857697616673784567566625698348140613168670880818328111474231763204983793070157645911444636431382880321385148880305626790816888047250716821204808637901272143331117135473077443160878358338518251014481823808583064059673090016281615165227074558146448802323574385349443389898049157771787413246433386815093597810611865624709869869868819959069287372672904123989776686583075384552537987442098752446165965125290591749995970568520560257440166162642956084076038122808910910475018684205549300706049372819211269353617997721551350790946082478508763272217699891830745921054558190675985513818890447179959090529145969362815780479977508266346240960469382004021638209498630937698414041262322910130377873655576692947975060793730636500932038628919966932426428160595641081983662691846787907148270977775929574597557320719599321643576751857417066267525349948175737594981643646480568043530642500649571526030669278338601992990204001849220391312770208897417446893519342518092084619631368226301157470680849138052466904267737971754110605857556961426188381306575797662912272158869430332785568049395966946982679973478298843214193885895329610981508359119145608794552546344535770040537177303215971653625989360067160615829334336443408107507836130777681421304466178364662546316465497937543031399074136248468071066352919038918082942209134756912759482562295147322077641665614535788248911684343189717937531705904316264336412894615517843363397244614305087944219144378225375485894656 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert2176_2304 : sectionOK 2176 2304 :=
  decodeSound 2176 128 5807355842564030177669818231084590015732521634903014565373693929787492140068875725374217179945363246819483877976606222869219509229303243728773819372605395943537066741971357531372621119304935426725854183475262867546109619157980532629930906826673389263083715303346104814058388291104349483540016371903653398256079292151822400357131960316010805884978459925522776313346854689711118330117999618897862179432481752695864651098780247989981257699185770768074112383398874761116274131805834764979119960355026762349539767329163320500150743304538580138110421706637490201125393014119999064831517850945055779625481816936052896825302528019658047107438962915953444125274209573488800203429768674121080033654293430405868836002992307374929766431985732817060869568081986529182465292389573478262186408709409165876595109326935039321957600177588336482353731548016334782050923177257142869325759642231054988704212669190726721899624133637463967338206779591812042579479339072989963160815969756563794464347508746835790753189558530316561523414272850723691795616082787236041356652957905887307072190882049738850967566057921128943956683204834559962168252300710905350101249701266282869128542580233550633460710944132599797442303083180938870928105061825069079646404487004886730299696437887570415989959004481843798306594457744921830396969914444406733720466536928318110965934285157546404957433586863137730685017581336213039812907050642818274093830283295688028288542665964475374104204782863911355125108449254900236056521464177685248670422154600378763056983637385689235373352280978673900400506495823491155507808624887214350344892694664186228333032191501299846298863222889063289819975547569712166047718810854328092168615752592007038542260052161983771766328170271649498842689425169036871358760234881466873300374725680638026196658953103789650762197276348737131915175436429514322025989040773120 (by decide +kernel)

private theorem cert2048_2304 : sectionOK 2048 2304 := joinCert cert2048_2176 cert2176_2304

set_option maxRecDepth 8192 in
private theorem cert2304_2432 : sectionOK 2304 2432 :=
  decodeSound 2304 128 940405806172192241837340196580001263614245430735259281149819598086039828716328609025005743078694210651624560896353408679625882503915932745693983793660467239850339522736767655166914694803797229817298021483012195950250187942581992535591270769317371613835910296805923315593287862430782849412430135556545717491631600973181549803470823676335215843607052561112957708063483535911321685077440376834215121500636149634886546022359199471159023299260693431179651058050572867511525542272510671754050681832420313679594630230668622258289176101616110130689873866561395823745204581766683867923559871418219517183370154922960981268996153274720186608661502026969782717665564667942713298749605768769218109836406794005150113316669328653233628481906660151564226649258309753168635787812897408506322194045121656580971825783633023713619312120991575994545558039263763849281527579383978926480837835435364459361853031372612161290010627970006273701977725386457167912493802954872247841680982588051633875947387652370043347995647536969211219774640202471254099242592280938614682108035581900179049626974710272916812661654038782939291764746865007447115681110805350414759599207470915974217940147222636352938809132449470808259417117604568986479002733813711636516510025167503425515149780904847833578499511513826410759334531272764280911670407412571063037835163679877998820845733477852536541600449373026959221616931592915021476947082971291536988247711191130181758337597563300967753125414877591842944090019792746706875232865330517701966532461734977444116454451760916000391567483475193109633969146122593743422525839687800471573837242330185981068091761549749044490963384311949191425729743236770110535592555506847427867056886195490527616121716741322454071576805511855379725488359600235526998020859330500111409268539424623546064997027031820395551361928659444827322831415458895954180284953395200 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert2432_2560 : sectionOK 2432 2560 :=
  decodeSound 2432 128 935786755400915779835603749838892222783231494427809014243084509646670891780935289493579976514306475044301262814788233453813699171752434865544138016571641264188426340155102729617832142705113516706003466825744840725947094852826931068178280337861910692737398641561337271562133512144272562027130457829207887869402560881005738723048837758092440386614684305348680647068678350218698641166152320927930119408728448632179085579155769742815243615475302160548248975600500489522576827162142772397261583997092813342905123489088344776093558022701301463618665531349943995623679810438331746198298013885426794805687563626399073832969529334189439548611190596720226148044254715431327001442385147055425840763405132726846056488207064507381864599487824002130401316287951781043198571882580852402478962186207819061278287570659941971595045458474006359546696721825078551985604221570242113714396923925186732053627073232974123550975252792065955090952980881384525709095916997462670071180973707413012025667661538329772267100728235100934711959813748435479754670122177134827426366687774025058042513328967023011217166452526331937079382033605743475715529764338927572527366049962603028540354919699896113930462333732158578370256365606474219509484138194623906614851523824317818193820148619730402947749635080772495472237987698482939143135042813876597811369556626156826837012386211433910954681409212391030020303178166247708875442311120563342997531890461796899233862106137704088771504353607892918370659327759109158530072950485259475449499478365110995074461989643193126860451539534031727560013157255176792235480702356989759996356625999060402811931803667863836444882928730040449089668794891995531862416039632652075180917381674333910105218687587069853321367927980933712641263547625184513636729859865432534893188781582587699002398135684983626854288116244250971965101535537582176815090047649792 (by decide +kernel)

private theorem cert2304_2560 : sectionOK 2304 2560 := joinCert cert2304_2432 cert2432_2560

private theorem cert2048_2560 : sectionOK 2048 2560 := joinCert cert2048_2304 cert2304_2560

set_option maxRecDepth 8192 in
private theorem cert2560_2688 : sectionOK 2560 2688 :=
  decodeSound 2560 128 2785677179740874339340265838359197159989627692959912841983813743094639534194311006694024065165948363975759552657933914733972963090468358616649591073698445809892734921872067499429570443053642284985045287924363690414932225966398420972872448794103678753929361662228166553944401233641704872189566645382222851018869408485606928181615284024476909787471099711595226274753788200642103718356541464407633988305116033523322910148809086817444042062006508249803385318707260559788407154182384669000186134448711623073129463399363188722061910576042833196328669179655292341646959968939850359808114439886706500424005088606374937105251104455256107549982811482359875808228328586936445213430269039104074730417514079235644859874395846833269623538234082771034301252314222374096436755647261999269401795215687950419570840209331816055630793660424321573369145239255079362520511204430076541764177491496417348520699546432543992666361936428207230908300395068046228726295993467993785348008007773641640835688960410492362677179043814530639017276365293780467586270352467247794151011554455654677533627775382478743717752849872926085340347862781410295173174940749700429692818652433933788492705460500616417482319171995880419670630262154206946056343777754113286321616987078852170705444109938928098884329759659467838512884688694737074209476161057120353624415738538186510973990000547817129731441293805901573947280327748373004344650595153066332611596147076849636515792262902183547991219110441187113553581902000565540605509153341622322793578026553956183489289068333730641648736379486192490372089572659009502086406199245438593820540329842138219939842008756494446644985625803960421776641769057701306887669677983759497966643240127363281020250044171981750416770973456339243357272504107988961988634487838989988900318350924484406268319288478544752048007423158207743001450030239372176658047895208962 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert2688_2816 : sectionOK 2688 2816 :=
  decodeSound 2688 128 150899582412305913330774693635794468442918761050159069901209405404306721035348978169838968566530870043740539670744708474373525434641617756026762723483972178164343757773366642671203305674407757197417974081320390013459174442892148464968354865693432711804924603333846500767092771198289672694682033852940786617576778418196125711819375710928793781320052298074923740037840350604854347543626819697643061070941940577394012333832861351222735638251473449933511818581496722805236711332611413396929637086280945312151946764345016715234819397125811694817582700286482803260485557362481201404110570189817000403592810425252706403865182386141652710005390749527944405369643351919867711175489567836771373234442413824830942140780358090323262775697545528397857076470945696322117657856526371273435558999220631747609522750086645275950490136022431596560019904524400254331242339380626717336161485612216022079728330940420321977081800877612504675734703502276727578408865229930284061358704877635442601658150195456930287362170654850825760613857796116600136670237995148781733396727522535495030957487114569262832064086714786159052131028045012620297601594498350556856339316935954908123451825602570432174582292005262928333217135299207507499012807007362408579720252388103754616991340480719781316337518454038285820062842692807283860643353705881912814603815515245942176545957001273993146554665550845367839494476365551866507550753924289415554107296867726650974636104608521661802999840725480307414613544973414370060851226042415710504117989289873545643052885708683316502734576815783451117016996439020062380450888744716399195591014481062520324129737567514935323758783086483921091936850143405426113785268304474518261757462407475345221907316590254113651232647066504201641079938733394928803439096496086222921889673667460265611880808996295258093211069520868913428079556584426917358101987199494 (by decide +kernel)

private theorem cert2560_2816 : sectionOK 2560 2816 := joinCert cert2560_2688 cert2688_2816

set_option maxRecDepth 8192 in
private theorem cert2816_2944 : sectionOK 2816 2944 :=
  decodeSound 2816 128 928584573544709038493011721533674374264624032678201871545737421238375438120628182273405833314460808988791437332642361782786482503473709058668440548139351805367305015054865625882723571555898154560279215311559546899607655158700012435143918998433968351031831232357496520594176884062092327466271035203600777580230103944292343176060230878012500237424205851151926125286891370610943212164809296616944246100825458941899981175626388776728192780547187539624661764442651791992281439947709828204801934380418020688206353709048899534200452943278201790303189221290779632002348485734776654177214420648103600732119002721958608968926051085294611784664080785750929339431730344128905071654428880970514286864140135627005377817466169860197291243287558434108914560726992317720071614552709410318992953362337579625469944227602359338843859808189742260267442192610967141318238455236829089054276934755757121638554528292493245677649808195753887929007197570067409081438833493383599697233346078320780617062699313730623611859292907125024466076390195562927920234697630153759890118056084411793404894456859876299510425328420776660413541033327991196948940176896675853744449008007627942057699514817293552888936987907955403903098749452725074315637896417982327665570752361856405438357889345168870349331183620790348111969920064013936326580591286251581180649320687207048698323370234904370404382876693903728406920692115638210139137309871903991813827207395578247228960158076994982992605941399480567345859575813499383341864753478918941934042804363730863043582482655224959444472019292889354061241050421745890808090964754291074380453322181927464261810595725513652822611006257450507419643099875693369021565585575726903056635610785332849287075853493613009938964860670489171408566690744980483009685739863328896703276202031194712892056732314921165190269950267606519522039194028056734572127236132864 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert2944_3072 : sectionOK 2944 3072 :=
  decodeSound 2944 128 2782087908811685757250221101049353597799843442697952521518000783800042940684382449169345238484954067588674922455940996507707979428592052681298409677631249543740054663896810478521392962588808363450280712870158562091265910692998851512824161129722149525592604909236718637492398702582930473712083927617647547650569894451100417514272930999097521038292989786013990399273867624605388761819463824685342535911096742187516335314352266351290226992747952277258718141556723264107892084414739968627802836412394040474861833993543078317695359148257957564289092711411461933599543887021496119935474478553820715625049771460247232872913252833827276044564963691734337871036624986462033975373238751972967991589868444557311718422407308399777528778622436061759196653825673285452410516260653679227335816302324360616762235149507503660476963518513227922032686753658769531226617709580783662364285348698161238303277106251134510100876095823103774207772702754048526862611015107318696876954783525695459169300283489911570114418769314617906607523374999624512171127922177391833444786106065180721382509267999975907930597997411779695616771402965905515232148300246848487035539376397199939906542790640574720567205989411033678260695981587857882175781575772488777349163695766963950554692611636488507068572979972408664966006819000992930047343466510271710143443311468819734600998396266035757267127825871080763633893956920522704864640717196495620906945471400216682040277925292536403516148971967306358121746661577967005176978477328327813633155661644673900602837481482493402383859981521999718158445696922696709365633966649775346115168593326815241186512610221380325287603093593840805288762423005462813456163604400670097588541972092144810198716610467223544090802384731058419237102351888663939208414804679325959587370346385691374054372134757129463055323573214361847613407428532571445361074958107138 (by decide +kernel)

private theorem cert2816_3072 : sectionOK 2816 3072 := joinCert cert2816_2944 cert2944_3072

private theorem cert2560_3072 : sectionOK 2560 3072 := joinCert cert2560_2816 cert2816_3072

private theorem cert2048_3072 : sectionOK 2048 3072 := joinCert cert2048_2560 cert2560_3072

set_option maxRecDepth 8192 in
private theorem cert3072_3200 : sectionOK 3072 3200 :=
  decodeSound 3072 128 938361870622064981121650078961331204576472358086807126732406906471736858992459869401291908955267578120289634688391742681576020921250441563465294084067441866679168058887225295519544378221991036322207153577623025446340315739472236024604809470275444264661643773895644093736183755911747326774408448140532601360089840122360358603022468635086167085668072432821905858908686557306643830259888635284163861766339499049261458710745378756875780136693911251282573304004991844372322326057868991368147163520325112104521351217386486024919421895415131161612685865750056913301849234972912669938317463060082254276065190165392808392718703996334839142992619539001553171725363788802793443150246917644402157473177101453133046673179861216392647261976304287017642942720433917089158150935547847549185007212110323040277756111045644391553287532560894116680351767372477023494782024918934140865388548863240369464642528866797293433733236582219502721605866487705157978377331070855225109752550488322131099237646820878017652094109047634574007881201414979297459255502446488066657148601309341782155912565574959860864024083567603050339056050196995844857221081753234731640442061240355591055697093426860459829156352095215321294978297927266326392857030790871545465125546975458820181589409709387606229192954733883870899168377904040693030152629004890102099050505896513002778369183187575207509297067712273919004609307388989344420689068783028475071898134399923413183899365925198862955415142476943191268877712286118045459443708127077248012181833982818992441605650729670425813277637276470734729169509362146626582984559066930102757653167377485971066551084919386356653483307229039381857735158259517734399964813327871628539533295680540621269040683822981878165559082464876425188392047393462340504163042957744089437119314708682439916546019871523722886967922675122689744717243852561726148195121111040 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert3200_3328 : sectionOK 3200 3328 :=
  decodeSound 3200 128 5945762276428303460435058290161814378362457134597135885664653012406284787958423282964667931252525844276415819483201975396208265264865013419784317956549758305007161317093370982184231530730000686572392346923158944356427252348616786552192629926433061324657869770206853950711143305444842090664153007634129984837012384064742375868409733926157046971657427674218643297672639007973467416596057990584342700921908645341558948199713467165345366732797741694418044471559841909042691149320808955791258162695538195055951012483234622071551181545258856572971118057624398755883603048233239678775869434679572143008233126732931310742246997639751213968683641522765702212842254894077133508759142397195241178970081008816042009762002794558004494171709592827209047018653943900917089859167857820983663361865837228309880808993982764445036571291936672642651116903486544441931861612439329444445925088300617799465992385962405412306929455063109882059066203059678989107286463620614193246998620953549550888307324294566255577460011922281613834025257002507757709169368926917232356806513902544726047716442489531948470218407807653765858352058632554415246090552680116662718349010902436994038974754151138690346035808427469511354427088352887003558427457818529132277816357642911515914665093534018935149172801693056885809486550605043388240499795123038168038895816786807018379877731685215800758578352791230163404433469409358613737674614090957748698115816282659908398337946578131369794516727752501157688674698864421864313392693786829573924835576879340819368667005023142843283024069043641194328049764153606212464906919650849395270724963257431456027507821157048558703915278953814249683595429540319068149669522017773130185199613449725990890972495167650791624102775626356781249625656024794717072301116634628757082494938879160733201964966091011764443089529726260811491409644662629223532580569098240 (by decide +kernel)

private theorem cert3072_3328 : sectionOK 3072 3328 := joinCert cert3072_3200 cert3200_3328

set_option maxRecDepth 8192 in
private theorem cert3328_3456 : sectionOK 3328 3456 :=
  decodeSound 3328 128 6724984133129834971130740546278683399365761904647078634213325339761933772187747786762598185983146229627868393220551020409679620357230221556255252411335506877607516290656098338099065612666471515453005569661380585786492389442741730772905811973413770932730431875686164688123791564965914535159428653888348293503994664662024129915236703043842135665370360237856629860198591068430059857335002722656929002783609513647094550842637010466230189731414442632500398658664893613221343171876530713757761686722829814048920583269611717111786645896930822388661077290236867125928547028023724988580324223098073271793043844960168329125898861550552513356418375639604172989237402468202056564690351810895286371591145848509785203726396028042989319267991517827559885636230259864983021856518882368725686142647038310398820643080130732391584121788807600119224224234233561872255429316366664234460322511724173946341173934105579311991427030309345806064238504124481019327004155444260236398775263745112544084546762020633060417664955898127452535461035750501900854929087392327164456934685156124264161520469654556460503073957972701989144890564280476505439218580838039870390772981379137555359596871273714393116434635972646740191118136424354567488861215166718344948428032523610391423781324226246637200884298541768073661644708580121076509845083320582304275413444829081151435682921493765484202460272985170357754473214890434565428488168030004606915424635997995576409626561531177861128770101844113395506007541940216067420550424305846312397670224520643985133622816999979031179752797421963643890890223335830558559158508086606125813713493358433247208098512675771873510847919180779954173683844651951129546995912912282398046181445240227199301821398296228989232137687087912143847944236667786217728613524115762412522199899273372965564438825961335725907387054497852642780001286541808701211004189942787 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert3456_3584 : sectionOK 3456 3584 :=
  decodeSound 3456 128 151937660161126364317540110433980874551545288195980917205839829456909924022553059340829228149098588275064495626619236996090392623819409453072497284369198249776080966536374444870591279049206693887082476023777063780072793539823709031797519216926805434042999318740974588432576296844329903262327745849959813681276846490408125008776947683246839112070219765122869913290386101958161019578859703263719325839639112785007408447447467189415331300323821700112757597552056868618421585923883582927450671064397781133569740558587330989882730302041505207943277110571580650333839320869639224938261032869963514573954433560343490149336721623513148969823649489325389143878695283308385366619844563596248891974937701492130672152826767542529325173021299988306901636960411896398891264872023688694316436330653862431212297140407451304640358186746645891683450055099341231370595568611844695672241809577466291955491651413014561688530611767695629441113739858310844103392863353538325642803217178882539837233981378649952991560746049355477670777702072179769451244112694552907320727799334443451736282298360522597302124017996550956195372589513346816848330481565423682813806832313000567541272718323941226103353348466124928061885537769477450964036271373803526364092438469130184572013506288343750408676326498209039265682050565159256961298624185831480666685581437060779951560620950506391833662442998249811839846314831414021726001079812827406503107705040984978905752962035625644395744796195692469724098030065932134684302719557047483562603127816557347264274144447492654474686974589918510743984173722821269631173362776885559979785756713868320672778062404430023967281596579202860604221399555319922626338713394694828076195388934476253831600331371160504966994125215862997600890400819125886865418630692720817267973441726887977751677065085863815106633310537588487494766833633295225606703839975424 (by decide +kernel)

private theorem cert3328_3584 : sectionOK 3328 3584 := joinCert cert3328_3456 cert3456_3584

private theorem cert3072_3584 : sectionOK 3072 3584 := joinCert cert3072_3328 cert3328_3584

set_option maxRecDepth 8192 in
private theorem cert3584_3712 : sectionOK 3584 3712 :=
  decodeSound 3584 128 5684653596016636451612595801162701824661056648280680379504201731206433300172341765110217808195216337340688994783452381027633465202553289655331197301829774756315307478180608356857703972835759220231561135906857045108985375117482864737392592726839695076827216057674764775995994538655508718358843713673594276725217688755662897384826607666040755636734674154872784767692102443827332828750931752169820590680484375171215093393372290203398732571805169750392661708374362870279149877757782812141409191365682032063807656940851663779144196424710029826954902166241529009050508544025061062421957574417143359999703422341270604015231954542864163198328537456786647762000657910523302461844442486455629382090547229173189890554504765858041982756591807447258392236162973310190453659334736755048343546288837830454664461627939735712552943353928477826128504574751481948848312698546707310197730264395028982248041697103865084177744597221298872438542782345675695654522039781735079933820215719186204892236984254629549225811115278929538361774075007274409978972725400595496468703478376108766218485307878940037586285521986495414897562477509424271789784592976382169269523873071004191124750074325669216020107896799522021379687876171215949079819871655244867950498441894606275270411206582091060783515255614144592255264406115940927377006624186519729998994690526955194876182066489716744057102514524794264625755554317524681292830172673876243837612791581478317303305377794026694186203799533208442548281484899717299024587751979157737132559459629156537507775498088846400677765927576208879077740765681303081517899554489918475180494848916247758965427189136301807397885534800631782558317251058721199621055070091824548212807487864439093128720939600266599868858082544793556437279322409893805283144372636742597741389705433013442282507182199265050022776152944992035491717414981329006296322827753986 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert3712_3840 : sectionOK 3712 3840 :=
  decodeSound 3712 128 7782801281503344441736145755385864524100656858290629083322357117514494332559769420144218266971335500504343209532058660664414445031786889244846553438333354088016354988139484429789494124733556595547430346403515014830545449804411971716563332991795199910405876314371234089776936182232291208159848828582887758114536656707745304448170571516938514642718743862142290934670606852239148170902107489395936514350818223514518151834684291127952198633245788531745786250024910198386615886523755445664686459103138728917456386660847845282770181463305205862336788115082896353538425209968866363450754278040023226085465087816758258607212978468149752520225934023990819741999943516941802216844677188720033595044777832816320668592209292181307946136696959956242748360936434490663067523347648842229849318213792565801528523211372944771869624838711072344354184696990643384754770697970259833794239173205960720110170247758104834701435874105321105087638197095101154544105829924657931540942824169434347423207519499022241526193520083961048240012369946633692204746251342851367212508709512202261654523119469787107253895818445203428547888326314530194277192872995668230425064462331245352809621748728620518438034863383733066360750966065380912694315122487993190922792086200064219814502118240555289799260099746557891872205752079744157472058333167478640554125322281741594104305355062882524609113706068488614729436576901897308822932804395436675177463644197091889489281135284618175640163240564159046045710769066026522086049223713540016025612904344500669096641548216316312503554803838155738188237575790574010820018234235111754642634889315453109951480746882554087814333909069000707308511402139900871327505783931952067896320358789320324459399535502764086998374619051778286404624884311179404770711234248069865018564922344440111909505469205116610903820451410193185238682038714681431128170124938242 (by decide +kernel)

private theorem cert3584_3840 : sectionOK 3584 3840 := joinCert cert3584_3712 cert3712_3840

set_option maxRecDepth 8192 in
private theorem cert3840_3968 : sectionOK 3840 3968 :=
  decodeSound 3840 128 3184938712052880350420562920406678965789568799947331329006961882019465620475168929961858939987630064270417602814452920697755644950420026935406313817785124526512936661630667673317089058192337724195058139228426882037362764659536201755652548991721011687836061030167137520030251659230101059650150959222282217141038934963767239484102442249727742834786594104956998590172631562639891646978183374604198194667953091847208616693025606088616964641391610442798535717213151970919465583488211322875043499888245836447121154447899747666669819026409658017908052422080618513548044707472555720726099337157858086865954685566248619386859653778767946935797073755949581834580814557555667844914047353292199649316814310568143790876514488133306070816258312524627998138039101812811393705995907221875709032948507218833884759192769320600621711090019568828507922474787558657466729578348501092932283634823624887451987604348481387036960645536844958553004645427875296854970616491836037867454515194903950469134171363905544577475569233417277214666560559624523422117430180253769897599043286812535488224490355672897327764787323698267411957835788073474475695342790519908787376816157536873565472054151953569440092983567692723621073941796964806713931647774694403086712055780466183436601656052975645417300415625660424647003851209956463879112526016508082076862806532649861674282242725411999739915334969747000846352033589033016310199988523939190758821221452393808639974166317091663407071640738576027493977149161057934171557689230772218777502573713088507685442860386125667235894029522905369373415079650533883566998107338498081749677502404187877940464736630806681625924178615178978394405796288902984107764283907425822781512038680582793318266044704351855776054611756967018004667904349999988392901199842036464966137464442906260300769666731187901634651875663702282172370929603813799107903255483907 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert3968_4096 : sectionOK 3968 4096 :=
  decodeSound 3968 128 5686198649475532636880053474237340239185689585964102111768945504901771502472803678421691440120317260117701193718102151583051724318731338705898722117563597420681034381834850053436783984796243457227962639897857109835955910814991169857429323841202691240317741041169393060336061073127631294336783450610090268067007225590213484459168295537316004601206856942905940835748362767489358008871778009953262622698678531639098027483761247923340955054126820303753061411817819426113996032096029630291889762396260965494452786990375226490672210888779837584392879834439269604175790575992707330893281565685903115117552132762056757288499566731169134258605528839062778486035882687079867321504567704447102256324758646162278388922569420668748132466516239539492894796373065732015746725523218228284915770239607044509228871174618791471315280796404562291647622356436443033536203946448607841283790813099301793992422620625759529950464868573187799650313738612708600195624125278071957444929841047969367018049363786781209850928789461495546376868536510404856570205654914991711594758539031443223773789310528197787160729056688233361474449670508175745004158651198311425233272034304184158461239109871358664383726472946334192524748596844527753728114108709374209674468113474635811892395435281100505172069289459000543000438209203376027323804828122470495046424920012428193338031283434772062230960018209111966963065030247738315022644307061607115047701772975720759516338685835364266863321182784527365002069561495182045652536082733869247774965093394917475938980391969733911719441992516772927954166113716702892928598217691219048574460360270098563662642000788631159535459036364372324137727538861791143647222598279629166218525137111611347523063399109940918007380768413517275955095002910715102909197983965733316101193524665437107287172413260836325893896170793957977560540958912159922194534657825282 (by decide +kernel)

private theorem cert3840_4096 : sectionOK 3840 4096 := joinCert cert3840_3968 cert3968_4096

private theorem cert3584_4096 : sectionOK 3584 4096 := joinCert cert3584_3840 cert3840_4096

private theorem cert3072_4096 : sectionOK 3072 4096 := joinCert cert3072_3584 cert3584_4096

private theorem cert2048_4096 : sectionOK 2048 4096 := joinCert cert2048_3072 cert3072_4096

private theorem cert0_4096 : sectionOK 0 4096 := joinCert cert0_2048 cert2048_4096

set_option maxRecDepth 8192 in
private theorem cert4096_4224 : sectionOK 4096 4224 :=
  decodeSound 4096 128 8048030020731128895236938066580623027233212330860271714240176047016187015748537143316687540750461388084289319402583624880909986871344861498114243979857307737644827249459889343931782945294887096944358941738762184529488003328394370951589602169143202599783838058947232035790460995669794950854063928552358353678816389542984069918314142150498219785807260934392819490897138703724686114763504034150985069376544569735338329240346599905587911669117221646720714125566402432049498665076654119384912226891339652332775492020389118326062187754534009420866151449123531732024111398228337124476566744606721181406544830984881934954483024589003508362190773172850052364687027398187909932483949928652283795833626203608727403835535761775650463640332961446343766193938784342533941863033813050322750980365444557908606974124486650661959326049429811320800686994318316328485770209711577173744331666801696709089027962584040566443326661415563523662021890181767396264910196491506382250538766169470053541617146960469103814355682174211109174431961641795956313969496411819044445923510497827456653210279598626609837993251214330438573074353513771336578992702262218897819525256862343306877542500784284661310476285532128583527644730315265321297413742272875293732153690737282812578515594175636033192859091507073246904190242811881914157896625533284620150647074342273206702634309245593250158888090938619255940469351891536812058794271865301949070030777775902127779155311498530138438293728324965294815032393264548778757319677163444710995385487069401450032801591190584290365746576108924683886624161898492553134485965393873730528731884092468603910044605349341311911381262082518434178479900643031672189721323477300375393373521908050263964756522385699728165406333719781502686248663214111544078444021292478200501926444411223499264850244323056144757256783764437683656025649280532289039225170427904 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert4224_4352 : sectionOK 4224 4352 :=
  decodeSound 4224 128 6999990027984467121182197180664101903702042466380404424916822089341546649712000664791888340459890125112145445831770848521498095220744526393544116413829572876804129453683247509938581947147918891243010676980660719052386340093853909758512923854406395923654059315632325569078035664725424199749427022941433196934899576858442543765661075659795355378960915690006408688052411663238719476178746906348925370188419568249399929742472713707685153693166537028112950069631320924363915535784711423790572557842564142379537779039829310233168666615010397253993146734011177028928315755438275989244524167445478868042156443142122131261873075806929268146111182606000716856304963973158665460116579020407737489943047466864575635792234224177280217472977285110042618204321573179408997084221652313838703820562469722141280343814961878751711431977442813482030509770197847302451854132396760364219299833821356014083946072997875766535411607431271342956161441412061423842153508655257450669087654248610358847431522219314510253693167458942456262465783809108386755419494068006860238196248762118969872327498692068208659703064896685140212694615991319307769441666848032556935642163080719282502468854677296621754091274553903947983878943103124364546407295908916679860551908516721609181609412373644402394281393887930360001933469497746795074989998128438349581895807770933707479340271629642851101498069483325584158735531980316838594229037721744475051849364086290367247517108093148514429167467168735140467825798428552076058340354846194717710256643263512852304962036458308876365708998111263267287291295227603931462704544217822432488270264253921494431329794069943724441847047593135092953005745000878181312455682625165007240913546966925579781576043765692255764100459478717606153462608628676722324373654925438447587907308582652479400926545349996501937244426730023747694292951002910871810595203581952 (by decide +kernel)

private theorem cert4096_4352 : sectionOK 4096 4352 := joinCert cert4096_4224 cert4224_4352

set_option maxRecDepth 8192 in
private theorem cert4352_4480 : sectionOK 4352 4480 :=
  decodeSound 4352 128 3580341571529892068358952571441074028817556690333449679358964195777054809281106116619595877637568016419802903028330273667641071751460364665942252811954401212399587686501759066735984625869887433973252050689633486174154850629785901271128965062575441719289088617724072826160301320540476819672206842317303541499337198456268880890792714250826533245912558402501223509097852145167617850380620791011999062280724157757981136707887086615720203402641041471006138689052869212631067229685587098749046493740566377234309469365864448163943770153811323404483352060433643271812894677408077622624561500821765904062076828955028955928542911722705428017824643080319273108686312271823861876968741201828496569736352208651476771462428367613319991892322759203937768861097441180779715201545519370490157045391556685409777948701887494991979810711033609064270855800978957938840645551824911941634174844904842593663063792237606208398425880493888598973861080953274080793221408002567486644073862007281962734314423342526002854160739464503652080617144368650783006846244128396195235282864407057043762555434727370443964418766708691611450573939440227852656424890714875845580263917260784785188543450891811724713451220522557449375260505089419708460683404973749695928775107654974904495895966705664233397503537564482427850952310022435826486148129250004865486500944557719167026335163770713479580492872914406286464810119030517274238298382161125539169511191635990180826038355722491470945072830098005557139935567419578057086076271755412807419095506630385852742477228169494169678775135984674123648482006266073010224206204892626246750156676405390164744252286017980491796027247257770453903808503900425216725786688518971185339639586871473866624011297904919824884722764169849175178329437150254098909035975150000664820185107142370281726287121457120554672720652746587731883906245190865509436740928020480 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert4480_4608 : sectionOK 4480 4608 :=
  decodeSound 4480 128 1200508409299756943114662590312772136569334522082182167874291074197548526861784051052992038802025391146281485282143007271383845538624282401479889903387603345521621917196843185215867666274191456051616436278064129376362288368812499139633697856955733940892828743937174414793570355622553036737054789090796202673187800356015427998815497026924872899624926200526543410162286829273132131742967656509702527484238229393978336725701685584020518058779250520316963635905963038468940097302824249099879765771142624772034404750502954332799585606902799282321366260387794571504728276164839054065374411222253179028109639530937926135171038018613408309041836737998417290744707501472935808618747493223208808107702633262173054049907396823025721151616488895379776784329567287515113139628576585005290246846611924020241640366474146948060978357398447719070884559476394576829518799568962407709168728521207416472803505767963332991374581508125080972714469625515459074047000684933849040796876800442555529795832064839275324809590369581316734276517766034553396642339024721068698337662384396712976835883282288927574707311832189056123513104187329164757457220251972542304442437329649898758725264645399498811888604994090134172875455242118174092151198067014320895307410291257135535538321696090228019601015655996372864275786744472756327845616841351987522797613562008445824584916400975919209778896176735995759084064490873944441293428467637204536325863884940257697668926541269523079613547600573247428074613601665837641107367656370939320140633167393981087187969824953779985281004447728965289601520106859390542723848520773957736555878510682215023380408110639124002429276362425392863120761943093756279321485875620874954498582332346100261527821806703316191156474010473313678786098628917812825506718419089357139251826892691331718304565977276453687159234351995516569255515406601559468215629386246 (by decide +kernel)

private theorem cert4352_4608 : sectionOK 4352 4608 := joinCert cert4352_4480 cert4480_4608

private theorem cert4096_4608 : sectionOK 4096 4608 := joinCert cert4096_4352 cert4352_4608

set_option maxRecDepth 8192 in
private theorem cert4608_4736 : sectionOK 4608 4736 :=
  decodeSound 4608 128 8701705521949614334159286390147706335441148324608961575323314091783468073624227312308896015089698673260051587202062864308868455815345736582406358544802726070050158639743639340839849175195530280922354591330130282165575862419016059528657954767311382865097064585649979185136264882802891834172771580570636301585414405566652850133005556332958324544267737687963075157139913508785792821182823954093042751564580506494661573106040849042360310188421112402137712133642199787198731597989655574208514771009870996597836351426406351130606290774741936197981756387122586754101916322133009035088342682287411536283642933492191200740652343275879678493427597322698567554155151877571019315794172004761327623976275075986964816674022577384881482426458912021533174114988771036044763006863196066034940721143064371517517541096204026453127622790426892714468119920752355561399870092626641171591206926371706955274353581745230160176432692948691950918531283978898538027545603038707048795613525962704921610772898826749240059592197063604509692666878609180420838175618316899387398384898854001684035529752879380862245344377582086636633028126577170481025695720666616070886112299905635970068949898126913335386360725897752789006723692894424649377869052076403136494332922866049564731492289069855451459536910224290632064986055283635841352711139899582946701869492746648924150244868154186903981568075499466686027172199068337194373727371325032146229994014383779708315677962460251973648356003562681124409276341441608244334926152357315054444654759801850289360089748285814114588125759546805046999267318874017743002720081013003150473867791087960668792829871069613819862855355149878539405174345699906992962527405795789580956325942050073300499419670124956191624612752398864109923559425022428028594183391167325816045402357766282781218732708600474159551199158552873808512605517972094355500116020826112 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert4736_4864 : sectionOK 4736 4864 :=
  decodeSound 4736 128 5684154713925396988940343705955754982683462905093596793753609063731160024038218051960734506603614182679583705972526223820133224532943010930663596548233177113612170725165120027814260707033570675748604359593073878177770802046985492028851428797097372904822291329068422898246255634433270233529536214329738225143855993882649908993383675338230991511233192323652545225410667447359144410065058013961764879537689095245082097353565923932798689500223924227130521995490087311855412265406798491351948238185637912627034997929618110515569232170365046543478664450277221069126204137294763059695061378519379946714773638838302728002145386893117746421568492827696901264581362983758304026835686753521321001865419040029838318674404533307956799444768057309817174614629676998855511249513173995512455142536735775018728595777286191825966083428357895362893206470029389487159799613214755523419702059623903029322327480484426122725256730729965982272679775746363660081157169024462947883804378701636654750392348227261569086963602349066197709146772069399140411724178723284259453718817517308970770422732635814650257743073492453925963300961917861699714891945674300674704453639175492645536491022204998269793764500653766627054304201965574520950825554534754433498316211340196628862441301560801883592335322618561124778843011111458887183142843068130757413253071059237637265192242217659760869499670267349908839870951092426676279202597951332693154324010162399075484354821850836464240207229900260355867278583958237446156912164832700858167643530016390077026097576344305421364583033101915776363234091671498559556927585563983990287821509406828341726264114443634206786386713797293034024025614718284963374488056552654095394425238329619593883529168936203721384466113679899249677810773734633673432330597213151461742813395305024282473210551742460551626036934124360176284006320679921652257027881047042 (by decide +kernel)

private theorem cert4608_4864 : sectionOK 4608 4864 := joinCert cert4608_4736 cert4736_4864

set_option maxRecDepth 8192 in
private theorem cert4864_4992 : sectionOK 4864 4992 :=
  decodeSound 4864 128 5952457435117162911897886767043901112260684427189066836413829848629410026963470463778329311978408413871786811021022632853481233671154408462717061579567854660675421761856892701233781102893845647798423323279014857904029503604969748571310533210753836774660799698874316374295086260529422764161901109380044865665684039154615157597516009090344843390406230433208933827521392881329328535815585907454848134429429755318772368575404897075826014956448908179980309164998954589248223289334495223409354759494408988957581394396567679494448976747831039817808365952154272542766656925736345760321761131538655892323457468172895712300278892592427517750427449988844704541390427934371717625106151772093428097154811284682552274143445546994085295630898613994017207960184749350818205583609600175922610452800834133018755255199115552070598009289363744666360032752444349127016708878379859069381407205733958906968726560480345736058773613787135007230547727630462847427987188392350284980592599136827090224979980360868757752955576880949083450610128969216019624851846400870229908116093603088441225961623458777658939697894377506777171658953646026557046649669550179313705649367933352653247788987742205432732762700303793605051740347422367774063134266956943680125380138844055988993786146401831126990246380402716836879434827189103771429535380923849518374501492730823051230055287292839355358912863784166605174092013027781640296357364089454161145119015149289751547733425945900089542308053220116019259895170582158853201380856350892954371666900465523160684660765266616363845658112337045187202584937946837934637281825889245992807885947406920915559756685950486273059785115314663130732015045593436121693487141893818613387802310458669066279621581773749582871024762144983853120476073374760973724202187010695522902629740718579931203856355836012067329328811783957094887602192187935928711704625557504 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert4992_5120 : sectionOK 4992 5120 :=
  decodeSound 4992 128 8316349321497230520189388678421391171564124941657838891954424361377433760574916945568012893997531638292911647778789919552674117104387433281749172414307269101039196593079985288874521871674417979226657576300730534847309434703623198950630086094609566175665330343879651303608868655903257137344111661468264345831042698144929456117868205412282816195083256413032436318307295318904681198004639048637760161501385476769207213770679480579972939097710549278282823981926597071067122504338887586713379476624796399566021979089766241178675209436357018478534521534920911546511893829034727316360556786076993513630314355610266747459292520361768047222371484327080687475749874069761133024801418931023034150262032515565042214356357350868262977412638663250200906730666835675235347026369563718113328959991217592299320449380876324280676567542807677343166712825486333874026456625055506647314442354424227132514555188909186579019293393545248068698601417795482169475151888063557983912174268343410528545625979277950326864351296609233488062844544584551076889662639823414761311432425482862880271290143847734427607393497973083808199744555328623815279408183030999420445544959881569262532581669046522821563797161997966933025953060070895434633726956228481217724904236869838169228988531697738300050261387329143834397634141765240361427443577455246311311854756453641861849375956722768258903476940814841249010832727374653361732437149291772840708866068836235499372659158184668037387441891259187861229613870211573796401626008805335698040057691380793697110454131606737479842810534625975277885277024522676455765691421241634759945735433657529148033804002460554859555731937531608799033749479201053148602569183699829043901326507851264242066812310421157167716654125758881100246342385910129636997053956380314644334811090379171205342782909253607612655917479251281477987286635698167631192429039059971 (by decide +kernel)

private theorem cert4864_5120 : sectionOK 4864 5120 := joinCert cert4864_4992 cert4992_5120

private theorem cert4608_5120 : sectionOK 4608 5120 := joinCert cert4608_4864 cert4864_5120

private theorem cert4096_5120 : sectionOK 4096 5120 := joinCert cert4096_4608 cert4608_5120

set_option maxRecDepth 8192 in
private theorem cert5120_5248 : sectionOK 5120 5248 :=
  decodeSound 5120 128 420256506767152419930578081360558175912010076783285775936719025094346151413050865609418303438771709332613120350451148500439150261546187820274100943874801020881237468300472241056706353660043693325399669407872720089084224724194741190064030965844529415624215436182357535513233054376553548101968514790976018221503852878999967724268292445531312791518114130915073350514372890508155135504741625386817671745849689731345924987013717548014371174590661229992798781362630023026492410707729330250043793782867042592123754400625548325016948773760463136430716432950262180325954059275469470718025142666917552030376368365906341198187681128452847444523436590433668179228353242554121501521611121976214624217200176236957968011025759709606507137478989842764781622865712596267776077078292346745750703800786708100915518253731354005527703233732606287925646793759795284579415515901069058797137300334921236266898547408101587797471181279504132198423813271357652223140047072783902556246036479260924031560062119798119783899171591706699712428974670401433033466618273494392028750934277000762878904283484438166022824932909979187044100617609131718248835418979334453330553043384327850401556657670797192803117317146591012648783619901560500164520511739161044040347636448555198520623562128965782405357730592385661159044892357624204915906857735277972610634897886844339716744496443922913018431996336461470576385915911135800213220714015561406267611885282760088250511671526873089344218956011570588688443435170170952905988013754177346439986215580958242326887877052122761864964424341496163373804241373310126101875439352183688752829103286174834013745513738560047269896680961890614504431263239753389505818142566995280969630135328358744885367763531379570270634748285590635081550609682906984845991353291223573689778707063657334621024465889983356093046530382448750486363130449891733821390837001731 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert5248_5376 : sectionOK 5248 5376 :=
  decodeSound 5248 128 8319431318895199575598838144281278300872011431532844958636682374752640856038929644565583486374377627153471489112179476768148986168583282888063586672138005301669119602144396493990475442993811088288046023382403896111437629869537644629844124969745208838170528957923649846293093875005216321100917698912398040556256823737414747802994849839201955024176517690976486608549337454847602605794330705317368784683867976476901858681357901038221608592899222358982382094265738608785058954498285337146153428056219626318931019915743874480410755251669373343298174953470566161083659280343215914460307586134900992327182400651988336853734811576319173249053503855513559621770032848774368332843294574134369984451897613793735890438996042776797241695098712943598497068957988267318818269392950522455297391142662850583320483169372624331636693985941397515892285708107833401966780529989440102496140488649948283332618054024147715500190483285680622018681015412696883825466743792843866546785665187431874187768927031490177768874239331659240797152976807653233535366425573893652758903463756910691015660145221053635414320508571966060798535360252587774570064750621005636106101171898292892737845131388085204971970850972381894762829336597163067661668823833328250396493344108009630991648401919217701939026708835445554172404295430280193806750260169711722882793063826590280628417950419580231982846845974603353021213855437538817945545953928073350799900369742373157724328063421595563838357657693417920663551598017801464860108755951270288069155199827963357386192699931640305863287843714336182851134694925509729688752248709348538106196788894147542481391101334544719265021311374598862584467595067239509661443297353690113895965359111518469213968727728779285632107615397097996887731599885056235156691268122756233925053751767704828595102055386002338910353159349367320941683180757322168851342395709440 (by decide +kernel)

private theorem cert5120_5376 : sectionOK 5120 5376 := joinCert cert5120_5248 cert5248_5376

set_option maxRecDepth 8192 in
private theorem cert5376_5504 : sectionOK 5376 5504 :=
  decodeSound 5376 128 6478803074232002714221333648932666255657897627454452141038901518637075743434661413784946364213466129072026689683156499553961871196508902380624543371608666801267621872089907658197148626952073114497942030820047043360825049373611603286968914990821506202915083483004553632277489645548527464416316415905742537296340495674824542902608816974144917826429707610618250893528885904897961325801963828984380616306949907739092952594802433814044285690708312534088924119537888402874764642875284743652525445065265107586831257780344165161564283058875429273246898747145596655816346960567183825251848224872968029056998721832727419998194343299244313709343236095516774488462650167794224237578954800274161088615531182303243961598145562407101673986591161279963417029432873133111998060091738936112778303225018366562878002193436182373660114916696968616637219146688764779490648793493498609156497438323633677790683603910077365957664408661149679285268623007082762751472141751617695805376989105806285696777132197629316413841605293793137300610082254247409583478362113737767202201446708506362174403536418957376852301331438236992233568476535175085559024727516484303143283900049970188353918887153500181122024634943085444947909342906504194347971318897719656719199396311634423211760581658201992058719552986236089512669399512004218354849284472101950250451464323074828538536444504993594865171830114002222149465011210549600801900649815739132625530999286272622879752984680088449974796179571091648342551358985101241283241022702030486562363374232912355467287735720593549179558448994986598160472339954211521590447002959883991471849364483587600155755032875117557787652945803303974341845145930346020988073302266262502694188419564535999122848059876177597370305734950802546739407825450757454591720534429708058744682458850418863254208511638648688010574598755431055236718686384298921546840867742210 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert5504_5632 : sectionOK 5504 5632 :=
  decodeSound 5504 128 8583115129784379701877615223906099927960024750880068598288519982160836613704063638685343433691904153255238345357308483100431359399217593633367186878125861632193197468938037225987424009434156325393539157103101922075217130143468944124092759814525102042956423490692322034624868533917587573046297559839778779538179381751140102613274724435051317147124609528728544941554718737888924534744967286529933936429408797453049156657644940147821054418222503759532362314003318832473729595463278168613482106777804427491895427939562699111585920369025321188595562085481483787486669083170003596403445663999364967302292453693087504623170217567503537998381210649147844374025892525226233220370088579251670534793579162998015471748410340796173441312604978501886150317535981163782453492215725140915645677677423018879098219288537949380103436049943337552612743682713030051593689692911340713269925463669452205249470610514851626715265721931246153561012821759425296018703976155172811157771909388634259684669329880247049339083016587839433311484445829270290812761393033479230089153859293514191165177671433837542653563838107381807706216947718972717097676204626264153491351886683050481520182356422172676499116540145535429559482613055096429330348542868194996471255945403010956927721905329742156303120932417027434037820477708030712479350960560668630617889759833237625146721166300818242431916176289471750019522034538390458573168235180757111853938014906365316065917581399645247350703934298348113200235642238013880403886915277446596359949334086992546103609700872586485914524326175383770170816306530543293817510927374227039553197866805194730418857195016209079814455170442721139225002553819643949908006038116126779916292636754843427225055426027089139461234376385149948255158562428248739820407747570329250100877537222159021685657801893294931548301930909139763761407476455496272197557676943360 (by decide +kernel)

private theorem cert5376_5632 : sectionOK 5376 5632 := joinCert cert5376_5504 cert5504_5632

private theorem cert5120_5632 : sectionOK 5120 5632 := joinCert cert5120_5376 cert5376_5632

set_option maxRecDepth 8192 in
private theorem cert5632_5760 : sectionOK 5632 5760 :=
  decodeSound 5632 128 7527880987651807648423344628483866698684448426307382690802757040309398667677112181341364844222920583469853508750933413081476030023495464192159875404286668581017081931445786582149883183914445401502532253463138528464949389984025715668383048335522270506920568662263384019002960233597358360066298844608045887524804985615196756627857365560112423782962453747585485733173462246693263417811579656723643349257583539771408637045269107490492261756273051151129000103965012508951832118260306525669723619340796938014214849706241654242852092368165091595371133223796826822261178957592350443515014896635997942686840397345824906272145812827872496809727559864968519780448497225897525508061918809452423907127204453471042233230374393291280060641992617011359321621277894974332242958131451825475676538395498548827384203129335656241379324887779047621716967041730709830949111942775949993395004014294800804720788775728492687104751974488464112345203293654668464969917705562223499345375626010373270791338932569583905623012820259114703205866662922357958698850541762541879440582162733366460245010687356054890002086798450136075539224726754327377992870331428819298895011770884459624663227943268072495114108508143680143107531528518864025547565308453354971145613918915344478293994768978664668915020552497463165234786341605862087271098149227640307835886395699120052493408644415681624324866587799327885497951841491781043568974863573073673356396582245205958398848733889587607136372467167117835250354140751893855463138627779210253464464816995016649977655734084043333135437804647755292360540210501516187635983668583168012383653649966962737197237780325092771708884742111414590715989142463075314485035833455665389306102620296102505840407516406197823330882733159672797373661517104116691110094612093036764560503712739925519274052551293777760665036265372254741234096243648194332515106683891712 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert5760_5888 : sectionOK 5760 5888 :=
  decodeSound 5760 128 685485418296251279273624725451618037471285994801968160372245464720329575521106094682607576293930517055600095354002213095969357746915317909792945689975545182738651910760152514381422993987163058958837279555816691230662400707411732799464834421267179236281209753869688931292226708291396624440119749697470731434968197930319022444623547662708222013857515886216018991081217287856008936635322596734017924119566114866334811380565093630114109147632890380206174402667950110104375329759451937060350580231368664596727232353267835032119928418159321738649112189359839179914231739949050656168608519529317693160361351844773433499615813995932344774941468496073520907368145121548246960106441600733938361784262062927197899447424435360021567772809035746353767402183570511303581457385307033994373797759890032466443774647251365731245233037491367776041391748585591145136233897518574322530815396109707320410862287817495616685158903426858350677826021314011270634905340549687154825860903077302295716894791991822357090886784893795634340096894939343710496169441539257615185707749537446704470955764774130899196089217370440204564300426637846235901794346763291245794520559187229139768056156140965308677931020490007186297976942401821641330986483310118044473854958062905579490230944249356396696927286123147750175597165440975739929150784900635981395900046983065006420979620197019689301742099263804498430577462377138019053840713360029729970233641915540802624699143878155149958306103628156134735885024729474086309269295518326781544642883046057183446263909032178877242751678547630867478906299882359261041250777693352904121453521697479117042533931026757920819120428849482185623560094564162304820496323358609104768900711024964493433844092175656705862730031724672055770378115802380745148762536347196338443732953776647425477115318969252869493091543695526776635412431070715410904410764087043 (by decide +kernel)

private theorem cert5632_5888 : sectionOK 5632 5888 := joinCert cert5632_5760 cert5760_5888

set_option maxRecDepth 8192 in
private theorem cert5888_6016 : sectionOK 5888 6016 :=
  decodeSound 5888 128 9633730143758522017169852842655701152036900033060876411252625022223125407970952265318405342042066747600356297595296895662908717204786926294831646804460827458110192571604563205628079251174664992693106301107090856786310674013396581099674073187713922405567603933833469475399591762547822157068648378069702680872054858928461528618474184432308396973165198170063194241800396467624898497359248835805528965452875663024701382805105617693512244026295949378171176183476615465172464942497126378540237336791865514256430847044986058792511082554127977704459506678990795591031735895983311340852966833693557805761628815715638451878859574960857923119583573640735254516947091568646769274896099070645066019331313170466454303361989383365039894156078256601355153390305664205597288962451473415310575304823156867990306985215844511932873470249465506811509279420192916039686301076537075105499681077009745778239020038467787267009921698013671434804331110768820134615580320532863158398647060705554479692225830513525772344477554722725543552103862259786877018637889712747105651469591343466147364750974949822633937505874585319149325696931097768023135741884242936949168454280268703367850866899322822285785638115995083847583560867243572955154853088830264907597117400127000632373273837536803506992343320603722382169167513776674331386230210881168381290784635604257145333983101157242099052529518066916351061078272472772480982301095499739168407400868600689945419029534705590150334715455952239935567307717897591310910128008355117416235253168209090572892476766184440025947346733324173941720178840865147149745577336685890675156370206337943383972903607439479900865148371443453997721149002608994901105556200945307607810021803622399480353975903946923705982276588901164816386445719392386215229650106620767113984669465195046231205628201318266445899007144088950227792915094583678952396767413023234 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert6016_6144 : sectionOK 6016 6144 :=
  decodeSound 6016 128 9103803390783206868944092227549776027647584902890851417179004193121367196610797665270401973007241779277007604621570439785897503966637806972428325692258058522330598496150410184805431696144498839822106750075956978756644525944129458871861447190301924414475209017013590255320887418369527602598728547355324019415836224871486575843684064071350525100134478006110209796236763033534547480462452507486711442729971360284220217371705442201469837542266340115268246558954176204851604450461143810200251379298795188434861287470492176610860596748475083553121821702834961287740778716057909237823278638598729877336818984843607112860704107286191482562829403030609519772710678220465005737658278420137764002573280928229409571954577415606310500188012448646023800571676078920804777177519422340619110780985393757125320999007882860856254908185809887718640045120132254152781758173373003344296335329618912161647414118899670655484166608449679020028872905115120203225521967361222963323885326189478299658819663463803814313155264429233842832986555477758361481939896262099124478835979052243909803201577895603705269400855631828995852949130870087189217956941421831161667002341466425112258011947399522108699321049698943135445070741627879244391817015627199868437233684259653245629624022491853704294934013415796040328744936986788293272898909037357822420473471191353292325114099458803242426077972572018297252099109985863768930718713394068813518239740453655778351890561078381353581624907669194753689132418807952503918910326605919074688413546822704984892610928660315718861648095068185298187500681975020081762197949018021552784358798154375559043273148728685766329714877940324591556835567069526042773212043191560755175610382035381312097928014214512107676141559034426331398197119955312381826146746629788012110857120366661605070955749422788615568737924297427708830005177275699034108128333670147 (by decide +kernel)

private theorem cert5888_6144 : sectionOK 5888 6144 := joinCert cert5888_6016 cert6016_6144

private theorem cert5632_6144 : sectionOK 5632 6144 := joinCert cert5632_5888 cert5888_6144

private theorem cert5120_6144 : sectionOK 5120 6144 := joinCert cert5120_5632 cert5632_6144

private theorem cert4096_6144 : sectionOK 4096 6144 := joinCert cert4096_5120 cert5120_6144

set_option maxRecDepth 8192 in
private theorem cert6144_6272 : sectionOK 6144 6272 :=
  decodeSound 6144 128 8842694632032717575782375670908727325528593808142550527993407596226165152017690529973938246489984795625693894665203113839442404990358240496735465125719273207356718331277930254315467738236220564923553507723357402405931872247079919545092222109581819336356895132243786938232330958635285814265337464870895414850256572975336262362382769040254430958318813156928249504886397977337755808789807678538382813753881420466277601889057492496585343931651633021710444650777999727418994091605053669646291242610484479913166195392583135583378053285982356110652854147386582672098943531530614637006307084926707614231598919410897969517620933466130084679798842233173251782754168200759742423991237846126198694684337706512431871732935028383189304452460528360438090512504770642239735902178658300832612656474379360897785529704106857854644384225643097995784793626997407311978971637821177383369766283247439383356695712211561270969241211169418152142328293516777990644430705910512545558561239200699662419011338291124009885229689099785571116852533046179779389656447744153662903503864968156595493944979251142890776527975172127044820494830117036597701242424516337039408611135494542946838629312769722837111828412843598536914792311460680064152939087418982990227959473546557579158893968300827857974007700812927725435620447782661109062089577845635547255653785691453840737401754476534240222472542310801186593373415209431307697197002691222983392771619179238780395058138098774915240175587800940469970180447876642152104953898417419368289594062635641463477100304915869042932970279419823782180796465342021982598721121484484174662968425769356720557815349586566843536973441238849134472181817525724584675281395397150609558090260526731978299777854031656687072338696749248372251338932384187558425804223280389922341251433545387317470629423587479100364984103952638404151499448050926396341099595571200 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert6272_6400 : sectionOK 6272 6400 :=
  decodeSound 6272 128 7530456118313931858030857784728328826208986449899621748350072524286678679511570423858266816738025985843786707984295155562291400855277153998422591435832924401712054383451062211176978619568984257167146738678822649313956715347844548204261323169397591113184786150433226777383973835341649848105205259083015985689304324545368485326804737731339942311984347768219299283000177207412713888184503645103796477081279457972414845305229257438780655376481364693541462573260059538306796311988346507735620714465914885008770002891007260077139735719626659606604183993527813681747823902399718955835566531958489953055342465779698742954021848515208537592811887499838426543411250195490414835271984455543043654968832360441293714268673118730740673834960136867733998702945847272509683862413194819474712590739126165592175429147282295406366891616714750465081597274267640995078791194083610542762919199529373756346072049185348409043612952685074938528196270937136429753855820604360227723945779346716115343527522191916712675073755693468758633009771151930153105283984045970068212891607382271977969253755875587737150906404818116118850450941894010931688029418066573390473577450928752166009714917925826001954945125399826992573662472082260728077416465594617674361803680701885131762737601323860172692893660915339776277490518955038749088042874134772056052144637044313189916911841456647107558182716304931070025778331829707041290414047657908855000794953252024925928310553128321168788292024142685392681020661602901426863779658596403350399528307636738862057100504691103345715258544460022204557734016277355475420949639372271308760817690139826449763784167946726530749405350927202341143229127294723562768729030948375560507867049311678457898244316188515710212010301758297824573519425008598605059752283410656315887474497206246075548677981046454860013245587225675475053972125977294882918400232798208 (by decide +kernel)

private theorem cert6144_6400 : sectionOK 6144 6400 := joinCert cert6144_6272 cert6272_6400

set_option maxRecDepth 8192 in
private theorem cert6400_6528 : sectionOK 6400 6528 :=
  decodeSound 6400 128 10550573491327532418064789349920414061906097047147794727916654504933336676686095398478169545998173251763256378259657417967090604353842532858136380765878633451303085772823111511654962671241502032329438451853623183774940958788624251872228117927154134700771903982029508033914094646874782658635811863913293549626255418405240544155944537967842626449966644946573357925081802695915223935699803498855896415212743401093901931842716504989276744499548739164178837435934064223164125886166631445965235128701841257866676295198401894828041981870451410733218850959173001353893217721802431249929386446285981869359288079274022615169121491370605198145032747331360866284629593653438396588720822051505378798672742272478481258890287680348616858877583217496874609336571578357843208616816441517932053293005419685759969042474231955880632134765997235039806239833442186320510157220973061134112005748458651157267988309258256899186720314060567808432390363195034129701732022706175945578095785598174314648270421864440503857449989874977995461371610647291089372808364900833601675677904596288663302534311676040126283255237324734555844982023115878477195719881278294493822585561717258211566946952688945859612406630632439244672449241477264743479444184487509929835668574732188104225808559995988525645729033355158073050894166571436010835779404038973628911520047032108910591436234140661953327619418473860268212052571859806730166260846225155683629329105339068088498779930856529642627397062107087265421601895996634082489414647951750036111611264096302599940467075183193011102475834422649976314121652756862513754696624478787997307455559776810619722405930855671826311078801650603034761559888500071228274237381409658008385322057294929782119958889866271055467508952970441886140168141730294096615357012107690767305933459103412641779670380695016950747006502180300970147439689463393058922113044316160 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert6528_6656 : sectionOK 6528 6656 :=
  decodeSound 6528 128 3192148399339618242497268476516342332430972681209709080121361097510207619594093967135733954663086162053659925862495560142578990803986731012976892550982045386980816258774160904229257067195996490934050861043109373258721755617919669157553959938527912414082809925442022495792271031669620926723346515751087187257990840850328125449858651485221495073359326213286497969876427324690161503075253352429555388832475773762587902315362779151140327245030312682698960745378118350107188012568899605230983432418187683567777715299532743867313562186121730804117635717689779400544349938117202358384137754081870598348689308206050934717373692839475760311513967948915578191856012728558556695897979925274926663628131427483606806265351058378066446396615038394900745841950933456529201408160040892089756059438104876523803151495606546859035927681544374463458686621357825749077649398561315973209565260661634324218038777526600291358687592162535829050884762984831729756229321970707194217038949632225273855030697182762603825302064824896304478502551247554373955308463125603898600507762814456083736739803505782990209908771621793708921535168014211554040926475022530844837735094975063297454660595951376840891887685316132844795088154584583733175292120626261031277931710005561595083820007864220245217343339959788639430620035671378140791789849620787851636108386977583632384573219019351470730028147100875119444276892535230543620724669381839135847259763759743171091235174360345949250228636673955454137496671625400184687535359615267762311454702055584267577246325960774378420091242615018409414769328400793853053467099145337093068243480250029434600786310807015877923092982546527711611508674917027315668905775371733041148080460267733166917429102115193323740506219470079411409643804864517317496112118878044444996134065676328219804093170970468002392368734791843796338024806269195841637691425818624 (by decide +kernel)

private theorem cert6400_6656 : sectionOK 6400 6656 := joinCert cert6400_6528 cert6528_6656

private theorem cert6144_6656 : sectionOK 6144 6656 := joinCert cert6144_6400 cert6400_6656

set_option maxRecDepth 8192 in
private theorem cert6656_6784 : sectionOK 6656 6784 :=
  decodeSound 6656 128 9375711491956980118981207435910820658899868305142603102366388125279962057737439861252884548939758335267746435016979942121263591638211965629162919950816953087491822854057546012494711010869336466299639148093018824321269802120117374854025505961791408200407019605426996751917153493443486128144765176222273208495022996702755897011736703784050176959939288702473809257778102110704640488731982376313649744156978315477551367572526537600512124764364279315887817768003591840934659338165213934306049795720018952373697943040623068415789401130157974136822964723551293816889866506534475013285652339956005278939155282308088321513177761734002466482504374331657715418308499247451391269117174359727926531466332569949689729890762299679124044017988736465010749560885785440198121659704644924744765294518716417762908130232416023605942515089780153291819238750033216012262184059194874449108617978499839348344966232694854610881313986715572689286230319364230199978800256489273679953655995632928901063385275243397107578316398470588345782959013136927954715358645101700133990645799739612377274899616638780864745907880217441187380409035279856344129206181557610384614872482777505307349556552054199328599797161681093978219988450766957203735048561889939667392650587347288629723171902533529621056933651782711437631087341556606709172168005099964451419737895892866826837439958447611198473418308470995982717811208557330211045659938144904856615448615627971881536669964677090525665530323552369298088773690518443212140048846152487708529903584231023119779508731800144568127387535475843619585216828426065809696541464710629079999412766129172825592686461541204970356689484041449094637010055895083670659428612119399224742025061343024947858278462290393784765097601260598576866528801715350227448186736005829491505117506847132250796280594183253298689421150328482375499940532135091591563815422407170 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert6784_6912 : sectionOK 6784 6912 :=
  decodeSound 6784 128 6613865465182091833204319876054615027347435939245268314210708548440766568292501323663506088300346138894814736949913530951770239208662356881326099525049768375212172657488689230311437944136038315798788706584990341502376167686179667988398024826182884281522411277797407433006932599677097489525493456855101456476873122601690413633166264287344973134649358457176777459073973943459488794710490752737471974039377775992541014241035576124766649174438559960360922417659718734656288048504540230093858287930281534257928652097575573494135140951960133594279652448482546856449022996929351360112752401623528363935830666531785473510001213098121209825311455620157291184733157376822239358664982086827616673089163541556902627867962871579385451170455550205625188865875853843580141874738773770017268523455996919332626536599213774071434304701309079948908278304317032465752181263066443754427087248921313464547334052395709329962029509177062805940190501145270620608399478547169239033149735132263087648723718394045417641677067346708629892629326698185822473972081037945443849843824658196758172004742395376449060079921020509139335391704494712255588876902037660820166219449823450021982985750971322589286541199702939736230266667977335004744619776509772051767608992153113394600702808924500793026540913166184859790513153595470794784798892991883324881581789899291188170411583217400361416229195176455782367264052037814062118866841301854404874457407031922119029575789412707383555397268843844536743522740398620372452572927742230148094952078921521273333045656681346871963552190594784432571572218793743240581911671643530901068632787819056816295786037139251467147396957787104028476151647650413818760407510722355735922717055263493267792066735278965640788690067423594239091683533115500415907161269360989433680157346080418206121063275637763805147832327832527043616534684320792427016032741360642 (by decide +kernel)

private theorem cert6656_6912 : sectionOK 6656 6912 := joinCert cert6656_6784 cert6784_6912

set_option maxRecDepth 8192 in
private theorem cert6912_7040 : sectionOK 6912 7040 :=
  decodeSound 6912 128 10942886786213056567074557848364296524191066427091216604494065303236589324351853947800128033730869486172044073223084251875401999780467373237033799964346608319290048683816999603590915826985564166693158332634478244531190228069812281180585936922935594730322853189763457750126379793989785178439363367207886706646092319698837068434431371986195946357520106604388722046235773827670607378040942544730803937279579523219217522807480267586143685934496291511815066123061359649416016908799891193308001032415434410906948631416534320974157355389377143407460995440326932114114783579356140869673901755309874834123738953629744698608126332648198096043568175389548768843993853860123252845782332736736552595037301330724432850190232140984395690663407152271136630285099800724009142384576473272081630373893565863121842365448727632826131312582801233533843420150826044736498275544098523881385511819262468807101204167493519243485240268760481118507207746012698626366272488889058680274621648857674870194608453283276151062015208848468678505399993388305272712543111093632397128283815655272081216055779054601500329367069640800847371280126612977606659294811288538385071887126522313914809233651559652424663242357619546172531819567183800327870856604328769177556850697488423022032319365779588874649952888298599880564060972706360325700150554907868703229718625724383828120305411963150608009250836482744685223952051204787240834720282909690291360675319184659466243979277903950710070871605424905010400830692072472108894816106919244445985410717891847144981865116451270546329208725423316758265003292245988615431142532579285925600991066850523152986393626395664005861695759321165989651619351150234678810629927664677859151153763987051102855418960748500700830045841232300574287101763601004009020627484298162728902059796600755688903637717568516651382647936223021484326129666566635833886292969525248 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert7040_7168 : sectionOK 7040 7168 :=
  decodeSound 7040 128 8063472743652078752708360619019102607874103411633387588458092041137217869239956923571808968560912746180060639576603425930354793967616746452056031097563631842639751627108655993948253747464303611734421746344177276048660178185563617066913900546379574048360979205289043304736959992847359022264796248070056076721751921024714240834156060523311407913766306804513705786523967210980870749584991932556839219192490682731359499530377334800059105040774886871172736882066151848354948497176801681462396307893336986589487704307537827177744407809937321632286641994299545157688466343459156738548480163842933883152276850140186734788131742328226059880687217858415947176623369120667446340784635738018433623247650760963465797420527458479235446914694160815106814286764056118627949264568068331373736380789278802427607644284101645968573105289600795721295289936924313517750048870899611931093908349879247642607548268971508748276803051800073728738177100512359282659440060580325324930561626667842187866438104391588244853496533280687196845741202081195797099769798411101047914925940408048110028429104497416017215237305058704715102411172435449005399153170920413513264162019233386809502116948356120758859080485518718268741966290192859367777642445610460951477589965016228659160101392252636571815368960624192930333476057059207800521604346184440571310658367843243280065651974872124065300301601336796515636172358595900083777364296613371010775979759344385178166808767693069664760472585798892585974276465057513517160775307945683984314180647120880343089977593427214015734952630726120956300900240263712897456472233228561726006216840687821087947976617415939310810493764439384107367125837265382394483354218467160532656428244150977419729417463969602916324848135185384747807990829689403339478261819132121970436582076288495198295823476783810577734051700997599518133004293338469146170180758279171 (by decide +kernel)

private theorem cert6912_7168 : sectionOK 6912 7168 := joinCert cert6912_7040 cert7040_7168

private theorem cert6656_7168 : sectionOK 6656 7168 := joinCert cert6656_6912 cert6912_7168

private theorem cert6144_7168 : sectionOK 6144 7168 := joinCert cert6144_6656 cert6656_7168

set_option maxRecDepth 8192 in
private theorem cert7168_7296 : sectionOK 7168 7296 :=
  decodeSound 7168 128 9768800550756091719079834145384526793990063887574701384208044758580604757747570733115785307058282003042233158616174701810185886562144189475152639505624267112510617270301826109938430110080889633720988770017511082161246665897338460658213287348140344577943330374522942248062332745313558771875047366567815749920228160592193064945260203031574384836663796212238424795914291553170691332131415305192265640861148543671478822033779065708876658138403050975902557007556687969427119129016737000248700708732305830819482686997486989141014721399375930221861398712969945811867416509200205409449106783740645101882310472273204591726255858568842036979502836696539227513330774363860442468404934394663494263942341024260379597558931847948079520177530365526186278472831905964325293674940877644931157172152856136997146437407818479570709285838677278049051127000632085737679643288381532823322782790762151400018930273772047710194845187533105731562501611279304659772328217308013630524277630332980002741062379457022983747910650432758711196151429105861418665007455400757052179265525190618182476641294240092155799752025117302475297456128239109890971249758322227939449907659983798932457645322956532553936425049299834527533431994753892751938758887767637720575706168919395026826241263188892966366102178845127988470701712062428297941060634324986264435415168116048870384111921446384844992433588143561500929044621339515352450798917220059435549567750069678724107751911431830222717041426941439075255293134807614925429877863517275770107016212706932448830018420521287583948082453607827227095794819212090328210590541848930059587344863085724674666569854777594410273629389113493045525171767826446982070866541209342511728424431495262132350931383962749801527706020814746038261694349796448960121051477349948249375095023665267594698245448809845788238215274541725953469676056498131896670832957201410 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert7296_7424 : sectionOK 7296 7424 :=
  decodeSound 7296 128 11208115619557339893957338219077152274801510609423550707540734804481129236475852985362732508351524386551896367234941058647216266691024105715700005321693717867810728555973073111747749628675560400545207849845353198909253281746698216064842227614983127337292894039801986654171250184265490646524561585280342545193840240113681637870605441061052229447018349644226074217718214815989023858597708296468373192759875585450237398138579734135750238995385891117514536854058520502248453407723818381452783729251202417354961694116538905566695669244239011201911984723393432103337045543021317382019862793333484538018261144686171951337234410839724511725611833024690673192532140543313869945280762742500547765446180001249744687031661129436475550263347734024339197090374661795319777126592058867194215292807550728824379840762065014347916096122925966526252394768530006255408952700419047704474056795456513950100478280460635549379708947677027636802150897598088518184953723867967615669799560676495946180267264403975264105729772526596121897140913219855389626000537152771367042809385396344523343620707374444650315841029313508259843073620588037117943267122932690851740564033503721412406317697755845794871284994899588412292853882542800663712251921710144980500663743364013358651624115603259804253858469405301697912751072152486046437841110535219123719151523984898265125458180682699574521739638354649159733268400604603294552375155330178371113280422109939051520997480388461650842556538750817217699867265235378215694863594505290902630135399427571916868328587062319140961959507659431814419949518866621232629579968112909040036033889869787180513005484010722829203091452055275515040319593355952441282033130984895816379891135076206423738131865966021309245341054172010534530764738731164968546414635859528033852921949680455953728189637614706346783600145263738740161291493918125850623143158228992 (by decide +kernel)

private theorem cert7168_7424 : sectionOK 7168 7424 := joinCert cert7168_7296 cert7296_7424

set_option maxRecDepth 8192 in
private theorem cert7424_7552 : sectionOK 7424 7552 :=
  decodeSound 7424 128 10682301097430126177314595283153716462997728982111738858038319235306363479379333320852716121086255421271722030871821059638797484023252134845657704197289065919906594482088904603013136863660421110314213956520035221085169285786422731245624139829907424893525091591898679864366265926968825429221674332447755481334661479987659391546556565608728504336523412250121082439129847704178399366894243053204821964027584795658591211554949081085506300755222676792961059784474875129938243168131900486201631681984242644237412618167533171522644976051237453706399318819165442045540332488189869166852975932003295699582009503177079106935691352010451408012758275437662747466843648761684916149953377925898465392463071232136747711075435430267195842151427003009267359721146292965422689162300739337346647942280913367783083816179337156287518616335826289323747671815562921134317832505125651177900710075479151333227712046648475783731179619690612553414980544207122570069146190225657314079349467212111538118798904421268714322663813612266032615759661911076848740665363351427514357014897541420841516638829852702048878581468747244762279167436783027877593137423441960291478725095964235386716616540544114387062186715659436244300522362272712573025959619354194560681126826335543738507485871012465551809636832899253142681535312008621695730319798699190711744017402830419448490055020206488585948207868326999002432723641348670729726282207192563070016572441539365486962418222324390573197697993425864609035856628964962306451966122140145742256325969174654141685888315069365161476877512719642232129924276620598791901507928594606240037057764748960559179675993263196967604503265991810147521011191999161208189749304723488726772417348961295874662079522536878280326447251324965537660023892683382129055109294863584899479104847603009764268635014695439801380241081704845217212207473283839951147996525494786 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert7552_7680 : sectionOK 7552 7680 :=
  decodeSound 7552 128 6461317059565079907666008604230398053961537807662374439789775395137668034784556651407300446195019904775739491236590599992106996897579170239716933401711137988798333332247108809820093251256988473921334644663871240129586848765914198640730549330394025359517075153157766731854544539039702471493301683338680964533169487972606073236104156367107937092625405780686702713067156033799583229202217688196812437511101239790621600722472977651546724529980679349238030891367320990995990489748576548332744786719196189353758306860967908754686811273957966795542729084690943908910433751440320363691481902997813808551578988739566073930603317568296527767131542185328692392611763689327487385078101072919052240939972400083715162339313263057899639385072416239014332265712303836022562993364480999200784894920785030569680100122185743713112080398859100853234963890855448878563745293351924845117300316373467709395207924697431752578159502489491592834058785655627674448449903430237980757701394833155677572631897299222468297231861903464943517342958366503533695417986528712532728403740414496439001705332109965492264994265428163682643344445975144949984106387264710878370527375506006499228377148148490566908915201475271351914843580985408681565150428527305990525443686823845377080621596351941736478761161650837481896122987768399896304229485220066175157854794439461700001994129031082873630635368287757724785399826413069692913380490901796401483840567669606485580196769618615379085547219279025371618383177730221753314512852108507248151330117584835316080883291301386420141345423496755050777951156693129993630811342841590880593716353023206917893393702107928266570866517269388178904385823227038855981763121447563868874272268905489852137761671551300898351872158259223151529868638943700909070995939718801806759396203553502481292880563156713720138000912923899778828178820043581287669516563650560 (by decide +kernel)

private theorem cert7424_7680 : sectionOK 7424 7680 := joinCert cert7424_7552 cert7552_7680

private theorem cert7168_7680 : sectionOK 7168 7680 := joinCert cert7168_7424 cert7424_7680

set_option maxRecDepth 8192 in
private theorem cert7680_7808 : sectionOK 7680 7808 :=
  decodeSound 7680 128 4116971248786109048683477423433833515322952531265881129617028053455520864562141141028711703809382313173497360507385622643719874392110968977875062110945644676269557061746604989352691572874254342080433256311981011102950846182333790080332061343432901568858919732285478769027463336682046927968049340750955431956079914040511988703144137022615587349956120168917275229853148234917431537411897566011225517297692972594533780545619019559010695780735707568141137340779212121486220666447214668161185119710452420060478220972701673025765254308068346984597712342377593248321526384811676856275761725317693208323073097875034068395011642873387440469991780062692755117838749343328971953774439617547336200468642111439852104302056655799268097421596580846788009106941030928015501970036191169807667624833943152086435703912532831589159296879960810289309942619790217022546824254494577336293560172154870367218157609923661516190172290227209237195117883648666470456049959029141236190442460487265042168915641653521017696594103702122032068050635606085676075390341459268830307017711020783409398612667383220653440269992770199332883005735730765956498465819131406423725945137569460722590978710498983128564870452298036959411973330259985518960621539756300232388621826624294916734375275089296931444585838186291717570844210242073112061544937765276958279925493187746338133862217262463664143010859955048072062917670456943132410483013328682197558488979404690578719809954418449539898370276781518339653360565603099342282570424162905846220233897134259545527418396910601507463377566208603846518845986571735444642870636701413001913600084004618398491675319519455548456531543712504217447721122276274724957296260237622256383136197675264007187701986423376831593515310500714669626543013638769814708837556635946832212504118479428039461319282138736699092748183612451065703706350082953986750288881652739 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert7808_7936 : sectionOK 7808 7936 :=
  decodeSound 7808 128 11476941550786262962698734943950697886530767478425968428960958154640936889790131285171513888439033977442785376800636006212625049341246812698000653289177156290572007116952950868692497467017310149850945916507954225954756922766481950472253945667013250868515475416125292841538804742686104353553618936776489419700343586755282772309042934046241646691115197477913925548337959078040450923952459923995872443558638117690703388114067070459983966250908650344165161284770417423350829802204751177597875701857024464744548030593189609072649145860554204151373823038653180836462589116983755460122929142393991072937342496301581598058845483267140163963023911365907481281007881018637755390918353816847468841084016783019115376211782524760481288647364469558400188155261116244697725035700776123400611022301705402525962732383877511906095096547631984908773731672639132214475308276140685997976930016980135070069649830042746191354873852999848908053780910280181252967828112878973470774686347775692675931284964795073933775157367853590624596066367054649336228408814367005982596537451363092918334448642122843377578010266386593329103884296094382215247371901523712602550617095256014513284736862291409373035991731505290760184798763843747698925040850526892914974259228595806507013527015534383853509361561502153439293580273104560058437765490483998444868716561705659184717418339273896054845431325157852858915806603782859079657470885849448284196959235953108494641885218150496406120618041966571445079030085113726512799213850177554214446611641046903085908164902717090766090863762050141495908165109950171808041064961894783823203025150569788350426780692049680652986793177446274700124231744668196108029481533021850758783181632337723217245574804249604103252138094421631746869901503715521650059294418594811577878735976253797463182286151900960898240487863415395648268921580085034331144699259664392 (by decide +kernel)

private theorem cert7680_7936 : sectionOK 7680 7936 := joinCert cert7680_7808 cert7808_7936

set_option maxRecDepth 8192 in
private theorem cert7936_8064 : sectionOK 7936 8064 :=
  decodeSound 7936 128 2535391686345686570515156392537371541091486284094071654438451978423958310112335333042478890930617629028990304424828682689162538048118726568450817621621536071036748662355189086233810227388812782263882466663630856331962930803554876901062086365252444022336126046605147989485787472766222976859964901863977792972897133104121015696325396325927837198632655773259561569258570959585390895808676454041178932512896794780362155370848715459316199424150232024522995324687971883304249708502732557893650835182093573042102014188838520136464447189105670080670671785077785534692108451508270195844369458899886395297519634495456837666080697599586543248267764443451566747175675818972914656050757247930456190317690043344435710734402346205797180749257037530771958607019511555929406567873419024555636135259463274724945124060175601547695578562233595027940524796795375338828355517878507656657747411517712273648109684124552822643983789159203892400383837568490541147598189258843971264837768165044655970676028724568852474437436620530749020812822758472860430654776920156620490424764262887915635994134252076005477689173292454727393275799791146590855078255895912457745242327275844577482482901100208387937828288676660999441211789841452078640926447021504330364478524490184984346667869687738745631192894153214105324141981105676004569937374974233180998338855938420386956941339794512654457312168778701492879149181878795666079090992876006973670331938378700805229949646265489452061465550751323670337054409797975668178040597895117483146523930235305983488096339432671477089907877840814301216956126160986107694568157212735821104514468462973475268071611650410685433476966131520207870460540409641733254397022988389211351303761938806304666301550186777996724508071547977811252679280504094043629685514674453368740308665007684867737917636466237322474365762605548849161593971333306230549412103987714 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert8064_8192 : sectionOK 8064 8192 :=
  decodeSound 8064 128 3327465166108872419086763832158170441024271961755042905996880997358558354304357063718568014912461998008165140592275812858551975131063283741667263827813566222918853340470554647325747405388862028717605377348859182996508962283068486483059393173750073929639319393656360498950507783571137487395735488039537202811338516031252637653106316001438829743102338705061381654040754755396541773635915354274606137199700451373801724662442370702193891674632517800245395156136245479205239223725844067857284988531542683492319130179985800221657544138642471223791334628261809333227715068890924029407542210896085736511191202243901863851391856558737991431404516056514828610947480531757708966475672579762797982751650964058559550838767162210629129192727848039613232146774002390844199241694150309246944899138500691928456511644143495217757218544913727536690607595295626821757510596890327980380708840057530713780376845774604087106267670354486412752613111156646533608129938188572363765979386259859072204190254664141540326336772376152656544637546498541434207019022408581937103020366682616249707693893506912321076231197135182641498874145270936678158389531595833648038130444727481536075115880465654801392860486396331479829819766784036005017271848429812631914678827850905531006040473514048677538420608159421565857130989450593012935911409292994863164144341525426645073052683629957116083677804611097835604942063991740775002279177769963263261126397802100503210001594407034464707532920074743559811936611459159543012330505898395551080924585490549791872371114860959450706196716469059135247184670570335883346060610244368402240335022114181492298040407205827239539385794711623048381732923201440244854690349645163982152859673466242442848127892439063502801747451812809127775013703204838410250520412270411360443521312001916358117334815007181765117079648189156921960143856367929792428082609662466 (by decide +kernel)

private theorem cert7936_8192 : sectionOK 7936 8192 := joinCert cert7936_8064 cert8064_8192

private theorem cert7680_8192 : sectionOK 7680 8192 := joinCert cert7680_7936 cert7936_8192

private theorem cert7168_8192 : sectionOK 7168 8192 := joinCert cert7168_7680 cert7680_8192

private theorem cert6144_8192 : sectionOK 6144 8192 := joinCert cert6144_7168 cert7168_8192

private theorem cert4096_8192 : sectionOK 4096 8192 := joinCert cert4096_6144 cert6144_8192

private theorem cert0_8192 : sectionOK 0 8192 := joinCert cert0_4096 cert4096_8192

set_option maxRecDepth 8192 in
private theorem cert8192_8320 : sectionOK 8192 8320 :=
  decodeSound 8192 128 5152683440724884672377615327295699836276312371670811089461627468913548295980682568726625264267992496720196588721509710645762951019152074863831284337657913354385418257256984013193542209563559051473686153071343296839323562141065187116562507732639649201295833770929036500596444917606129803549909917741544061461051869256947097865837476699739220205594662468641101627857174214878498575243116875794755416633611844295328588527131291213026644890469545381596595205381315195046633093192582169277441091375012188322018864046725549858429076680204709706286618395643167341228136128271533231774027477738233370694217699017008564721821705616820281999774288516466059919509652514351561122349420961211401910187907635254228364124237013799446015761656831904842975128270326473296622496184087244057430269368599428024082235994268262440088243234449482161693187637998258461873812349845409909070493556845758049625661980490450340885226250533091264908778653360056389220894257771284429171062031363897153260094263249113099162077884678976982120360813734737573114296874342676824351322428517244651685755701290437579518154415373987824245722840179343886737295986186999060192246074913017436467034524310336197245938465689900468048496411480999599275931310248949389071125711611395312354957044053277851450513741855594710661797018219377989171845988897153464152709943201325651466844093140124772175933364276605479412461487560372305036019996966863020422230889974233152732256533767758230823978625404284045975930345239401284063584407728146575977667015761182271960096680198615036558785806899422240480022626823716933164547207881155862673079624522850233691678523648434662287100592098157927664976427842864676631470881027224178590653944457372527798940451152142270962674013585986392983634849080306166577139291362543309516553802793708509403542036436702495491106713068830701104687027000034633714861955104768 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert8320_8448 : sectionOK 8320 8448 :=
  decodeSound 8320 128 9107416771770763597430010470362546200160451608903761905104790719880733271372000793469340918451612581188131972267059431152397764534298819279161622894225228095858952230478492149802719247278040894182965618542826162146591902880061139179382287535640791986580556964712633025087680306214653976677429177570631546091490452722678770792326733855753309250420726273808760718990159193783138376560803509753125635029774152999797409776488596424275887231798298394983381482314975993113511546371917635000542236110502591723028945965479145739056257414488806465273146325353854089844785016940627341363539197455881612823258788629350997563155349538205452501379083630912832717548232983990818014104268858671994465470057779767267810424250886470308670456139985505149250749868061179476947385967906256285294842997932004214041404990340490088721218509345246407609179745772488273731695417958865679539073354220400734953230789050354501688495558515057515183078050646523894777941536756081465503805287398816790442585549433073154890472290455437049076341538150999168142542675324737986297840370864423355044889893860912454373881583688328225109114722838005520018985813220969070674130742781232951071506847794250286870650894023327350273732777604136671516874692556531346387086286064146349603746222507399825538994425987965053442102239331381107517861987762870904367683981500528394471658535790671760202348256734950506187589864633004275331754655780992715445711010350315622737515686424778347699483145992824230145022929362663448117472793531424545966152305336407880827649625301707598868724092408421940184560859146936979398335811481082922227932810556682446251985563101785994809194679987595400749700117240123498320978474550874976110280963838295506072272946975189132678852740244093035302400892377942890648000851417434917766532624276594889274342265296800737483909111260260646984610963544433616978740881395459 (by decide +kernel)

private theorem cert8192_8448 : sectionOK 8192 8448 := joinCert cert8192_8320 cert8320_8448

set_option maxRecDepth 8192 in
private theorem cert8448_8576 : sectionOK 8448 8576 :=
  decodeSound 8448 128 3326958143187072644700475800253463893080879871993435915009989583332872872222524676194913597189607167487093444670133120385189086475931514552670481218866708321383751469656532243596877268582977450035330226823196348969021788372432204453877693889252120504497658018783768654660446072958791835544926961078951034495949387705471181351690350301883371715012904598607927913199738963481789882135980523590550927311712906269308210354906392897526192700113432018662555617627334722533960193928307203280043496588530648594147463727218544634623478359393125779227108670614409704205187251827643844369226802039885346313923342815256920168899062900618991047179170372293364644853465023813115506756551966957834582505944274246138603927533763887506422830872448805153153903151851859118635484505179360480754487682803882803943585019430501295994782257682087985922930275337906150223522837252436181721070211116239181384062479358779506690325945691535497444236706596680863667296258833710240137766811224164886281103052909953102719641973694093382874212664611200982678982994124362155005508734540392751425135465759952120734975228139162845404998393166042925629029048351837071530079387086653213596220996468261560945326311775821949683308516956125580041621464605561224669064284611536407826526039772537763721349654247956741002856112410010195011084341408508728985998812975916268852024635687310656871430379299254866528345483956763300351640601101887448687238162861973761820325994010439647297061754701196636731582185576520833492182186955020745191247240766093115914370791191345985949621683160218332469121453621508752066747845102671161340750342136608573297120559031621045063035095081140813662754021494249049759207118267233256305852624960225986151279358121220890975256626363018782181860761152629899090432718202819133609850326644932376832569426243906444201950371919083622559794580133470206702516423368704 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert8576_8704 : sectionOK 8576 8704 :=
  decodeSound 8576 128 1483738908436437422175301022037125513961728322502748373167803180515553095308297756569680131559905169785127767265744885539507952655772735441024191634387131992251286089852833480009086507193369308905569649986264422375193279725539189828590735662846605090228605108653816994076014332709024556560276102325138584567528574398680787404207889400091764771398620269690076050617081790884074298271756519693570572855641154028008903660983548269836263982877622991890859964189977445017928345029950120652731942082155871882783078343095613557108504107234807292950436411426326604382231204847899345060849068266783424394033807398656169505608653654274414814775208683634651880989986803743510242874966330300249037021147565472287729524983151796442833771346440299637388047304580237270214445800153374164107176872708109580006738460929096405616435800882022817764079535205265186293710802639418561270551414157894531993212728269265014481467451118045913661477301075172423446588859945245043428204767564015374323008809740222406233089717663702395446968886946785611821303519473620173361704904966615233071791206702678385860021619291364995098986933059534598265210109143198776696645407016293884350342108472823618256441071123084723951676991847966425723611360311364959251024432833133449983239645392698510494352378059465046994335149844851921590343885580438990294871398948679030331519456996582871736602300729315281707119250098195589932020870159389573525150396888199153821042025895512861189740865138344658521094792142733971425725117549502116895801701049911869952020009571307600301058611923785291715206542544805126807005563083674910739414944765407085061664215881406664134928028498660271130374000273697833553975869173388625503232216476815376314434926539167887389362042394697579967638900986085446144938827808427396517477847917611445034269866236072175612052135400464485995522976652313354128539226486784 (by decide +kernel)

private theorem cert8448_8704 : sectionOK 8448 8704 := joinCert cert8448_8576 cert8576_8704

private theorem cert8192_8704 : sectionOK 8192 8704 := joinCert cert8192_8448 cert8448_8704

set_option maxRecDepth 8192 in
private theorem cert8704_8832 : sectionOK 8704 8832 :=
  decodeSound 8704 128 5698052132501318531320498543625064557765713329885589938371570441500214663603146425060244123584396702572826858406100858710090066027752504907676876035005407816871958752992538523899055247797795036128823894983581646435588365253770339372729803793783733806865200346917226279883900928934275143258865224208859584496104514390895884022997336745549668980383588932868077005846295472814107392109782866621243782378465015382835934554998369782912941680380563421069430042058296152630063587040610334551344973323563202488186098079746383690565413313126844514703242403300911823895448210117270849005368648072809030438673437458222197558569402488007078098241860225408795241737408396036623745614557699110229397391995604467375914244725273299654643727145438587655194110076190480873374942783404258535676045928645383767848487983620383557968893665996822312329578655349620589786673130016570556590261984651954719863765138124982230795546619293668965577936298710434993196740903505295132465915025381891712053005980977661429519551817320437264449631781913074319461768678656508810173556794738257591405360087938202047087127285941229259728484678017507246871486211876197669056968864172226880626870265392118080700793059467455657683118227878011783069781822121685092499377421142857146679413195928425864860446490147221425473718743905895448093791445721833878174110205782965913866211091955058704793008525847152813626781357440617629105534723224101374677482425707462066858170908441663734298092090142900684378771527454283788356007717175513252846767537297351946225412664144849610953442759243194567321757406541783777300902881030333614828404727822693371792535999778263855659628514758053240368391595294993905645090645604320193713051412899969102351864199545692210959770966695023136602721262995969059810378779846920190752002902051203357396958929178053849439052717234699991991486480350034806033799584952320 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert8832_8960 : sectionOK 8832 8960 :=
  decodeSound 8832 128 6224904403338490001352282433978594521850905865178978650765209909697312808159687372889462960457944947906094220955394721822484046616633101068436169536135052389159440797608237982292269459636348850472907321548269683207686281084341893388482736270581018295431199542368780491489951498786523915911209900955578264694820075604862184500497747344007425721086954546398169155565587744749463385773151100945778489208637124791297834037259637369108404226219370598796120597930935488324056449362447538506758451943767324791809030667749363141985948821523968071270449543625616287669882018230079407328516445907266646851092712894298940434106694185163310963827860516229286627463763713525326113057330254310543805549915112329848154221748336877308928211178170293408375540871347977209338998923144290743903962519173075485270842396425858538661386085963209222087664177996844648857370248304185281548730538048906545949847290797572401531313640296568288380162860681107730067342955316713029215397785958210444395244992948115299868006875554595364324935622286156034354083269221964213381883046740249752797428520196950400037787019175810873162043515199732806971341681470062248928104077723059123839909538938335855967280221402027134171556083768249059898012067705243444810455918450181154914372692335615021946688399171487244938684751860179766245313375429979818261369580094961028753841707724340556151319124707857229299680064409251817819058333828127221010401231287120109898983514102937536419573893858276961479182989925348093877558803576772891450244929688814125435787005803183167011848038049199619573691793918777532178555722699071958358907931966528234480759001525235883481504305429946559986316482484958322890164312260227485865336323529151872280881490167707430346380662506297032189826646739497346488362775717323655917190201043157101439876228175409179398196131125871835327598582395311165603276425662978 (by decide +kernel)

private theorem cert8704_8960 : sectionOK 8704 8960 := joinCert cert8704_8832 cert8832_8960

set_option maxRecDepth 8192 in
private theorem cert8960_9088 : sectionOK 8960 9088 :=
  decodeSound 8960 128 11222012958782861206579096755582758593409587603414747089524947985742267648764714088400077244162178408821164518921168545119308196877389252470555463347083223841906644374492154292833172713869011333483772377207665937616974700532019905707234537627925237925879596299726234857025868796767736494259181509153515307344814519790023418101572091385848639075912669222124294019421220944066472657131067334115428312310505908083713213577258890394578827381017922176346494250800920681808825234120940034065438539058941276305184489489530791706327409041583379951438179130736045597418373910114800127998566368631749658988527396828851528168700982483649245047283346458038069883660305253354007794977815527425759243298406525590144511327027247157644094434812745875123353909841124221734164366406880628076759576589172497980321137752997984637017809236240724271647618549882878146119700413092377019148751540965111386014261518146312439339725720807919142755767608965562838973790825146606911978627281374171347930498735613819370292208723252136891608500484476541993460896069029891810911184206454154304862930526670652992390521862652976610408138142056436775145932628511791479217337468089124005607575041453250520937447108172383950957235639526297614328593453005569333890073705385289632773404655480582122458143206613349963667149632765064289518620587816940910751477920533694244965098655732763683044150566141563367576595054475845423556816302582295067684934411836686220853274635831499726501154348066637493139692562628794035038037793826337055531715365976078240707713157094386000753920875223276674739782225811479269654495184784265909424474038841234070284913097968558029312562770463671328929317916275396447530155782127276385553730670589894324786438538475369566937975327947033778373444794620095254415268036393415875576480400241336259767751644226236267857254894748339559768148029445934904178885813218306 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert9088_9216 : sectionOK 9088 9216 :=
  decodeSound 9088 128 8322545363753774648809730256128254836327103316280536545119384928130960448801274196469516472958643922727914236549155179056981338239359178998739530820961379680778256107160231204776703971746745368849075505928012047670729675257720385566794426929535714133357534525784253199035207512750841032290232775257912798045480829349771582262061661094033284487990727050243173497159342236449858778287145983482351439557113614083184398739490173731159727596044856214116602976218176806155034949414631089173312819534316499202105659560441747107795335478831591242500792063395960523676492109605130699063228854466167040114835352527363548751858115551054298028072454767633825708859701667397255645862623977180099067007060187936756663630487183386303951016830315224663616307656085468165886855173016052996287127119319435787114797046919243334671079856984334236679559992685973323302486699678649334762868928777204848216699204877158252367826887376022202205406673207254259565998122148643408604986030749100729779119764946215484255720252404269365212144101467310451922297979199248430004187426346346838917051360298379583737098146791540505741049414160450542380057135487713967340361526642671842816913546103413275846928727049628306978690963766199747506930586963798000845048909942525939486849088191527059047840491295308317260730204349069376936060197728867780699232622317410959762999173986641842631806669290500991200575614982101292323494250796046890632369867474285249490539763897129583723312507607506400459039629488948940688665640371359844728457130438283912570440682595149840954394830594229064654799453932414496152143109503978262828145097747055178780804164737041601398444317294815243995520401565497181114763273564179962938034658438860207283094867736849690051769952760242367797664576639503717179606188856254984206027245830827464625780577823894169876633044251400405378339850983827557078664944159234 (by decide +kernel)

private theorem cert8960_9216 : sectionOK 8960 9216 := joinCert cert8960_9088 cert9088_9216

private theorem cert8704_9216 : sectionOK 8704 9216 := joinCert cert8704_8960 cert8960_9216

private theorem cert8192_9216 : sectionOK 8192 9216 := joinCert cert8192_8704 cert8704_9216

set_option maxRecDepth 8192 in
private theorem cert9216_9344 : sectionOK 9216 9344 :=
  decodeSound 9216 128 12007407217652480974205579650343519818722327821939898348862759081635727724057739232011276374553792136921136489678997081727869912853566805373176822651974153824850967399030826705239402281083082382955879577943102895873364983587147594432539389117044818511676972352949385169818604899663085146580041605251911497938935965772720426978751295537326179970305850113951623776591102492276429216047996892675248112927571228096962442260868001457884571791812857475873597623963339330486453376045871785150981123757681742963356642418591553575837162100745844004712414965166287875102164344591589426671000166393735813250643270044688474509296544445094017997436029448614785139191713323930698431599670486512134934541093641381312013856828316490803565870856810565795563830011531856162093628127978010982423677589996282777902057514136206802263225832196584556472583733842889257568106829220702186165508461147730260611482850910425790135832149734410317817114078178893134232691944639916638464833025683055619686277541124550179848230666138487926287653922058468316831800734601622131504805901668959775206250148701340846410985766151725402352343741709956421886511361047838784001285290413972701885264143456205075342225195265447845051805738445374125548427404343407990243914011547957569058097141753371340070607612500210165369724316208051040308976972588517533674816203220404799520228150175709743899803877845942609387890013768340798729698929238767322914460912183451831019944506211010635566992095709536118904197454714669981246330498329845986045081439681172146508628470286029804267003555827070182682087184386148313555258583472347564049752454848521833020438477821270911531668252543691312898413311835518292878090264470329778992466207304340371782155843540044812893105216112878853195110461545524441073235530731522485767035405494555768398447212803625892233466163975655975395757158322760160104607823953920 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert9344_9472 : sectionOK 9344 9472 :=
  decodeSound 9344 128 11223557996555707033717169468182988457290066663682270349342603995646003807273563252795850475302778144556275751968953091914191959394321805871416583687139225148882710271522876515607474452445603635029369326678681193235788934450389351374019805993522809083754853416334931333826457266795003133159525494018455222300327089480251743889643859682991722603883088822692934281487888586114715744541056276460068550326431230716222592187100935241756237511447240681359137099572687375728503921921644935845020536132999992350079680704606243907238727275460324447068134851131358398561427190627600122906049212615733998473703461613972942613628372732244506686823079596819382157258616770687723433872259632068332375421116502876203311888989154638632938989449647254960485866734666594297353794338835178400318746872987570041837786365270016736968543399118077025065555172539518154350095164161846500060607412208519416288279987793967596594555735490004432703222555183379622277810832057749961372756457999059578438478956876311688857446211167384245689876405451356724750273694545836696099812433365527233686825193542986109804533647958977766833308223676228766492774155583795667594509758184661233189197440778751400198079613031387007708154148875251159495284417963299238034271208820289737429042842580906623451044811347285918067365651709999646644323403282180722953123149013705432908490675277250436603589378589728912965630189961702890747401622858909686291663501304409912359494372670443612647347798063543575102836251991019521039133951223415715183987538889801916294442675124322133771897377319248090897512553475770747899772296079400458419645837110325431200955250455804705192171585527293165950811410458245627629791985438024719962849834301768602897544324836228509197533322905166244932878687581148715602094391799557482782039407364638619201502983324225024376838002446344356661978850591567292204652005689344 (by decide +kernel)

private theorem cert9216_9472 : sectionOK 9216 9472 := joinCert cert9216_9344 cert9344_9472

set_option maxRecDepth 8192 in
private theorem cert9472_9600 : sectionOK 9472 9600 :=
  decodeSound 9472 128 9775500125336479076228410630993737085650261308910323744187968141610739293343085116308391329061277326262767720558777127322075335865789944307774229226364552705449331251185590482310487778982325630681704678981267017209551692703243137907642986108369669606252306505541929244161957351336876372413795694929856776743904321789750970041316807254788683348734319414779516404605189725811233831180958527397490375439121022804601258363142886962866146238079477990189871324292498259300349906832358107605399855535769948184082000599797659373104414615900740727157415775548037414564134194409587474652767156431509756558488563257172740716615311489491111550557220386321732303419433152872772986238156421880996934776411887178625916198674992619511311838523825840335620615654908200835870099185960335395306436934954081094009183330449919181966042774991087315269441105051289332240352212549473695480608790607892716600716281152250934715183221821192869676969642860583449399543196623555711782536960208058676843807585163930762536240919938268882779245302446972434909792824614148546934369080886482114438147837488357875182896761354055976538633017395466338625838067928054499054161720577994344419939194479062927819507591707500416439774624915144020181986445628572453381643502436531255069187447892304648718860704669126249921674098275431743797872643258481848283600710320847081281200649796773418903337250783856120850563102236021979342598610815811365120685915417533773195259014883784662473691287319978786435679632607569512966076859386580961553527990755745488727571845143880306568562319931097168545561499724794873523943742257829507198315350709227171907033464519586133182295763318965732721482075130895087786261946290690220844220392863588705090117417939537469136364705117185270786574291737721868497087776610135960032444982785697422545983522795020095124036596373626572626411127906808894121146133390338 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert9600_9728 : sectionOK 9600 9728 :=
  decodeSound 9600 128 8858137275817727509946377098233579993893161156432935792377458987225567570153960438954310603755461042389908400310348795076545804789673445508028212504877766034206015346589531095078835830573652722270097382518173944889796398797076477861700421916276630258716210385192409505276711341672863949581377182016769243010890093258681906505819877356873462302852797060304101756159327683051814151899326399996978906933433936932956635199692085573491270752737755901383326970123783766405425035066841195136748894677824631939521867319037846814460341606063849741581061488912949417326472148886669923199515586761220990351445463267911724457301527237645817876752463791116286668084851151211872442683709356690766009939325112912294406206695453523802814973180432819788465648183296251498075309590231463490159830168146846959980462394865657249696624246972133356428049884953961618192666751326501564928078926981851602009353330541701685751589501053608408201720922422570195769770564587983361259952101436076384999045132757016070118147795477103433447787167091774797416288107399684076782990358334641411013361417818529341787793863692868149709034551839041602070141753952187912780469133592966047264278858912127699654840786684958166697684971717700804318011709064770454089451840820204233429645285607678151129005438712834684537984686561016092674461020162354260141101225077140567071875706925818180281918093802269492198620444847566357929734052791252687048108341193870732867797944793664643277320583292992969885895046783155579543247019757603542078621087388661844387901748507327927592987916880336066389663670187893473898600303829153415604046432302437706404670507229982526748088542551764901022362800883506489678011512873761933974833507607334560004936160980833125132199701934449844330325626880041783971760953688587408254321577384948382667346516625453345983832458236253228521962198290368423439041628743680 (by decide +kernel)

private theorem cert9472_9728 : sectionOK 9472 9728 := joinCert cert9472_9600 cert9600_9728

private theorem cert9216_9728 : sectionOK 9216 9728 := joinCert cert9216_9472 cert9472_9728

set_option maxRecDepth 8192 in
private theorem cert9728_9856 : sectionOK 9728 9856 :=
  decodeSound 9728 128 10437141661029401770210246783470189924093741485236437741023886516778891861278526287817526483151517197892682976611709851588180088630826697158254740209355076744126760455672799148160017414439445596685331371487931206116383916928424723968683802157997371558225158533053274944384448690950766688934842603404381089368640950663349328124329195697123150992032486830754486801707041426411093453219456748959648935899664098045255291995490606196508927228664409442954895998342371342982597018422163724431844874817959714471076178178026419799193947045893487931910026722311342914357998986502323182269051353454587645625291093229725559780151904276429177906328862559793876883435553764810133763689193353473690992974425415456141488940491540707002958540926409698477657684031682780108186214785013840159929921878230401720878663255311540680443196071038458405222598265731027126761227366668176975151189574750721990875077295175590841910739535066702976195057135356882252358666796399466006263157542140059270559686983852498246129309948328477438602527167441699292220156765214615671868363940921182880934519650804182979784267129371778407702203727230881743615409626718085334553339744372376481789654799408858314767379890537504368960121067431014034215612578518292667780672666212363336917818852415668824285139765981209715642167113948987720133163779952945507466143301488555198265367217964274939308568177056992665042805369929159579285286610864938664082237737722584711448445962613296026749303584445832329407207580966255162505691640662173129328124965423683398774220194965017918911445353325842667205665831928767005130093649445029398376290936114866238532845882552264505914164449974105455285298586852198523999005512346542160736778908067791821448131632234466520654922691856915445099454688377508094094840092819801243379484442677478919444721369300769163057896252359695555120459157698814103178141306458112 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert9856_9984 : sectionOK 9856 9984 :=
  decodeSound 9856 128 6751250261505448758961329872717440271293048502089519344858015974317204342288563233066423217775891274320375161553269109685321066691665047210231695511171049846636122372924184097799573939195649280781720846943733683612616854610231301141194349609452814488000601165406074029204148102164637935609972556059446643326713981113289024536765690979892608528646511574662818961817381246222139459756854390239663503859553800060236157919928248821228306284078055145992635030851963616598435577328579843886944307107518082460574114656839124431156558949868111703747403499252858294204321099042615268617333202096114170373073064588940527582843488168438508158923381949289484137562958099745440589581207301198539366954618003188662342688809105158161757015384196914210983576585914890179596665581743973916659536128397168031809694520409277802511847756786146571280227238452370451735842471117490034451026364247103501528945029814786000007508917005345760799497971461183241316290479002120285745338147617349171855498167381105765151726988492088441083635089980970291277214576641222548322928774477470241581761059260941352024406821873049335472099911288643518864410255832941701364842335037273368123841693454595381625179202084483984421797826484885438851601198520198144315342945662062754861397106081039009521955016086013785291880328402613459630810440093820109289039456639198622377411201498153412118906547966788118135735181539327866868669471600268345160088064084147439891624402938684936989344676577037609423399026688447184715036372627158194047795446832892078240325892502697145614527402139091656303252116638433148026477727507414313408259463531479282692179189269174148108092589302784184037748670417272526712539565702224618190356072802976011277353457013527035949660105846856660897725863847383949650384247574651123247334450136025429137569082199984908219859369702243697141798333270435235790023389481474 (by decide +kernel)

private theorem cert9728_9984 : sectionOK 9728 9984 := joinCert cert9728_9856 cert9856_9984

set_option maxRecDepth 8192 in
private theorem cert9984_10112 : sectionOK 9984 10112 :=
  decodeSound 9984 128 7000529239909951685059385893786368620892600459543949465553276444117901554396685975623070359064278468780657646260583126776087132985103136545668242321203197926711891753498214712109075043363618955180559412717559060066558905601618192689570866158633700969357163038605987749757405558114680606606792040673908765281623342753640468303616198351791288928620902470274297548168406457735040850221943827059898533957388699986469937208921024235830142137926978717592254510707569136585152980458449625822273102529232662634289681934730552292041630288818627570774877031641270644293682572467681825110678259324262703733703648459882228723467186078067387330187541806464961165644224896994366504277677564602892840927667826426295871163190541739426496875357452984457656498889401906015823624460940528192049546897218057997568838359220730107667472631494468317252462937654655113548306002732032111969417032252756415320237800807332403436943846601444142399954453615169606140846329550346885441058080513564906631687497119877266539612998838638347248457657942660681961210615542245165026062924739684945318992679871739658512851074999399271537840504606893982817171534529038995719042413955054625272429434021342935869974294523412923812783762632789435316367562635398820009538928363780537402352786169708806145746483231939786836100976945370476043923169848629716166894007974468966434578003254220426218214906495451219083028236269912166086312708820945933920333624633857036375359582971553285635170901627788850256743035090539740848746089939430885002698071562431217432907100690386270803021952994259955435612089827961672626053779578663090917315097872632111127122222269792413101131389742190141010543093977426690845905709098412525464912424131580767874967492487498741412127638297156508101938063242786417853110834029304203822059953253370813785338279799859872108891134008410431993056339980063205163803395372034 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert10112_10240 : sectionOK 10112 10240 :=
  decodeSound 10112 128 2803195384148674307749516821271423231945401010391430124023684089093296273765375028143150428340115749215063326610715647402570887681643086687681925836335102688658035192377121034051344346401112310821984560279362439241165121892813648809226317688160848360895967940447262118762466927654743833913391061349539573518396904709349530708692733008158813284820790774531344954609763545636484275123177535955111555882419768264002727386592563600893420833572909732236563298234802555863737010127501429722509385795330664750904285395728108351226918306817725068558542286795431671652728325382734527249318349168400130764707073948081289438085288506035185131116678111379861071010128849162932342197411371344533169308518827006425416016076644229765496438487954182906594766912684567500794623858561150786521063065826436516994696956442674633463925170156796697734591533629628521881384806593087347062660040404247235945860560588080258923878519034966791018219681453183497853497963875194393061770258968906672098049522969414700852693696359047653084382686847451747682837526355338956621203013790797839136689103828285424281628448624914251110508693716242849266489371092978275005614226607730063905403948277157987891867102688984759225987763038921607498633400769120628509669097173537694376520175663350701261617712174270747530486150339482177889517905172198759233593309799575019214517056453302550221164997039976390741081001410362863035418887936917907253605075519163866346959932297158277455929157379648498370816219955882870075063007816320068498715634343049118767965855880751917890054766780453880640594214095705889352573208722009809055033672162128516788908157237401755914766757491945284782419401298620026300107432646562545594018702812535233898929914826698092849503718473164759446268105940709966144842453538477054950999790817674739668786377341876743809311683161106832604542731402147925675018557993474 (by decide +kernel)

private theorem cert9984_10240 : sectionOK 9984 10240 := joinCert cert9984_10112 cert10112_10240

private theorem cert9728_10240 : sectionOK 9728 10240 := joinCert cert9728_9984 cert9984_10240

private theorem cert9216_10240 : sectionOK 9216 10240 := joinCert cert9216_9728 cert9728_10240

private theorem cert8192_10240 : sectionOK 8192 10240 := joinCert cert8192_9216 cert9216_10240

set_option maxRecDepth 8192 in
private theorem cert10240_10368 : sectionOK 10240 10368 :=
  decodeSound 10240 128 9648673107179793535228701792512994399616063104359008900021106570262770597510854435469772426421159516423265267198029493760159054328165496000726911143754031725828568984363684787973377804280765930375694027057131598538515236072294005640110250927379249732696106895776509687312957231566468769586766722396878713710445664780102781326377250246395061827449499274380971173815315437276753077750364519931231354520582624660181672888136799296358407677971826924457875868116459382579296179170832519994713647576278843365131759061078192939505989934700428271091996871499578050597281502679498486999608142736723959285672175946201342427083461742710862322988135207413350355973146279978946510695414739307923729057368217616590321078352763241687843255597821933896491631152273521334176320415108597901351017977890851069924580042683789034415731606714072950722951863495705972585178182185919275873365273396098789293660485806645591306079075925446207051232265093102855627577031768438895994016617695843955986684450930727116880334729266116408362637657005882739704745027345641894704248644950941121278610802981351868282852477584177757546084871956668238652488286983851781100639808249961677070667101353080492991964725124460286030273450331025168882753700984229577354173424971250164293522110048752615879107121930261695885910542973144089784097969029318878303851963604903380767625614906642892261550684055769542899881290557301744122129194669381445978694257029283295110461070494081544109201232877119260394168898574201237653606348170442999027300120231668946824818769305166153581878274313792801620409847314055301744643089788106577455920826181800101492234881880177271373341647528678156157360343317005307346249840134288452900179553505357801603612524921596342182185202170193813527094954835782742539759084356265345981637076202532194547048747559717556775861387206024292470560674807209116605362828878851 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert10368_10496 : sectionOK 10368 10496 :=
  decodeSound 10368 128 138064509394188281238821070753657087823743948836735010240254647688262751549595497429657496976229810014638487746732140483747256952087233106244151540393924900529313739174701936402012417415618724616425937686619099969939920750446680930396521072972213239001816676146267149044214123638076957502074422272158350054356389267325590363400645524105590289184576006833734610141777965497754655999471331060025160990361253492807866405238138511006855632825141287454536353222149251297741718346919303346014370574525569124664596800470978902161306905055755785254807283799208678985757567099624568885625796513691054217379978578212068738751153276158847652543302244869931045568481450489793763892529402332600250630315898436432980610768301130931810640100004960480234681554153942579700824931535687490407969334058813719220733906834181019530178266236016307581014308819775116775163258906444601127925690535298848563190979966275070119606725183387535456459856751240040556372065209327569759760589977195584025201543607664040335174289886928474187157439519184778951283267897140738345741071152684600285220873197891932543775569024075817489984296112047426902134386584163341117715038888001982806057619512313119352985979401156427666151946717950695610774107280269429414689958967191722255894814038005668307482677482858071634933303155157897652911732733588642578336128349248351153429547105849618331842582114342617283231679064903065402568013786754058728527186714548791959751394320824888678052052465269338081564905816203667672451221499188126535155200971369459127781869733498144003485341518189698767518932668083709407673309196475570073420409933095179366484675180800275043399287223060594413205495380339786356996037516288155791476144998529387469080658101790853864596375160457668290199728944639692910253554905251293252448921930270199820053978829219460701585195336748521376203367091535862688167311185920 (by decide +kernel)

private theorem cert10240_10496 : sectionOK 10240 10496 := joinCert cert10240_10368 cert10368_10496

set_option maxRecDepth 8192 in
private theorem cert10496_10624 : sectionOK 10496 10624 :=
  decodeSound 10496 128 13323243017765641331346803345157808476395120326391432847088097608867721750319480972935769442824268606809031770929453092725054830150324100864527375535686206905178186740723713779737193286945444555613207781747801052701482392620368567160411947519972992621776110181482681836640294611975846099569458752629261125143284113802522265771350600575697822731630692915584732932299695609323148298665636558041682258270470289702267898865412140859455836478260702147812613736383325162493923921514596292707250282002256806401628298157371359310507917364617743290174340914877032410965382483310343680852423334297959369498174310121511156078315572204594262717969421147456518570913517729709597407739152936028183097848145442711001635982352910194198090384832458914029966973770760078137437365142723278946157189274224327961668159220196692035926866689510190853059307015862714493024995963071486882577401368399668218739607191086545123417545985186228166070783786183242850531536293195472978983494409376444754482930208283448796898210550936821028859764533186981715087785129700094930720632305173914534292228765061487682408502170826872316587512271044774071416887623813640949202592622306442152897780936964354333440940160763509596587786083779390522443695198430694518555878017484913415083275977625576868372068532295017551086654829679694177121221635746026433499997109022980988354850658673253785534517838047285641992364532066729252948150441684315827909892892226071229575202884299373566395827242006365221240351495202665097574344826610792790569378309411473798256913294205463946920606796741029052498116653886186246830925028483205378234031509511920111004889026834640560924242154612858154307473281437695637155965057337496474693426828603827907871473496540373098450797195717601047176688274690184844592612458138399612093481392000309929967833487780168921300150257942882308589421146360819411198956970983424 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert10624_10752 : sectionOK 10624 10752 :=
  decodeSound 10624 128 13054939733316760624318719146184878311019368103371443005819146168523223403552927345000430465512469122406733739078008080523541095896266293437366337020191960790032057936564725252330519973657823201802982972453870235523632833255060778174874163547706100015343060100016401666035275686007202145458653291140659826899829825575326847818296082101776144467199537321447767033499561571880710831886570914212864807659453131053338759081182205938988238256050355869389406265395932342422994907810096602285841555888469998589352406755595414321685863898484630095810402748031000709183145841180359873136542813806205337054797510282277488721739046118952632263199288781032377586156145204968394486334214778177058960736815029244184964441396898273060755625097587805128704677050896591082814026764790462580303138980926645075447111999208038093102530225792637439526446673865072640379018543631960825773596502262611899478801655113554811871627357021208582262054967279277828863328965995723284189809534940747493214666446832313351187602615659612544770700653265170076322806872593082097969646468288638549391291081477071218099828458799819938586002750786950506088315230968566836799052276991790531278577063124141157023529040043671186589788003590302483823911625627703851129938433598758534135903407397014220102261201919568840366901791965311036475018523102658474363989381613076547062206114949938155077488926959424302365411587902567947231629650300540760485038830304798909696499485258753200571003924626921202332165766920039460838920014606029635739570924260171313216527244705734000239461547758247019012305089638087020132765376819821911695400705418192335701435250756974687988500040435122812760289461488608487825332437222265497461961139937383778493439509458370239403421103741397060929244833796866085677846415264948243662587844373439887278640434280284929076487245168651964306966207841090374223943777142784 (by decide +kernel)

private theorem cert10496_10752 : sectionOK 10496 10752 := joinCert cert10496_10624 cert10624_10752

private theorem cert10240_10752 : sectionOK 10240 10752 := joinCert cert10240_10496 cert10496_10752

set_option maxRecDepth 8192 in
private theorem cert10752_10880 : sectionOK 10752 10880 :=
  decodeSound 10752 128 6214113013266259883214566700477850408719030754073260720273320461241046263725621607278456106311553155143333890625379603752954030726657615173800521938732372024714196920844030363161426852596834873936113639093262053642271092412831471104156112914122874182581540095342253603096285380116392781088816079472707300085657244743022002143684788801771852812023105044937892475428487687755295411869671754296643422110180720815234237976803698340788553509694614225340662165984197795114165576597899062630871694807724084952150603530563217299342959760638116832053545521473473321616384501607065421518440811124652717556177520121800839409479476876345503609326000811985279336169625598912293843881249259134308422280536063384248767265014307449445128115588021693923557053917258663050441830000928150289923739518678055401483763365273774941213214525654057159469312661513696810394422470298675691289172993318442361290072809356500484548822613954800620628807912141430539323017587706293425748613866802280026416060006642057758262252996002237372774704209605446491021570575529168921599119523880176705454536122766620901648130603535637468878953961205987990203141097129954826454456945722683778437114221707004526711118753499087479315381239272655867731230010387921794793480246997314406723720155954748413210571402734348232382074681524789802874242764744460278225281943176698095834205419501660465861883447294447813063679408720048581112478263147346798806023109902034048567580029991849006578069669180522909959725516875993342295528536661245508494681601207837485613306823767162724510454614836898970620838680541252175979382047401883534078215446453744945784436455605370985466905101617706605398427694434151951100975307084475792956604169508497186557594393701894576210427790670529346735525087256992454156179204092407016834545517024109882479603490421892671590285456984162747062097305950105113143113679244290 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert10880_11008 : sectionOK 10880 11008 :=
  decodeSound 10880 128 2000838117865118407102365183143476780757624679358657564360900468287122689476811711848720501420633032739820073421877970470639219850640530489229972158733009943996229177245769890582320289416914387375329661175666618351765739494457871456520293033774211635465520319061889256028559314373224327031166011106497384840766665632861646055829262271449193713099951228004555995557916041598486813036408791524254242344602978196098933756302237434925026608926578178525255187145883472544033025441184693538494243569371003266008266992554019829172929197990973395627514345533588173581443683461787160149578893495130409857577243115574525483071983878596035885996258778849950834739463158003515632333212110773967387103381750216775206355420514936786492720705501650103361716166016972152496021112383767360474042981229543599589697980279225596967182638781265982608167919147690938537824093789452657791598849510641377692924121524621886496433829313855328196677569183955405210838124198125231074891177788228967219111351274175920032573963227891702597728897530356203822161378800650967687226920043766272058498366893024165975731877943320174657769165463021776899065005762494608369017505150306721372485925888197943829440506478750243326112669762229366917905515464437833219666961235512826655833865909262535020860596839576745505080831261084511875164444136304343059734551002262142793684436077519396937733090384902822761299566469217727367939043951391982772838999140860190914936461085578735565297244294182348628852562237641445951686477656880717826296825704183115515264862671697306608839871259548720935758054281225852856621072005393187244969979510343480035015365343752236545255216152973351769173161481856645457435579052349443641783187324873265812453796243741310304318356652108370456881906046491072414281920193903949820911689558755333844135682775516196983593825747033372198392609184184709967955064391686 (by decide +kernel)

private theorem cert10752_11008 : sectionOK 10752 11008 := joinCert cert10752_10880 cert10880_11008

set_option maxRecDepth 8192 in
private theorem cert11008_11136 : sectionOK 11008 11136 :=
  decodeSound 11008 128 426452548564264128398676513440893680724542094996852512473668907360060965448632511141344033052527422985006631586447168968004462947691358398335432004574750669527965532473471457054320293197042530981806086157721238452334492376327720226396982772152321785874633083143330787023856107986812554493603020698257424307886676380363396325952427737823809026921909805342824296095655772579650578602242238599189609687492312375321592122834739358807257795774492048344631068022895223151429743928592241333035495623313738709921878333858123972561173383050765585736931484102411356289776031438538252135655426466890260759867871917364366103188202350154687945101002823219444183228623980942901853880921877574807471972099036789476534958844246313227944140015412060086256320385512176973746397606508773096877020602923711687566701244266128624453288999784678552236467966942654303052677704518587669971303745888328705197875215470677595690463077228476031909703625029531545587917008989701619751222076771242245423725228784672075343661960976180639225337395897586494801037872299883772212999326351715194033832246747996786624329939562455887122992588247993253828940345610759209076102172415997979499086081428111402158998323513231442786764991970347991273588384879843625078810200117192140564362772897686347731860522954030547044358829147275843907702542322234210811235365347884045330039359061712575524869927680490610293718783868667460670607502798958497922883401769054964347036851544120997314479782928114562965561348560586273231091495217315155877745566190428704787261627770517882103677599938068982154841429754598096938502722893676140394425928301193760525931344843925779061072950173209857948020391440279314478866348001693353280275143856486029371255194054517560994034501773649925685550715880072919340778049066935149013164523668856053994552900885824674090688556104614269719560149456448720172396347142144 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert11136_11264 : sectionOK 11136 11264 :=
  decodeSound 11136 128 696300792938259778942424907503181456865256345796176585566478166235819220703139136678620016054276888686410694228739542825810083826748001957239890823798004094171134519631246730325099997545501054460451193490662974815264061949089913632211369059294646225079161727628559036634584427949670510383137968468566735621881075448306795584957638083530211058636211122349613162974706277925644808213600256789769545376544081286676843837347908771805478503938182720902021516515107944772977630838039592502634221135069223928254294526617160485902013491320266081545682759229636517508494918231972289256018392338788695031333008945045970595828876399079835314880171373595116920759062687879109356260919484034581850958458169402891417109170862732806457696015356853457020203028051552958739056344742127251112772809082798216479142143456275812446698123340324772680897657786775845773049178590837383179551462667568303386578096046519139085091115199767939125849714982964161339474267095133561891061013855632448770179867091352566963635568673091596638664648470659073609088434131338907339640585730567738358291119581635990611609719659398527805505479365454305827228937124120060099008680748009461947593812233003392307252116864884921715629171332448872245212544809242846500744498874736178788043119610800647132948596453920485650427494376100952153230729699490040092464152061793827644889173390125126094844478188888895101630152627846635417185076856672964179381949310890603254614357839742570875323591024021168133846464181426747889972466583197301789130294924845958677793830476771794419000106960097626572612204696842464177564889717200877577747650698596858184393835140948189739176712599421607802560324773577597402366967594936663905314061485576625986283004898616524048730008093374081496851695340202432969523973939712508119937279097648504783324587053142482952724777223149379798017731510965756877720716186114 (by decide +kernel)

private theorem cert11008_11264 : sectionOK 11008 11264 := joinCert cert11008_11136 cert11136_11264

private theorem cert10752_11264 : sectionOK 10752 11264 := joinCert cert10752_11008 cert11008_11264

private theorem cert10240_11264 : sectionOK 10240 11264 := joinCert cert10240_10752 cert10752_11264

set_option maxRecDepth 8192 in
private theorem cert11264_11392 : sectionOK 11264 11392 :=
  decodeSound 11264 128 7021098067252938677474776824277469239438772087429564326501575548628058191917288971324309834524524319031613466045253998026224861283651075120783423396710444463945665423218319501698959443665161129985241743290279824838802639375425858438763495167210705299197874256614085645530839591954085477493426697359869728169659541326557878090371717761718467243751178960969440764888066041307815079626362724482106153538796011062983171062868998221526069137614280685905595617542464744411150683158993902128080849128620925543274327304768748594323585173575146452589215282200553338040700285199237720063250032035473432004015422896854566470716679555783990989634935308890322905742704885623663246100164249081242769612676126449038841219573259684522945221746543760632403408883890642641735076963100476913336517912077416019061103043112638217967704971866331891738470115658458482017956058175121037319118106515472620758992993849641345164152125855523454025474898231749936779556187920109075395161312034977562779898720726126803320167101810021747457927395962391971381821476002591079537673886987596928124211931563759716818690692903176528193038690497409166001823955635287017065751811442953986319120520080332845079874848024029741808660074433130917794467894498153084190855219829490940957338635122268562921013402361200210681252712749604795127768789813896451054611657316730978411359593773331245188397653229008003889799426698594637679671558057935070911960090069297361555928715021274957836524291241138375708787840490837292115398373801398382227804148743250879266402511811642234226831917081285705580118017721677337030166154840046241069649317204133702055242244824960312400580431423679864853206064518109431196518148587037284276842907837309206926054152145743534951901001453682030740872290797676690040512463120972047941290758011303930119115621051004495146260400395279495701838929399432387798874741284864 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert11392_11520 : sectionOK 11392 11520 :=
  decodeSound 11392 128 9906707837337295894555642558977255643010717590449673559419579091391214306347157703764668092202182012438032952922501469046949050979389542760658729695557746216537378279316941882418596978978820438229099744554324857779086544402338549090936309383394401732255935164393324125420431252303881037405171560826470459433977080341951552636917033967921404250547087882612198689960088021671307363153486724466755809998802388826183628146770163822650165504457709225643069889755006734959018715236018882792515885138107859812568825060001263012715419591529903043382018871802274554118508777498754200913152882093195652282451643151607032387413936507270507863676735783020292622319830654720245565855226811564037194053090195157664902145514548562705711650535266144619986576773857990824465041413890415762680228129389167909728247535915041630379508762878352215600962463946758503318697835609745674044896298132399958331250879564582571599223158252272066370667869415796074299829402792030528942104960943802518341625479500718337907486427531479648754522965646232767446559139978362975408670603337634552101449797651408553480930083734922183973792961338058358420226818017675794612913634581197667616089385846718464254317561243823327703497893890660829959628463167371822492429279820797207731233444704176382515010815127799547144684066518238203887579007580387409489945319417523270438068930412929157739037680945803363978742599942553702364700229740807964042664855693315172967942694507540829586967361760656708176164493833426944390131175727251595887313477934795638462428491073548133018810930612232381539833045366372881823716418046198007532817642497402619326467253045134040370671747983732311476955261548191329808658716971750102520782822169256751349103912931688611532057803201804502418221979548426586472320794608055768335948748469851937030436642079825138777690269435695851154097264011707144411148787402752 (by decide +kernel)

private theorem cert11264_11520 : sectionOK 11264 11520 := joinCert cert11264_11392 cert11392_11520

set_option maxRecDepth 8192 in
private theorem cert11520_11648 : sectionOK 11520 11648 :=
  decodeSound 11520 128 14108636697232078251393551690025173795109010448093646632746701948453838179009471363163199901764510085208029602555106169839027760347266156631623464839813063685220860519334756630584059352733215824424343201682150484119758934362008667270256121645029518524992309900593269912387361742400341518341363332218555774774764985318082210111089738711498909963890119895569643395032970312069870396176080836517583949345640610073282577548402144656333501182022497758672095047762321409607374951115534048698271563161625208341049242453361771153107978587914805318741577443523586634072702990609875954571467207830717131736786597462304762166279101056684380481916815201064369389959056067356334757817606510233376489787254874049610487002925989500571842180789953037241203883213366224250139291531104552793929662921304050392601429266539973926480696407642658901930325886850902827165894074912894011944554066538017882975492191328488815830822627741040150443528938619522177988058274373529118499593617843212210538340244802148702525431277269511555620726720034265409451926364666335217840086828722742017899563040649831647744996274026488441728725023849322421456471686931152306187836762925547079209404344616945115752159823874272424079245371442239179965039138825263777912187580641975765896618410146142330961381807642431265971438245013273456397941986872056593249709263684445914633898800130653334907759077983449932482260429996646688523959613424257956440016738480678370266588616847301795959203936178462220164686232655442998735549652931606634249615621468836336220397375112293000174407066667452941277151955664225362922690081453344779258136388083521861520235547859252222347954410273483391488394830755036584885517236585059905311242351047537439287482055734510784715624169220366733364233835127541390236826622071513779497437179674012327998383407094510937312173216993651358555764530113685497993295003517446 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert11648_11776 : sectionOK 11648 11776 :=
  decodeSound 11648 128 12788689543463433676095988222407244925039109184598598633624494919288070950132531282194173950144604765192213572180315898369031487396499807838057325134027172375898725579379973865864086063024239172630806061609193941622419089405251992478961501856454486283603318697042243879025761704504098530514428318427690333106374887690361963186445640612136308015058227072153172380394383278632748616440222295087990002826924228821552134075117490376077149674179270344869099471897800383925196117886767539700560106764995914452591870632994559761468943379058570602211738152112370784131699619328088664948608812978153015200951837077808669638309293182319608475408867144009750976727408047789099048267624863519445428820663827798146151976067315842968557750101161428171761737711929239678124254875618330540528964584758189111329797465386551496437113633306229708332758425423594801082487762837534750639391001226119715042974898148574308535103890007051508145506607096363399866939574862814945631604773948078032972012690684309680302894869763811397318806077386252444577586171362515226402829106742716147218243487050220492145235155790624373209854735621746860696430300536064153624869684051495400589300805941131155177577168436559851693732149094047784320993725821940537129399371419359076896692172351869216774501299126702337476573576036345913106150901441962957419933339018372810891215812922817846341424354903378023362959642426292866973978536009508556694420633999857237978375771876363677168927919495198200927229891980599004627307151523584475721701248621698145165429403980978011119840564847336718602094673784694431273026178531104671568005163495533316836323019556246737996088044200402563098955765780741619235892216396041403419187366678490344330249668932409908687194900228007894115190481896692094682406817443281354656193103451068631033286658636698145377195112830295322645633603242830380745448030618626 (by decide +kernel)

private theorem cert11520_11776 : sectionOK 11520 11776 := joinCert cert11520_11648 cert11648_11776

private theorem cert11264_11776 : sectionOK 11264 11776 := joinCert cert11264_11520 cert11520_11776

set_option maxRecDepth 8192 in
private theorem cert11776_11904 : sectionOK 11776 11904 :=
  decodeSound 11776 128 157626695212678719875996360852043602867340974989083044899709461804413799495453522978162785637619019701439718962529370140781936791476348122355630482311885627207107764175161887508981621201643215136794692198434786056130952590036301493319967291739842606674440773557701132083530511259539268586730619742762872067476337725780913403299899596230225282073040498685590425248224798106008467839488113469747194722442242676330726521305582707548804194814804006653286385521806559984957440768619407216408391266475697976468504394470476558010354674624085550389751374300855254183204410430694112815978232145567153512612424579102857001998120433572293227106708826491438471627985062015048291335761924887681874958912297834477876103444752357651515955993460373199698460387569845284895836048169794673653887234749206181523125606964145579096630152829623640997992696629519113362748919547079238619726471696030685217452054026451843249205586437019052228688127577081704961038377826337031934980196779432212079917836062238983050917745446211137618071586947972226374125890476356998227376466825896902304749932729491126412521958827320112415272123434199859525107900146087337115371944942204980026087608590609501915569759871418410160221954263556884195140217459726489746153527096617331473822285852624574993361752698395648260285519641969163289358036686152940317670892027191881512179592741946170410601242996099042965989585594732971989834012485135730494946830321817968047061388416228139061536652177675837635133546215209738016508976833730764809774543865652752915106747725341918454207545412247493660418492319041039579595158591621282773762012198809870110023777590848995074488077619680151979831507424627344680250741466618764599722010392528455389473798410321747447776344132414473479840154494281230961328266363123460275745297156306325664005005644206252714790657769705690916179943480679926864230368421635 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert11904_12032 : sectionOK 11904 12032 :=
  decodeSound 11904 128 14370775486556366954505959812756345551813579897960718571086849378013378358883300111390532367834219883465265221245303526055921466741279633141431300646915146303502031361280256048876227702364674364008295072695783917961158126432526648719319403176477101171587501708044321772129851837585592819793795880071620563126384073765885526875012038477340051080818094771494646492515714718944873344767564956999712482857728183127719814035244312999594246451656998179796950228922013181978620741146906865338966397719415569113562817219243045472382737999535874292689227734843628758968785655078868650265802640468336389664666278861001966450901075829211354954696395681568433427199905158015736081404253163748303621385159788868352400942417438127975302153753999744615149490178126517003020705180149899059677290334187979773288636712202550428618842236743340485708218427534941497211308313945170371741186455845321771893552196179424997506407638677794133228935275470859204271969333524225859538750777426517003661382046130210355422804970838610045321473548988516287200349516491217314065260994198518329497644282461007334433571857556875008756459006729520378947551963614058994591912151150590157733453855852825763822145046018883112570416922195642439621778861140949803283422622556239531838302535954196286463694942542891053394929172979948055603409013321247571377273636747072693572408473078684870266836559960827387290154122302316331454515455154919146841675348518009510003862972951806558520502086773867763923454706859702301391170943500166305959668009443680808378021418426608710533745347550001052409996848361952782620941563677160697548578948707912141078382570500656762178444000181118446551300401507648061507128583293091758191972306812488041121177409010369608432530292260287233994252211383950590778223085469281277133335960707312004733730759499479088167621251540017884885671193940954031226194838831618 (by decide +kernel)

private theorem cert11776_12032 : sectionOK 11776 12032 := joinCert cert11776_11904 cert11904_12032

set_option maxRecDepth 8192 in
private theorem cert12032_12160 : sectionOK 12032 12160 :=
  decodeSound 12032 128 13848050819847767522943527726069502149199513794484362530081621810388901976072255502524428130083243674999947755071367971304320365149977274631158525056932240032512782543168192726127522394041545789500390280173343647009172076497699770533725087347058528838234838197898432755104404241367900452051377913940079897198840230076667253401481934107457184500188735476897032410942162993878571518184848175144929751194235858096782858324096997046906714425274910650445631312792346170806814451111346706175606295689696886164628581505678611072859651143826736821567021133286064007838840833013210437422452707290864054699030710521568212603237797113845893832547884007106227931520801978023337233581541211219476315895780317452688804857338886166837430429048568565369448653735151453198627425474349646535821214967120094616504525537444825000002325997845447287427434492988367377810901036888555897169171474106506279450488419562486553883363167284851053443866332330497504652289847953352704930663685452164462193230850936794653643132896835451232330544496910221116627388817949789770126779231543083419761254612000050378056809117898828197037247568411503107906034372722400141831499176494118788697833204208948093636034721632042127164276280684057469502555895159494960437031987592962097510664340917133347257596370234716665092274828276724582832560464765294612191340480878480745227884814372288151815646743127573209651455148754284787071342156232095180657783340114389975013164404806567743282037685681062749611863777639660454024986657407827886354682877647412162851801443637474605594163833619354661228820148359322960065131709283442420684817659391509763363708541220878404803917096960856011262420228906605992962105998002108233110117093411674433256717937214610633956476553320260736925521192311790856098258937249833147337225810257528017614496766118567945232062259836526551988293535510762064793744587244546 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert12160_12288 : sectionOK 12160 12288 :=
  decodeSound 12160 128 6231599656235438136516710288903900873901339285746949262053529727801979195901414966672168350866307421396390395476293937992905970808183618867980591016452221790989787474774614920385707376973617558381993035625760901705856491120537781031628820368157224676598378997187392406734584674765752073422133672399455718562819743839063265741712102941134863913166788724355763031340380664230942130606527481068224499119159849357165486634267757458640455295182438584823422984604932065470596419970114360383051884964057598251517600936773461860361165498597140778690551205935288939957970173474739120889261842541020512302626872576039901107680353177893767987306317977411053932178846022740283093017032418725527394148590104405268633734061584566587249111900530710903696059267801658990900555710445118003268143332873853117087074962376702825933112197576693346731206676441547295319149023187427195389296598460410257198996667397780843912432013103405924535639904060149328513752107757797058691376817373178519522040134653464299740814679251662589900097126764997532386628424364755955863207725481330315151123755082984194734646830538491734485754360816037642971932517120658561989740439145384928409747680776048080348969754738630232034937223595341728715783740410522917504462809624334879518067738144569889100750807952368600783557544694483605254568080759062979934358216718941598003093527854603543550482672349820481122661559496829812367076072658220016432536561148061887941832529286563136639132294062466942405268754115480398978017626749467159319324533153795690812927462112233946924443193288263969404688721363661474534196542686488234922038878574480377459259994202556054865061216870668894674902596401799307744009387831114185581180507142308532928116460208570467835194175359978970015360199843865792650567501326477546958070319090263825882795434426493043851371478060024844067018330870580362114609414276098 (by decide +kernel)

private theorem cert12032_12288 : sectionOK 12032 12288 := joinCert cert12032_12160 cert12160_12288

private theorem cert11776_12288 : sectionOK 11776 12288 := joinCert cert11776_12032 cert12032_12288

private theorem cert11264_12288 : sectionOK 11264 12288 := joinCert cert11264_11776 cert11776_12288

private theorem cert10240_12288 : sectionOK 10240 12288 := joinCert cert10240_11264 cert11264_12288

private theorem cert8192_12288 : sectionOK 8192 12288 := joinCert cert8192_10240 cert10240_12288

set_option maxRecDepth 8192 in
private theorem cert12288_12416 : sectionOK 12288 12416 :=
  decodeSound 12288 128 1464208378478536631531378646311527675682743405186733367791219241083189740333716492491126028129020760327737646249091901780379386609060226658107686606611045500434826893627232685358213697710261793380650946438557885869268893145088825018060457507084946621540674310758099676908872759254020632641990745720347908824394981325352810305013246984038746242312520816038633897828742032705908712829660065118967791834827293361937683760852559733329387818814026836042764681939873683924119718818185498054504812772419747615725151107582906427798130482172401248884068058168958178377570416064789610821635635375303229092558920195454889832720238637818117740739563660488375667472816095768778184933782503714101493532798267962104380454883715015813401887624665889855742558480861855208525297209555263400790759999071352920897034743886677532984788553750618094324794951336306825899701948937257614583994976196994155957196087521283950937690737824157176097541559318500879106651298871580110955691904789108094388670205914108676181682969816013591806894876949182257720823750963256129511700222759251151868809758511740442944543976704021388731824837057226170316227320221414333865537538022986255231120495580288984148722448646086761189566626200584563389803526858192523866037369139521634316104476367656776964931201348774863628662168355887662772512710996462079146778424373523473478530377711409933510529255819584778149582112050206884367898564944636593661782142953525838997752276195616155105804805040456983771485981928917198763319237039156711702465147734646023370866657266343414669017881748208515547343554845181442684552017858222633248344947915348210990843281773675094709905084838890669232067843366892908335121934815965171753002077893549390378211993237729545194733278105563484536231723605791530377895212319396250762266979970767505760835320150475798195397871175626222817553421583257368446311243726848 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert12416_12544 : sectionOK 12416 12544 :=
  decodeSound 12416 128 10181183226254956625778274283569611252224624657634662250160278555342778796080964700808324913962832498035943094649472523776617891767093679061140906256486277632086120536406692351961346151623000331146600997748358422322303594310246281328661648293666791526850037190170537315630421772449429215719305739791402618313079434565783417114856274478700727207148035330223776169576147797588263998322020519713968586051424254654647866993138304127738946966951469068476721511530613511713093439254270088116451500181922388890807796755480732581930165069158801506921529682817193101435598581447572896403600571084088153491130912744384503658361189841347307896053452557310506298916044055938599525541138258381977664256387254513996280397155423930973077870299068231061565690008466861512198877490847370994377052402459785879604627720176654474805227780188858079077078585943167547331763318829142867168913397713132110707077555635756316685587749659894771890121081031561185812770093502224263088104788103887086332610775692654608251492722405219019418004525132815929065898649685725412007533455934846190240032677071794435696165591503353929802432406035041550943955320192134106463242402103992939975135504452449507218878087938580613138219670933174221062070063278589477239750554497964255780774074080155338743917062475269372965264609463304284274384097625567208496617288879961139351394131821339220167892092460162982033621280853110859271484416325740679688909422008340917243475752509152827425208171929732857275654219464638349350290607956807682048071011686943860987613500311595852173059083865709179874374750847691975497657387448480938782064455760427985481821676211815582573371671577440651201890846276442235657414701313281105158581119324203206212257111235082312349797275486732035789881583123734279078002590475380778761165592679554608887202090752013240048414314417781012797867545193348434499142011594752 (by decide +kernel)

private theorem cert12288_12544 : sectionOK 12288 12544 := joinCert cert12288_12416 cert12416_12544

set_option maxRecDepth 8192 in
private theorem cert12544_12672 : sectionOK 12544 12672 :=
  decodeSound 12544 128 12273167043722612636779627958784250254356501163360789154749795208620549559653423486627641176234677694661492750764417565256498356957397152631743382022605138960762671039000290844597188122382478432098301359404988517436947587621283391512616535974559798947775648709700145539700354547845410554930678691535395525463828045535024916083516233565455501722100700815006022747963202773597012376101917494031096105297659271777967092582557695027405704837374032698123828255288489794097611687176610598704416680690251503310085757035414640804928158240893938709266907209047182240617636504846477329068695804801014109514239775273441443125536000127775737842375873231635936552013989674684836927637940675909709159734655290821137328902615538323417039772355382783234743985138811362638431204536351287176689627476283146955825240788896614200150611359718666321896267079561033162593150440612770119949030492014567498428763979701106555655864852243715222050917385573763326290018136783612929556889762089256706051344278355007416496180047967229128596068340523346193542202585504540203860267551577695059656352335661823052845666263956944827922407268708104665462750043577266767103934191343108717275930566199313742826844208019687680421101734468246529712167543531974590063480021472539515860856628884297433911482817731507039675820546002139418192976741915762186084681676612238432315440737405646006008041718236683092479794007644278612500105908772205638354780537650140440626690199275294716279044623413215081212515107090668754473040844943961912885753353341766926933276348461034925439108907473329379401032080704682603383481113497292950808098938110866928222850329073479706156784299258804761211193701679467962438016013597771936975221719827217220644277782298288317638386834598764480859586073083325269924632222618474674744119035631698071882174673204735789373514763936772583447437315247849238758989438648320 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert12672_12800 : sectionOK 12672 12800 :=
  decodeSound 12672 128 14507898205655108920279123685523035145981093152329644499367376808996871763147592879567690568022985814088776043727681503565030710427257273369506502203856274963688537434659855111553418440862569115733015195518448242156552885502330086322580174998438769706443817816380775178329010176817362604168040121313274771291965216250503505737077804599556660669719377551996784149072598502441919947688563661001163047343811143516025777931782092635090136717067839808185415808904961028217148647009104314541246508793041320121696338385094264433507439758944805268530389242555656017621699195015216007102709692157207075665426510264672382372438746879470432044038343553787226752827251880618126184467184001565003556606150494884078731104693908444451676668472797107769032232630435830245741149366494488339568352782526003489225907519738008823975424624585182962852796061234975006048453489291249281331162023890457239819224868983302383069856281287706616152035244752503419853007038595495285179807656289052099106652032794933139315648006688824395920131678911854597058850902828005121258668883417809772380427018144183575451670221473547022337198474235937745730816042645794642043060811289507249138189141936143467185283086622774694259011957353646961536305572499220084633624941828182400436229938745832250565452135409707808755705894550933031516580373708481986936290445686788211894833992259459833464365851221108249036596540001065488293274901719567613293038023347059455310827221193895775093742150653852327673215301213062630177096129981185985325306605621518454420329900909729530352065368907713345584617526715623602938838540287375341007637595423153359201232707012969800261099877507165510951739744417584597695763302081291076971790637354584050977433219706512674106147175025571545096927283339050672909306651294039222493673809481578789609119886366982000569370985423746309977679586565890320195659878107136 (by decide +kernel)

private theorem cert12544_12800 : sectionOK 12544 12800 := joinCert cert12544_12672 cert12672_12800

private theorem cert12288_12800 : sectionOK 12288 12800 := joinCert cert12288_12544 cert12544_12800

set_option maxRecDepth 8192 in
private theorem cert12800_12928 : sectionOK 12800 12928 :=
  decodeSound 12800 128 9901051274282586653272998436063754080207533363583851298719561708415082204532864076572703069030717664880410401711782473052247241490065240842780670876347129830035913832521674609503962740193001223030893743095605331569227928246705835012066084421690176986190754261247127275777866992034721501549882607198897011389812974982647219522742795655144306334930609529002785564183994103009713946886731586773023379308618960001084715331756715264165466872007387942021037192514254932592148842699819259505169986573955511627550633343501940534206541603623870243811889339550342328726858469060277071678068970448191373898751578380674544935050252344071011099123269760712815843068899028110023047643644453381761901434303743589431074756884058389927512995909741263437027790934167912037285097161094193229493655359317012396936811544370414957053299158329083007748037700440702433947999922610517388947977534715576154768874749589468759180607759004071828225162813022971862696856068551999355209219444764804457753624009910321760434628228888102438039562049035431269021390723366650100909620198144416370089120325496048392746940640389618527660824271757284131884017820193197664734227443624443963449959881332039245481751108590434485640781021038399279644403174814313883513296030816940997086686147647733403531283696884063391552610213882374824023091804690945905907633247374549808816702876462055842520920194848909488928232666308634802721575974143634709073137693145524556549096552218544739517810553860308224328803302979998144765966963258508434653089985182504902894993048960645823435032146420773488452487170526312007684578649925949644046228124352761236637167135276192598378904339762704920876865702756810471787519634919276831914465508386303357806217499064657008304548076208415338212291606042018787635747898783462104962109311372484976472336279085906840284426617022413469238256754072131966994960426749952 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert12928_13056 : sectionOK 12928 13056 :=
  decodeSound 12928 128 10704446131861340935312192234873253466398638521821218905142672961804939794997671626888657582631422241509538753369309271813316963061865079182678282812695056342649578424991192058207011243348183517700004327652646096995251004979156618587393723122315806367154271512536179772895988808491654327249972389120096516672058859311268953441859185142263602759645615775618925778517040969657709581376280788414925883370099626228566318136806613559284971168057437364893362902815413206553175616127399869192592007903558244146387781099831701043101375033533589581928260782829627071097043244620170762331152399829620964662652467727090244679087029551741730126334885475131875858883339265019901148215454374231445292517498659164226526232355010416147913106213503842136210885601628149329102832528912989285033116348549908198401709286650791928761540217194127984267741990076935318571380061219957694127295062716338367134327800362273906485358413235858391673482751847912667696269496779748992275366427992431400206076212665020686396627238366875468059369039067112068755561604236761261632387124037359410991662843226378128595024208870893187373803982464007704203263772922808567677276419268110442764628992900027340578466044817289824956530947120105663883133406714201442109141814969593976140424457775637145182335315053004733297612686381574522930650217290630195834139178042155673101058120546067608297406297868944293823041584960325581515828323867120608598964409263596874166330193661355676170127289083250077339134554289982375298971274606659774436066771005191198350698141462706310906721154384198475758048841286904196009820113844559104101815422031692012552751041797410068020395955261019793842173811251688916725576219060825707300827971881176771673272690382707771846633070662944886011460510297845789563532693513662552224887637381061963694128550860580076110410174935280503249154075986060632919872702651394 (by decide +kernel)

private theorem cert12800_13056 : sectionOK 12800 13056 := joinCert cert12800_12928 cert12928_13056

set_option maxRecDepth 8192 in
private theorem cert13056_13184 : sectionOK 13056 13184 :=
  decodeSound 13056 128 12022849501792432600920704823395229365749395483320647674916820332066322922339494407855315363753519710784016789389304674095902755901359841645888193997753574282599734819149475483055569010281708992660420637092740716541359424275030593055129637563096778521435862391509786310468565752996102513635599637454834157692939484525707546943479559439085894808108747508136846868333474175116504800911307895041571413514332905044791744888117447928442885714572551231199390799961756211590513854623728763102767996222715241204634212016356869709743463910019391517424330561497656792145398494899415831331884488618117036405657015725349586206899555314538906676989993553200181473357185035975041499512972030435833381914168671058188115835340389802778471959019073234071971759898370158269510348257517306819484821676400195398481205216342734093781528156410018304135884415566417619008093841059493147902910096389276667298392159007219339499062127498889566258608099549332714714121913806867920049073150202766666924734585610690619873145443287681312935333876422910764056189865580942228565655001997768247226074092161900658174537107410297166858951711685390272261075835688740789625241998097162877520255436381473842775356746091954168875887030595826848223915989657913153193803216061957967277926262930980871580377691659706493150555822835116360732668747696901658024916708330721382493990879578677685930589748539653764044083331895716579566610661345025410318020169567839676250334316456768652472205651029090318180163874116112389781157693392639755406481623684966625393084292685194725955628739590633692747492725943553396868783638090479500501661044577927009877522934462234412437899501896486167615571802086493194848244471286614082518554376271686502295594236883142340756284877342111290514532648547448807383980942482786629637595913557928955713379460923755927809525176731163516959260630818907749296872017104896 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert13184_13312 : sectionOK 13184 13312 :=
  decodeSound 13184 128 14122534522511219462174489487755652691325134772406449972637100630705710737415886432649508615253440740722640254878580269056068759302096283492697897048594694489406888073763738120729116959599832913952225435994324385388259693168582831263820204248225755593963630796108688176455951197351672164399528153917027498267048958946703333480804221560576650223510173112212899297055686005802681449855097923316703861357371369803432446636734892062924028877689144840124070482742372335566506912438913402151249445680179545812569557532877183096002242154048376142199588220270658959727572323980910981021186148113840598272922282213001163025468209541714066363707411679968424743691242229070731188640142597965453950468941309640158956136188833473006557604873559777507987626271339725497621126706727418271177157715090060817463648713869807752583959437828598268356920999794565005156603836722160334762494301027111678979780279171851210297553564217694682747222106405112522925252359315084197917980974294735221946721829785518816184310614338188858108424808692082309737514472682399770783025916875977088759374385553758582911715603601080725721344494548599335063958806364742507460189809438390712345619377150297062202298215781545256617291804608794080893767889294407078771188170380828266775988544722527340614369750748124213105059396936296032590322868547665262358388746722077959924057166611458012254657068046236141574856729038235759054488700528571861291591633820027129536917269876238221552298767215817170307374761815103177491315399896777943558656313689714839738238181269906998347372642227788402149862225551603724684905139344214173077253119681207481906720894249435784290682091091626487075387967911548038231688429502571754189179523331658694697817566341132749492924671921070827585220044660339179895527391058234163538768493076469406097240238747161698780002480658199618660925217108438839487396949542151 (by decide +kernel)

private theorem cert13056_13312 : sectionOK 13056 13312 := joinCert cert13056_13184 cert13184_13312

private theorem cert12800_13312 : sectionOK 12800 13312 := joinCert cert12800_13056 cert13056_13312

private theorem cert12288_13312 : sectionOK 12288 13312 := joinCert cert12288_12800 cert12800_13312

set_option maxRecDepth 8192 in
private theorem cert13312_13440 : sectionOK 13312 13440 :=
  decodeSound 13312 128 11493952779206754556502987582523934414804072838979484823981233291995363272122209860008914325986478622315877850386931613994357369159135256168644204464259904265747241776271179498784195017787369070718024081519539944012758415739662167664528166348574255880308881150061641216344178228694909892000230614981828375735221614468320682675725474402029931092510503656281693738640782888639598685207184280922511044990846368429297752600338357633664244392931047665490778418301610893876394905796144919533930164503800150400626790952127017296957641489162805583803449758229418967667742981192634126590555937370321401278385544021563984353051817809588282946545643249887004229029050689048258200897284472834506062913620962763728496014015058419083553131045518850392335022618177335049637692851103052725082891950858327835934714716775604248784474337989268160237840648561117293674274792692329007660894966311683808513071069249055561306305964938267103370846462430871541320859201253829366376585950839278563685251942758590790699468880250582372318448746962294227736573039062092686899148013817257347655727835900811485678992481253046607061255526640654264425542182369195654035864650776095151565316019630243966198847210518961629149411492228758412419968339408850790023428329935281036081472452389767799349798127840111814461292075310690349261580719548502726207081895138876889434334595473359999381616893470896877061707214893325934810349335306584477476247886199162322688805236278380187199396604117911458946567568617175320726321317968137887327975460131672364144212872662537369235813331354157829954929836945200747901955085034292765126318748620801217674749071380145631711616082598909605460715699963078441965015282326369690915635550084633774180052595818183014677266825589640561327343483852700236758090125187599535423569984033634976587259137883510781200960672640109027181658225287245698528027105962498 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert13440_13568 : sectionOK 13440 13568 :=
  decodeSound 13440 128 8043942558819166178619765494712614066690782596791447074337185072923063596025798046843888411946977597097434598869436647563263163624011866325286480940099391099538422324815399055256896321296761993579560693185521341408717754921656520104823031180925782921785226027063484188340368493100564479692611397329527553847263280753084704040725114721743807381887265113579279331371797585639662427237364937383138342650362432059884076715971999473145658276891493736858526795351902089267312183156550149158917502452517631590780702324578376480092100333870690239164318500618590508687757460944966730772365116003652867434294228954339844228927920683056554480577997210399128879441705616103559518917139119445817299400812783850188017934097485494180032265352279394566678930383299999934332462862368401427949471422703437769952304675310915543871095741070924709694310640811481002227212415314920262817647431169724946394921864682195731035166100987386798912309527179173505188474881071182968992774465497839802920188053898798772477379518604887899009361595587777371593403834756765553278446533828881269489822336527903483156426936060392315345535237826904877223252461091875308171242758974022242662536266414224521823109734442436920102016976064969932543439329301767819291220948423009834995032381697469137763189277443591326766727885293697680415439744400332337328731586175395150208665625249233460380183904762780525964994241784458620936561628123823682246403080472082736694484572869783215232089093190261444666968155579961284910023593520138426409252702333116016947258641139036733593928318302964978768177186788093099643409581927236565130746429607684798427410304215153037141685430499412257792606886584265739343504186131132126323955604191476222493499120285029855375925452646961221269607358925321974542296517564119696368073221172461082069400162431503926969811072350702194278632437082683342505229666371595 (by decide +kernel)

private theorem cert13312_13568 : sectionOK 13312 13568 := joinCert cert13312_13440 cert13440_13568

set_option maxRecDepth 8192 in
private theorem cert13568_13696 : sectionOK 13568 13696 :=
  decodeSound 13568 128 14908950764596408911252499461397105811512364160550059232002949584009799261871926765262939563543010829103130013698008430223483740781720388026482017688378692294565787277411768432764102834418523576415859678606196752851854732266841993079820478456851068752984714826937445009695635586173407122724315414734805311194381088455666013275700565089390094075971447676860452120554135543078235074933349310688780889652089969680561042516266250504608810868303905199129981265163333603611818270989025334424577436150250005899521709677540370530370947395804564110607573039838283979764506678748224959558130733342509395309668771959462355764145344593183762868638309585829307924061004443828802757374886134874464709091806204691785802779300281178435852250074175392180298360164415070675415634504074100967685756123745398704286412190172963330131499060828052625866277995212024193471245650615850084181997071142185112758581993091539443657810631111196360810145939125332477665935213688168593411070791691227373630022686665310496929952069079169170576152730677893847517083383206048933530885940805276850256597131944392149731925618381838052063402980867199564019178638080584271864113302681773216049148082221651782723082459169489088772750253866221770071891736788028415662325340362751004422263466753916483182330619628969071115606183791431743460051950815156577496192889784612772195917430778007181188483558407728763321630258456609856215613079540048322241780961125777161564694764735920900989903017865984298050676491964833167915772546892404752992188269091088838665348393556814110167730738264045757904841659320194555432872162787991737306230497947714763282002962385367969765010964231091566751254168155770918138380563962439214132686920603996271398522570481130081325062559569437240262512027938028278894358620503675698678796590974883831258227801310419444333247982194693465972414529825834496021509673196034 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert13696_13824 : sectionOK 13696 13824 :=
  decodeSound 13696 128 13064217865646964114016970191235207582837631224315314898190391968303942642773517419249908686159948806541897403195532812430248413461297915290113518666820224644490775468291293991696973926694034220569194344464404413392782427730641123698578561363760920266273469375929665248044488026755368025004556231282725331070282518572483124840366208506423007908011645856084319481730292041057756120869409194321226330085166177853210947407125267271613504362793427897236030065064538048250929453547488993855534510782675392184911627074954350738734475430902095220003648244558339730292220286422425936690375540791970844204760488416805062955618397191302263987424143715022182906355012583466134696126022488431361133230402799661225503799033216523628909662377312598700903411650592742994169454394926231764637787186245484118617427782914721071573957393761236978030375143050861386558381072979344696891385386339302733238645452522576520145308918834465109307954422781212146000880179686301913194479543282839406642600671459548120258818977939499862449223542768099563661833727016028734327596393785142922190679270765766712854348142594992195968651114159449642817090942227539668953275324720455505547700832996755325443035275593951468488909515334666905922768617001386320543097223448922381268030529655433307388915823512508119757376034041332626160579548329730452157900729289910981406708379498388587273669992691727562733539255042821366945536670425218927654902968166584750781154360202124509540269865140001917308321417574031703355381872874656022335436861560497746732221234237263609611372621087457210423402560300322267319408871161638060118768572685649033075821560781843832356149732980028463163617967126724638417399071013046195124297361812592983337193718917106143823230071254955003551848839379956148301428624215917282644235455571523762018801699552643447708151282898765488362507911891143234769628716603392 (by decide +kernel)

private theorem cert13568_13824 : sectionOK 13568 13824 := joinCert cert13568_13696 cert13696_13824

private theorem cert13312_13824 : sectionOK 13312 13824 := joinCert cert13312_13568 cert13568_13824

set_option maxRecDepth 8192 in
private theorem cert13824_13952 : sectionOK 13824 13952 :=
  decodeSound 13824 128 3073059723116907571434612436189753157431814263183430472689736111162704002976686680057168666351253341579880689842107060153170876809212067380523260355540240215268118427785760037094075972199654138642118139691753055552908319719571747390958756353375350373558455155794527921891471624569155732143242596339863059410088001268485200569018265775047947116647895899710440568487463506079109795725904198795980332229212332085392220073564615607779468493751179119320100412490862756624605596328954239291690943080663743545014356287096850380104958514353949435989720404470574756244896095186020053334229369848338079035551114348237547942713774940922864810203586786411820292226178168847495959536362001148780767193740321996224714278818655186436565873148604320206260227463318636286543698078715432758170699626031491239286039548075152117348402259715702964197348045789530361272910403659316328680440727331008714844525648877354806739326717737287901074079458743717231359435065902275785100169702829853942914311638019599275357971701719787165248927605929025446559771777621479591207812986745591192929085548614707662909697688631500701001993448279801411166692191890564696396159527063714215327735272059019488708710733102559159993571619224083098960703464954306878493951287247814625329546728000111024015446820402897515049948853987196592943344345407406951125411060887034085182744136134324079350843061394821651099452869780793594578947746795345984294237224685534671158450241706101038419650840726857254595737518585584674308834049210996076576974429526429119288155051115656536524914422281342001806403860839941208575668741778149872473731221685963553755208887893607105812219897989767267306976180945667030852569268847302104473223892339433793243756978850774503838201987116046597466947943850345242515573372781840637911226337396835689318940873668434680926121054866197203530050751778193338212324101599232 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert13952_14080 : sectionOK 13952 14080 :=
  decodeSound 13952 128 15162865342956679321544867906441000636621038942893130068513636856049279453339029388273486503203120201767000280156277584352867620062476697005108535149242307743284550903535443588262895957989319418169481106939147943505882458256751623696826015084542143003644901170592516222208336334993881402988498131289034148498708049475809480399018314684780384051679718163460904385693627406208424212716158535807270098274605352464695517352132809558946590717565951212214287737330943443046981070610489201016463332700470318770223045765150607571128309479206111250702513337163383414149774129067886027436390224188161783808572897439525151039871170608629604391549782113877789651618043542483435330931563905380260075731042485283667645696056149659343041197567139745844391375203397283332729668498591302244736841484772950563268398304543885030382670611363876058550422758109665973277603344600280837906188515540835240689167835969677658315619377096571487140896770493058086975452596007502207285099743990124259761637354483998877135534480307076824256414457611647780478401109629464778736130617780185736360590208487488451065083462738221925768989026496981659238613564777019726767275774156343943483626198161487205514010390988506931844222166250923221273897322985198508864892667051184538435863195233403565091177975574941459807646008936336349759441153188662142575832946794438844878172830034564788283295644797294582376760130180077841183741259807411455564556805758034668978614483916406682640805095252251535383215816001668183530817377799276552760440737262338821791827595527540282338190115014606617031233333045131074476412216682068375452472361875316499156682002783665096347800023358446757400585498077145754012903874509020138331798905580559496514388208031168661023961079187298319692815903722854398444418194891531465778360270252521968084532662533815400027113045247795591123406256642109663985527533470210 (by decide +kernel)

private theorem cert13824_14080 : sectionOK 13824 14080 := joinCert cert13824_13952 cert13952_14080

set_option maxRecDepth 8192 in
private theorem cert14080_14208 : sectionOK 14080 14208 :=
  decodeSound 14080 128 14909988498202588310572117789431456946221592656455509256939140812866107154451531394392493133857120537147549420771794387068015523552182824887559322315485029810466024625139029216952133919900766299140831534339651138263088889280139385678620708529667188750988413821477800429299400143068902297880348503477140108026424140648506630691616302807208258105194243527561923323632421314147774811338263649486119258324048893225056274247349759658606060670204877981431362440206351627747764499619316070813334084005523608753646307018287263967309555886481298781570766411302223412376811255462433990203137786608600119352038215639440441522681173153548377289927650521557155185098492746298591448028051259194498639169182691828336426199426840118497070356732890081859636662766472081820615440962161902538554980422486982054993400191777153570512793371303858869735725725092497079484151054596382068676706993670947455382715900859895303707740015803021920221829626108178025751776982941540550847097902380287733944079849077782214863890910909002586727776397741192237430036324431211113282161672700630619117488840800459023233773417138512094306734445986153815363853633658352432296096596773133998698768421232411098975611513015597498117969915293408140923160663769384179765826297068559730668711253258386756952515790926704984038421025408699384237559283161117131840370298312942160067473460297934308579581914480794174435424019765976038345549113391207411724877970666317848143394386697781541950950687277365970036876702841921176583586143293134234990367556811174084211622337802485346354612107163348610184486976307403541290684210641586586464197144934364238574250934115451552932981284683684556132955593768584223136894245143546540914257145385346106818156370391868779951259599198933835251382201618606011050411917245986831120114506876304325248001474408297035956636176172872877487603995103744422195023193973763 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert14208_14336 : sectionOK 14208 14336 :=
  decodeSound 14208 128 8834993898659431025279937591488254580980045057545277135087284750495711373703206288047404332973109263318943712111691212442069980912922117647067464978372082217790657103976820759640966978369810397018246383873172996581730050653171627218232093938188852674946244048458031718599190573540921882643533350752662908858138184001713132255649700615222732744252231797898128916603458611714773357211713483638819867976656710522577522690924686751815306025969669556407749483247804311721918980317647442648358369485395742159920803588044433916304772705268919713322220743367320158890907398719882566056324463878791618959940068986168303887985850350478798859778895360132833697334580073978115214701854299319826789069818057400174468351877252030661919282457327320562624967678398967054830020171792238254384654127359954419329697047992496690137392287344286635931909779126845024819406290938668076574103992227123762426305175573698494150589799475525598825486857165071447386276525078912565650132669504504988826035396474866336171195442926770540571909475975209217999597319986089692565773878264296255285788077177083529289572392760072641027928051703024303839385224541964295959698513101646761442463969269036857551450645628309318950178536213475440937334748597675605294068953181805375722430708378043114233826399368705090416567119578064317116312858958230083376368062732069857121219580385349697890902147001892686276844957522960121100225311180200657918778586912302287240391324528240872892138783567591821826493625970470610076105086888990171022325368522854176322564341124070914951631247833315474486545340888646197652571154673411974384783462226886515358734699136104501046511016514166204679852429232979293418135854918646236711751909376912216784811429589481736516097489068715577579422153117023170965550711419802015909674158992276915770557202017498056556555649313587790852471622810862227549484618220038 (by decide +kernel)

private theorem cert14080_14336 : sectionOK 14080 14336 := joinCert cert14080_14208 cert14208_14336

private theorem cert13824_14336 : sectionOK 13824 14336 := joinCert cert13824_14080 cert14080_14336

private theorem cert13312_14336 : sectionOK 13312 14336 := joinCert cert13312_13824 cert13824_14336

private theorem cert12288_14336 : sectionOK 12288 14336 := joinCert cert12288_13312 cert13312_14336

set_option maxRecDepth 8192 in
private theorem cert14336_14464 : sectionOK 14336 14464 :=
  decodeSound 14336 128 14122035593760835356913559932392911275022629759830427728221054009684174551825457665990087687463032570468208586290227766235420545781745299125673691907922677387549448480812389610552786125469970029662364437023602257115192335289682443418561090195264649064288483673385467625195126910659923634667266299228959523592790031088923239363007370707600183493829484838396845254197177127871273982902434700908470083886666690175392565873374950494800021777247892238544113043157576359060554866587312124793733060938707067597474716165513556942579543462883508566911629144342651565190884964133587128004837601769148867956047215702551401656398082443076660130715126146790100411762633199751528987193339320002346078488594377236024864884772783549553773021464793488139853199840965681614051443785352150763501484861171081277100309991285699033237726435983865319926892360636625040110406023679358019622951721483767249163488316822490581590597327222305444524535793087683424281232056653810291246736582840201441194542574781016025198298116672610628328358629632204420154966202714759066087104628396319922216550101848860100006045413610036063689761822502417089570932553991868265072780428905113080683947474051599484820837931006629411479802995877464114205925726708831947377623764174581504484394988268200090671625148601251724981496016125842140341121674761042594537403471833694422111923504527875122170753229907893522064578150928018758845188177955162374458983121434836560234747009481041623167507978557625328414336811966570922207433379531477905751174458436215333588231713222998570485562852389826242016659591014127203694264207431752426647822669099000631244221213902736695918151687726961433115890137283601541001044021471227673967095250465483817631481179747467412067618605237747161325775144016962320292437524947471034896102588873444901879348768559772517303870360496074645404748188131840931875252066461702 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert14464_14592 : sectionOK 14464 14592 :=
  decodeSound 14464 128 10973272440538486275178922850778593240573736443239185796185668314693763107543325549137566545479757977433228852749602427003300135542294925133533164058488712887442280397928275859910866070336687909514454123018671123176124991715498654527792781229237718873354356512847675119537528672496424284865990117499103369611748769022287818520988126122100249644207890087998268153680140798001378589616157021834138307535532781695509604836586178389690468664964311671747208692488657020094411947209498083009388792410894625326784971176970989537056568475861314033496241552089020488050695357438402735182062389560173969702430358192433334214693015906963584504121999627012935099961916853640355244969740744802068121594426357598930043850078443578120936264743015531572198536395580405034657450337077547406475103535007119235034361238924639265961189527809623625074842577680252115896312370262507425592500384625827058007658823538464985095489438403207671120293998940793124812068536032616786573692100082294327174483939488709424110335008013302783379594117262690552083086858418447108590790663921838309791674063942398808921643716736788375267749379121657073362918048344230463862629323398840586680403541792754754332461060060595533043751939296962298458724392068338398655518188827830717627632989185010942517112194675883994823179716252254111554693645957331750046514514206911169766221864431154342674229498374281828601077213193460213410042847213125373465298340928317481562091324718406580779362911652565027892370300916829127371990814031339537619079604832467950500302907354050187811717050883461115082821826855770935761511285948974554015392134162106668993245422233905175848542501081537859430594471444620707033340321443645910705132843640001431245332108756393808930820020628501880284424313903927574982743092123214305363286580220897443493939005413263678590150042110929979081874195688878902108392439957504 (by decide +kernel)

private theorem cert14336_14592 : sectionOK 14336 14592 := joinCert cert14336_14464 cert14464_14592

set_option maxRecDepth 8192 in
private theorem cert14592_14720 : sectionOK 14592 14720 :=
  decodeSound 14592 128 7815762568384078002062352884925019190052667502855807755836275086975427381994726709686629739076197061988902074667468944504511068736255350561395790755243164281174509817927609393305592073882113293962737037462574976950934512229496215198343638887382252189143061944010768029983335553518923499199253172937723777178586405695695502891196326179780700367028463404950267122079856182946835774507820872039510291211560356098900469042178426178232169941752877048253291534375747983329159350772054804419338027624301106864697467174928831113189621544624139865001689218973255605836988828057051146072696258188961681100650589303470080936142681634291504136378760876135541570424118114604721688379456567117189258713965190057474204453266292404793399827624003720244178785853339287821994699659387803627771955806263999523286033455640010348506657598774755726539330817993014619860278156746988468833857468547561520453744089846831700646285592727813080935304425597279014097094316957522279783203142961674586573858765006319381240501964601465958387795823270564187363857144916609878694817503831448662649987913375692329242723464132633232521483263085190233086450086376155028792163408778592664520419390590790190419524786857115174913699290742760412948092155062383314524053914034144686080996491023652170906791250566910769542283442218150408844258146029526548582506030433792178252755438096604004005095951220555899220508459051190827323616822834211460847882095909648664666025687620522020010483771962314021383727295466323466438651555165979361302485504240541676882425219066623433273055417991671572133808098490092516803365121091830256372763036587178675344557316522424515543497953466241714735399644616587503175609025556576624676350399784639570186685163188721595561183560616551137575162579542624775023705591862708658126464137662871641706917296857616541375775040302703448026132964686073751095455343714304 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert14720_14848 : sectionOK 14720 14848 :=
  decodeSound 14720 128 14390338377359215159606254626182448084879251134777243874087293316797799593671280947125613641805158308196245332602797748230475070382437239879742835138075149011386896483892445509754445220130841065931449974543850262500610978016918112495862807025280122334742148450862737770315613963673332251984917590128358321088430090833045080679034041728090952374859892930993255861538169177795209014931858834002177222593323072711591032693114487251079422230684081182703060692546533237139128329201340158218551682599522850385946320253964571234404277069986676719994371247220131058989554587202985456625050048078305125274282236212467077750697637022634829195449592668111564209829543324681673926223520076251851903540852433492797526424573401659107122104046087690513184920649270668828803748181682547790675918195472853808832546777274925791408340946610360922662878340132615532011243179611313672713448815666444361250933975784173781250434274661885562706422109628957794174008234603692912145635350176669526904633345236443122357987695081282737480504539944132066036895973975224262526533419110924762434816869391809463657222397833213637548660174509345986493857391658373436747995848215627388350402163280920512999181514902204031006040188394470521799703090099734013092417438377414629197434534826886214094611736816636846787664703360982581509551126685781237722326388614098739914137169390756962499056922162864497886600022490290955107797104233903559309028486329949702753469386153220031277634085699456515277360893686868649178426712475178887056894225154210872394653805114129977670672489591395738400136140048525311086804872158759348305146295729282187321293485436556268639193850844479088697645845028191801666087792026722312578245415006140950867761978167451478228109638621343959644888240053355073687976727242414709012012124306665564610447124884307219987739029557048453165026194582519389583146381365766 (by decide +kernel)

private theorem cert14592_14848 : sectionOK 14592 14848 := joinCert cert14592_14720 cert14720_14848

private theorem cert14336_14848 : sectionOK 14336 14848 := joinCert cert14336_14592 cert14592_14848

set_option maxRecDepth 8192 in
private theorem cert14848_14976 : sectionOK 14848 14976 :=
  decodeSound 14848 128 4655676547138319523666395574639236607759659030590407406799258614423150990782326663065556623269155000238646135709154782330873297233342078799509521301645889175114333987745567011396146199865960868151652284543688884122364236682055341153373722406202819786765118921426284421029721131708620734766765129285212134622902530317047863595760840940525923598921630708809691236878686008356207331541260901085602584775914527039130124852423137898159050369829736316070467147505198593330879825416242493746339031339632995009578570263495252551433774367394571808642601175964333126741700925453358773064054867314054567743669800426309458815072914574341310877683879555189417335673467405538341147326474986751104282141848930555552853197707279874986254303750044082555760851902450095930964091842867023202329154734162215975176130291017946018002358214559369580011503224340919564248366871570767885251276800316367171317903816582274554785949683206900593676839691828076707533442496677060637450548283940456689163340252700546199628472727729333706897393313819934929244733547028908260451485610610373667263895139571379250893523461313841824265824784893221297412557700607864598839707978405685810099485773248873366309512413925440556279052489404314036094588311380988255228891153232339460193817678857282164165482547662720515476341309623498186950862412319917559430892502925363982661420325694860250365643319681699489832050146346268249818575734978787357459848983454309199584742659352653370656235779806518994036370831077893182046465066425480447190670332240880252624479868637454718148804129906672331715507814888868433428530683788930120721277630083892924676321097780264022196438426907810389299666404938845007124658716881269158223054810148061575141790323076365169991679159109293269622409525769460385201261804229798574795718448787963380493484941513447477193351618488892858090581509125966713513100836742146 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert14976_15104 : sectionOK 14976 15104 :=
  decodeSound 14976 128 15175732495667537667754514133475133922526078449047156413508990119454317080597966704605449168974267668168133059067792261566441763512373129531025478969365502867483759314201728739583209731215198447994702275228127018491601731569657969651955961817887183790718897997752877416586623586466974870897233801041430881191284028343967631573263873963918431600831874667594299940743293749434887397904818833012555634832203573916552687281741488346309045945621016907875594719116423520866413910885768201697273893465065127409547036354957825123456069694906894425835615204927867350412896824154292820445019219467893784031509857747636931727283868327255628477873964004407552596705969561336192785861448832209756053921080997812989931059914071475260275629705021778287599926940766516061192037206259380016652363998373770227405831203120374054886555784033438607023589690731386997910418515664983977924412907390156438680889292012150863704519081425450707525651641219887965938924269471628450295801339365644862671299164005404180092896185726707358580938261280017179670345067788223962371750374066980457080311128196753974608181656932803001511324845904113582431659700309661386402516340690147372052321733918515998130797899326391131842190774427675637264132021211597914745857110993935062587624997684502464545017535917055216242477317758731749659679988869759026760146549597383567721593643529602884264899638572746494404952363303388504485551780663025569059208946478890199280231363339553828845924743770507049328855442177109287919084762274207345670235090664341859558630344955699736379077972739445219633735947318542830138437299300390153120754842324677703136419813993594763326323533887392297106453394022012116229028770602122105194531728716868969585771137038573314701654047163011706543842386804155153460614100290507907559169764667061503967772012686762934869088032831159752028263268628772972612722513019907 (by decide +kernel)

private theorem cert14848_15104 : sectionOK 14848 15104 := joinCert cert14848_14976 cert14976_15104

set_option maxRecDepth 8192 in
private theorem cert15104_15232 : sectionOK 15104 15232 :=
  decodeSound 15104 128 14899704773936329687311196460768952225026109364662722468487431054617804961570975535854627322733310089002815277200918230911033231102662967971107093523402238575809042957356569071101622366086018288624171706586688619655225998648683670188254113387140724443309650384610044975763815300152517674330769672788247968278413646166559514306130619065099653367665177303403227967378148864391445536946279189962051226420642804371042331043987549923569786971566129626680366671188374999306937725049495839319619299046825947125444556020551720360949733303816524025478649340281881028323360841819642586351049864254101924071920982590135140787685285875520700723117283928614564260621544869578128275757219149272324724841795695656760877013770172066291226078736075111596993850632717346991422170573062548954161641262562277289949665636820590453827226776410579693679163818476824310572452272755371920506336462106239387374000696437670658159515864608514029118526912502581196705006107039089945955110601382665784122460420082530154834858065305283589118521609030172158100180933967940534680088918677533846201877179663868920041560453918764788716212076466082463045521290334784723389252682174924421783265081485793526722990068277856505349536840009978453479158688693051578970505082589194196305288188147908339635949674777381607196055449987468037277939475186091863441305584748061226005165880032924380678176332278134616395979112990047348412877617021523944599321428191541460666655775257244823282974726524235647857358803284517133722768579073796900627891324446474508331652885025335332672859209042860355521084224253329811883681634025107786228348803122193702440093560731000558746872969913241184438370131946873069425837090527586999839700733141684420869524858959343743026364347072270222596511953884328874910894863129995750664853159229477813461397229493962887962603443028277327295711257599397079651881302642688 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert15232_15360 : sectionOK 15232 15360 :=
  decodeSound 15232 128 11747352631459879006637724152204261440438204798664497054756621542372898787532360131881437908616083843942163776214850863971504975000037832424489911148462967981300107997745673023377143780392420049123173585762190440138126055621771649224628181628341908860839558255894107558758537497665184580873600473884599157968679438957460689165661009499527452239618287721549950674062195102445472889075885354583788240678790908975501769397059838711953288399627872597763123538390049546112217354838663644726627285565595984747700816810826995098049714410208347542099220694657698193112762939292087150645955649122435732236667756056991247258900137008688220501047262502706775079553616628934246024023401933812136529844972070540605804854006130879767810957359001495612460375304582301729811528942278251708758703909772372374886599913334345796381808871434350060169182520746190987586019657609986391481156638753608222822544874092864670162483479217639801280473079766446887741095003557807094685279077659315262781237212299940351661169441364192565732182128346611279520033821248763957437018323060326647283723287815260117371774464724752986209982589934487465545424099150897780681824453151355304616819048364197142637972587381919022382782247535285525949904691201435274788302315160946557743100567823336686240093017022909507357185462969865594861498667728221405236522400263764541948422646527351920759369809110355652538054948991580916945087717922284359403771793653360267682297865844651187668313464950631932193865399531928921707469028035449504306757975349889217009574474578770890886259833389259260919276478637834216148245221895770577893475812447599192366638435588015066301300398993594269594427583130854376373603453886409722270359803829693330451877123166689258410733619853544994699962624215367333807864835625161442608078356811822511576080877089899124494515334642075593777621732739706967425652381846530 (by decide +kernel)

private theorem cert15104_15360 : sectionOK 15104 15360 := joinCert cert15104_15232 cert15232_15360

private theorem cert14848_15360 : sectionOK 14848 15360 := joinCert cert14848_15104 cert15104_15360

private theorem cert14336_15360 : sectionOK 14336 15360 := joinCert cert14336_14848 cert14848_15360

set_option maxRecDepth 8192 in
private theorem cert15360_15488 : sectionOK 15360 15488 :=
  decodeSound 15360 128 16220682318966994136421580254005735918673575839536587886503651071070076909679451406096938631159064348818615067345743568469427435025793256179753306761124745979925517954181211294364210302601856096812956452159655716141955677119750225751231248412261658787071232197475042314511415946502185494472658001766239926879491164985186511077594697294540595545404705376914731196014575103690464597789207023952079144699450514171695397725477391468799110413771065268817091610526705814003938850477461727083457678150962199095540636238337267386498162992386099024480627238770604913382575020340072308464451408765762899791378637452342227610704064609916105099798172645157968409855226945095079354102385959608157966818826141926764974650435535791277642850986666239689720734384966327156277412807308987147309734835873888761019596247335144740874792372462685459877999909654284281023646305842275215286296365499691625511576656303137280763629698429456007985498040902608342715894827992208160768137839024326626846516495428192025516352021814265179837121384220383610529546558200965451544694113113505381718593159098832964877251342340482289673489938928407322341997898828016623622076671554486135651555520227613913815655344851823921415329099482181107772469038992230096335399202001545586040099880199919189026442104929979466975325998568350054752706810326444630952683032624723618700336788412099782380998097688015093377115820069406202606773280091157269625019468507538884942222353345281181810555856689724425750669176628050213960329107670732279071020808372285604549733643662408227901136183496328505407643264729932968668601904594414965874828295016117602548469336423843350877453603100252557137996021261575444700318300292166715010628161424160853329794189675650483365571423807912457313030440264768224343883215108782439850772199039436803551407838228955979269215022107006502017907787571740289140872378733570 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert15488_15616 : sectionOK 15488 15616 :=
  decodeSound 15488 128 14388294441809118752698392402602850246548997800129592165695637493399583343929615282823315320881866640478239674695722938261540293404657969645640208466769664835569595098760702751307803108232856980490808252344789355051439337386555775434258989390445553114994128687862295356852234627581129365987875466149974437340517255758186293673050690707918297044786183667220640384301889485716729519598019474793173609501651917583564396311530776828391483652191052498406560990576875819828939992103907261609861050194723649483548609496252293477443100661715784282235414044646188774552582759001434566284947312830656605204641449035894026585808262251352587720211616457123643059179773255849753585303157918135015364953246075327360740579868608717503250227634209735572158383139439659975631631457507988325410208506201010980105713903667444850711874522526227590647921881622462600756896540868659219665945435542689324910360959452427570918793782578270420655236470268186524032880395189005365824151932131130453507287042902201547125570592783775371612241201067365842067297605240122746980008483200229715586876721258818855048681026852822588273736017713735314420564294819652121233995209723623484398515732555844811593876674989025721050828710401213007679216926943272581709836833669132960541688221167598997778717237120479556541797406199429141983632752551947222238938579328036086746076377940375134020700321017017686083947995443312731105249725043322178604076448833753649935477831505190658619690542726586177169661090838523725533439156322659754331652762634087428021844771426226122313201272881201888442249555937105327356506480526563868767361361803844950775791386664546037714366289889083831191773660211927681160951568006257155419875349818844556958202810603415344692384391389007374559897654897092943211953892294832149494123533295764657185478987072129762522199758973545251507993082610903580994587886368768 (by decide +kernel)

private theorem cert15360_15616 : sectionOK 15360 15616 := joinCert cert15360_15488 cert15488_15616

set_option maxRecDepth 8192 in
private theorem cert15616_15744 : sectionOK 15616 15744 :=
  decodeSound 15616 128 13080159705244353258346122707321013124854072543534825544067845623938672809896906455776596039575722510969440343728701321282901820488658684995194796014925996942651354762445564674838453233768805810998301446991798276434773666797917578397591565281919469368133610370591915661290533072680902580735480511269918765147404716187116011164149046021631110129310517940546383090253856468028090932269560299392394030059770299933109988829817739839191518066620175357288426628367700086267913066106145693327837300045355012063719374573752261127291736305232525537585694612792542245265970017099520453215914284823282324626765055848718460579535093356574414597044421843984729202872187955140169527032165323434073523699133865196635821358371181419362637249177608209834581884410889257446923798061761867576940849665005925417086839025905358386305055359723297466869005299608078404367080224931828039385296112763853438901409621679778351154908185738382901475019883085741887957754717128849170483069943428127193897415640129250005412752872135121596925441483892037541114776923022629849799428023127451569654955424058511504744471092376934430248321454554872680158742212061717771286005929045274393809861499262290682865987682919203859641259144809714322624113803486928214328397144856003912847849269427995288791405821630092216715317298347763856380865324175719510432561638672135850383459469924215094583319304872801490337146064657566739630817343263383696103751722819958432305417614836056043640820179913548584061300906430605463404999246114966865696855838613263323037182192930364095570621652411437016732228625947460325169296122884476229433662359268134299338275129615352940977718843670945068354640132796737380022649733322301569760872206311664525441233876791101295706308751537079921115828042746135282946454563305838648010209287017913308084046505713016161996082525491267156533301463171510449106135574778370 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert15744_15872 : sectionOK 15744 15872 :=
  decodeSound 15744 128 10187878197570347250109100975796167382911605998291054618607384989287097235845920495340010721552027689498133937459131388843229027300418421209390294163107941871752711095864944357274798675415332788409152241387944104772322336598613293213381244094156022412815214983985992935350770300427396577031722029501362184304150823235065359880229230857313617886262057375817678100817454220692408510088138330788768316267909790817311360892472980096454330134740949683999432298481555710024137520221547386712232223409600916228960100586872542349598743297468186116630162346468757896799283589673452629371960773289198312122226005692001379315427055715309168966233812832597564205724793958632426905261142113358222320459390232432535592481740182741416198285337088694490943812497975911007852488387776349737254697919229218737977853754249065242926039451764007568152567490008307388943568919718071987213191798988108142401741201832603971442828155024052614772542769580162678707360812105731612313442209910480139426723609719403779843477335490919071408156124585606113068026810367841144730827658957405232425762352866638835815688435073704195831682551062933167588249555918899078163788538512506246543544631320442948310888304000831153472383348699604875632071789994465253946817890396746782137281378230330452933956358351466174938828459349141299990525741152034919652443156540470398321376851602860872868613766990008232758450189237711780972607621727827242290687143102709766628304173515463349791619128885809387367483257586169502454964113610529679473444435360089098491228079544508062906738477336629186936178209217131090131234405551076153368072930157755767867749584099221136264523173885117728178034357687837021524483298873262701999633299947352060189931842108731255779439327904106499354515736475978470135887164684305394744427610181131839257301559343629605587643330231723491843635642454123090628198490187776 (by decide +kernel)

private theorem cert15616_15872 : sectionOK 15616 15872 := joinCert cert15616_15744 cert15744_15872

private theorem cert15360_15872 : sectionOK 15360 15872 := joinCert cert15360_15616 cert15616_15872

set_option maxRecDepth 8192 in
private theorem cert15872_16000 : sectionOK 15872 16000 :=
  decodeSound 15872 128 6104527533651983396814219988795524375833474484637103344903048209499137381161210930341403263266151998051965453972885125481282733257050618203264481166603228356592746758729139093006364470716243609793983071287390847316665249671734504115406424949440040299797315057024930328030715031980024346576765513364252294668703591088898202993108622122879125057629428563642009084665070528000708047001440650349029076670926016201539376675850745840941252619640678378842837818627033578542808623642369473368277214518924170927996242933912245990372947453004101236871637014903624403017871842756507835552756612228961831843212829983413042699480955630049289605559507809935173517054347565603589130183501420381722097616791384051439381077475628984313746048568273574280405508391071145768712624568101103803912942858222103657979364065531724128526178034123083805896599352019758307617818143897259066119447341446317372357814729056044087001732475001771487824321910083863044208156405017720074077976272888907235411357200639400679102971137364543101262103757113058878626077630373416845827487342880937935427152421781593421513801632963310984483105357349326262357238652953988558986102168965797160186427436871204076583268306114508427569669672603060372053786832516320818631027813066418024494744114599953133632944276888598089874575741242367475189424106401837202253107519201849518238868098723510912714499327505219197092419898366264681478056785805917371137129444019729660068454254526654586939510869309276294040805382209715958038909994015822773324098495731859992138165326452947729389675684836735839329522000647303215788284186258101786749089260387272754993840950819735733586123691767051228090121573974640702325006118679684495484389407331865308419883886822956050111052811367062986238853651686623907420538593521593370924632453033619096692617627841606208928262723778819776706709377343154267176763957711879 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert16000_16128 : sectionOK 16000 16128 :=
  decodeSound 16000 128 16485911230649587376812082464328392109694364179522627187472136845963125358626285061161809926736241732696998426960287904991711430024316998576373953628599354417392077444058036906158823048827912767413135446948475599504903501986405120806960205492367029496431227626676735925889588886108381556323230523052671548665243656950409175947348432049885054201066612172806493377543433834266865750671098267350654815213462796210892508826598142794787501981886297729455108295453849947415929870793882867386344625219235007207443055774840014816050349861994246612574551081754524124167446663127633872547347959016185743646233907024758490143502272736810079806933906749804411191525375215293916307095828866581043096091767679871313226725169066853468402241036324851931146011895538040485385478660947879250244573978698010057966130335305686455566966151513949382063628708934681443737029870491125831525328403864068232862409975211454735541486966170281182029620813750169271273830146702683990061718830801471302115216594956712999753420922658169498675096782185284533217633590596933705447665831098094593184652725119552985200949451935498658342739012397851150351361422129987842899191952411722148534083214544322207663026691600848282040602034451267281994912417295398038851023858975810405807944887451841014065021692999172404734804903216777526432455991913296462969127866686251214995824977165831962358725724467051715361077205480690445728041100685794611372803428588693722505574971171354022348752262443219605237402083344949605139532588847721039745663571318582199441138848482786818679339651258276593627726973983547370066810468823697207886892368722418138793646852875657244541194700734984190783422285809904703288588083151098006523111193315356936897115939452483055285064048688589465984118944466602636143054858952044409569509486542869120969003845575680117539963994578507220747144672863222218201787031753222 (by decide +kernel)

private theorem cert15872_16128 : sectionOK 15872 16128 := joinCert cert15872_16000 cert16000_16128

set_option maxRecDepth 8192 in
private theorem cert16128_16256 : sectionOK 16128 16256 :=
  decodeSound 16128 128 11763301797070664514920686579514929312328417717555384544551995504141590668467070809873335921767504541154315347247651854606505031162652398850289637733727636543868532060876167696810510949498378526349833952371706229232132302977002149828656166882932935512345013276010652652115450762893699818541113937043265735901300428778506323296292076197122062990519143438062672764862333268200366152855883577142249577102388687706793631236752596454232474911264921256300817755899029792401631727400139346046331602579219607170809474791008867219479995242362005307739225239295360164216924318621596382250314191490809730560208541362403651505167559839997304415079422767396317001761048717813304886197935598087011383818158947760011269314484505832617869675860107833752913660385418176789742666050975464827179225997659216289044204699189516837528591621881091541239626545705207126721086703660078439740403752435026978222540063531559011164587833017517425958841133196765441846416925829607486519252857798357002359005415962166896312232745119558468988046805564341310358309093704443520398471965546260657917643290983600223246175499631306577722967083206178498157708355503559888207696490457808663901864308191069347650129452818482322646035462596011268737499240011872066221589532447475906515129220821158907652797272664903157589726957160041638458773979112175259701757786993186222963271810538003767867758915823504812954523869200874454710197183996714587713462996199477531348934956950355108067780685081590736186762291873894344839695144036409218477039838868900057599292063480355400060276034431929521434998070548937713691105788639634894102230524431799345153051333561182796547332518764624010362222714458847110736202118821423397714188753224129475429557886987353445411300365621338888989985494906949878224192043587434897102193961302204175384874253561529311999686550581842179907163680884292601903241804777986 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert16256_16384 : sectionOK 16256 16384 :=
  decodeSound 16256 128 14919765951281695731927783690390633251556529960644587431355727086916332991590227058015378234075393993174221816777573320850888022314390123738395558209224828996290504422680391427345186278673466831107884044709216780849201365349253868014481116578080187458731715465046920583974458961775666969935388629348277604426054485394609530039990621136980394408043449098693562314924137077713322638131941682885146637048136252989858305617381836625405503652918954268057352055731452559238303641578088625366442055695147161742859321342679835814274934346925598444044309890107940572503836484542330875593321837168085447296179048033578281504890535039583241090827372865506478512855924354901303481054732734863289964752138491025511378853268409062259052337308263357257877645774486870131050692317283327558139212873764440914126842403031518265460299601423351656828540779514981766380052062691714658595427943586644702356599981040660327658239559939504376347324899120447682211828045203259447356773333386208800828069670479269780032210835935430982003998387649374110980980447492613451055331543961102697042968654503280384086428716767059715984716638804637861609652893133679348821687769980442789472397916939067029292844214843036452282370339699734858765761269980441922279561811941086790728259369891520798930411446679214497133288166336958840517240313830192125882435245032399801423793207264008411327474298139410283595833161833557501203686752773371833413619615518699356190249241148631280384412677557608257502489111979643852865728536371380339971944650772396594966992304712316380374934526519477553661382906094055901031259899278354504937605388816915466929590255638256407658995958967433132061969428535502909755451608425540060834024739829598730389512033059711000389103852082948246239983776223649798815106390493501831537065254287874708364520247003010777792389009207475996933895066112872819760309919171586 (by decide +kernel)

private theorem cert16128_16384 : sectionOK 16128 16384 := joinCert cert16128_16256 cert16256_16384

private theorem cert15872_16384 : sectionOK 15872 16384 := joinCert cert15872_16128 cert16128_16384

private theorem cert15360_16384 : sectionOK 15360 16384 := joinCert cert15360_15872 cert15872_16384

private theorem cert14336_16384 : sectionOK 14336 16384 := joinCert cert14336_15360 cert15360_16384

private theorem cert12288_16384 : sectionOK 12288 16384 := joinCert cert12288_14336 cert14336_16384

private theorem cert8192_16384 : sectionOK 8192 16384 := joinCert cert8192_12288 cert12288_16384

private theorem cert0_16384 : sectionOK 0 16384 := joinCert cert0_8192 cert8192_16384

theorem full_cert : sectionOK 0 16384 := cert0_16384

end

theorem finite_cases {n : ℕ} (hn : n < 16384) :
    0 < a n ∧ (a n = 1 → n ∈ listedInputs) :=
  pair_conclusion (full_cert n (Nat.zero_le n) hn)

theorem restricted_cases {n : ℕ} (hl : 5519 < n) (hu : n < 16384) :
    1 < (reps n ∩ {q | smallSquare q}).ncard :=
  pair_restricted (full_cert n (Nat.zero_le n) hu) hl

theorem reduce_to_tail (ht : ∀ n : ℕ, 16384 ≤ n → 1 < a n) :
    ∀ n : ℕ, 0 < a n ∧ (a n = 1 → n ∈ listedInputs) :=
  finish_tail full_cert ht

def admissibleFactor (m : ℕ) : Prop :=
  ∃ h s : ℕ, m = h^2*s ∧ ∀ p : ℕ, p.Prime → p ∣ s → (p = 2 ∨ split8 p)

theorem normRep_admissible {m : ℕ} (h : admissibleFactor m) : normRep m := by
  obtain ⟨b,s,rfl,hs⟩ := h
  apply normRep_mul ⟨b,0,by simp⟩
  induction s using induction_on_primes with
  | zero => exact ⟨0,0,by decide⟩
  | one => exact ⟨1,0,by decide⟩
  | prime_mul p n hp ih =>
    apply normRep_mul _ (ih fun q hq h => hs q hq (dvd_mul_of_dvd_right h _))
    rcases hs p hp (dvd_mul_right _ _) with rfl|h
    · exact ⟨0,1,by decide⟩
    · exact normRep_prime hp h

theorem split_prime_both {p : ℕ} (hp : p.Prime) (h : split8 p) :
    ∃ a b : ℕ, p = a^2+2*b^2 ∧ 1 ≤ a ∧ 1 ≤ b := by
  obtain ⟨a,b,he⟩ := normRep_prime hp h
  refine ⟨a,b,he,?_,?_⟩
  · unfold split8 at h
    by_contra! hn
    have ha : a = 0 := by omega
    rw [ha] at he
    omega
  · by_contra! hn
    have hb : b = 0 := by omega
    rw [hb] at he
    simp only [sq,mul_zero,add_zero] at he
    rcases hp.eq_one_or_self_of_dvd a ⟨a,he⟩ with h₁|h₁
    · exact hp.ne_one (by simpa [h₁] using he)
    · have h₂ := hp.two_le
      nlinarith

theorem norm_cofactor {m p d : ℕ} (hp : p.Prime) (hs : split8 p)
    (h : admissibleFactor m) (hd : d^2 ≤ m) :
    ∃ u w : ℕ, d ≤ u ∧ p*m = u^2+2*w^2 := by
  obtain ⟨a,b,rfl,ha,hb⟩ := split_prime_both hp hs
  obtain ⟨c,e,rfl⟩ := normRep_admissible h
  refine ⟨a*c+2*b*e,((a:ℤ)*e-b*c).natAbs,?_,?_⟩
  · apply le_trans (b := c+2*e) (by nlinarith)
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ ha)
      (Nat.mul_le_mul_right e (Nat.le_mul_of_pos_right 2 hb))
  · zify
    rw [sq_abs]
    ring

def cofactorTest (d m : ℕ) : Prop :=
  d^2 ≤ m ∧ (IsSquare m ∨ (d ≤ 1 ∧ admissibleFactor m) ∨
    ∃ p r : ℕ, p.Prime ∧ split8 p ∧ m = p*r ∧ d^2 ≤ r ∧ admissibleFactor r)

def usable (n t d : ℕ) : Prop :=
  shift t d ≤ 2*n ∧ cofactorTest d (2*n-shift t d)

theorem usable_valid {n t d : ℕ} (h : usable n t d) :
    ∃ u w, valid n (t^2+d) d u w := by
  obtain ⟨hl,hd,h⟩ := h
  have he : 2*n = 2*(t^2+d)^3+d^2+(2*n-shift t d) := by unfold shift at *; omega
  rcases h with ⟨u,h⟩|⟨hd',hs⟩|⟨p,r,hp,hs,h,hr,hm⟩
  · rw [h] at he hd
    exact ⟨u,0,⟨t,rfl⟩,by nlinarith,by nlinarith⟩
  · obtain ⟨u,w,h⟩ := normRep_admissible hs
    rw [h] at he
    refine ⟨u,w,⟨t,rfl⟩,?_,by omega⟩
    by_contra! h₁
    have h₂ : d = 1 := by omega
    have h₃ : u = 0 := by omega
    rw [h₂,h₃] at he
    omega
  · obtain ⟨u,w,h₀,h₁⟩ := norm_cofactor hp hs hm hr
    rw [h,h₁] at he
    exact ⟨u,w,⟨t,rfl⟩,h₀,by omega⟩

theorem two_usable {n t d T D : ℕ} (h : usable n t d) (h' : usable n T D)
    (hne : t ≠ T ∨ d ≠ D) : 1 < a n := by
  obtain ⟨u,w,hu⟩ := usable_valid h
  obtain ⟨v,z,hv⟩ := usable_valid h'
  apply two_of_valid hu hv
  by_cases he : d = D
  · subst D
    exact Or.inl fun heq => (hne.resolve_right (not_not.mpr rfl))
      ((Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (Nat.add_right_cancel heq))
  · exact Or.inr (Or.inl he)


open ArithmeticFunction Finset

def oddBlock (m p : ℕ) : Prop := p ∈ m.primeFactors ∧ chi p = -1 ∧ Odd (m.factorization p)

theorem chi_factor {m p : ℕ} (hp : p ∈ m.primeFactors) :
    chi (p^m.factorization p) = -1 ↔ oddBlock m p := by
  rw [chi_pow,oddBlock,and_iff_right hp]
  constructor
  · intro h
    by_cases hn : chi p = -1
    · refine ⟨hn,?_⟩
      rcases Nat.even_or_odd (m.factorization p) with he|ho
      · rw [hn,he.neg_one_pow] at h
        omega
      exact ho
    have h₀ : 0 ≤ chi p := by
      rw [chi_value] at hn ⊢
      split_ifs at * <;> omega
    have := pow_nonneg h₀ (m.factorization p)
    omega
  · rintro ⟨he,ho⟩
    rw [he,ho.neg_one_pow]

theorem score_prime_pos {p : ℕ} (hp : p.Prime) {e : ℕ}
    (hn : ¬(chi p = -1 ∧ Odd e)) : 0 < score (p^e) := by
  by_cases he : chi p = -1
  · have hh := (Nat.even_or_odd e).resolve_right (fun h => hn ⟨he,h⟩)
    rw [score_inert hp he,if_pos hh]
    decide
  have h₀ : 0 ≤ chi p := by
    rw [chi_value] at he ⊢
    split_ifs at * <;> omega
  rw [score,Nat.sum_divisors_prime_pow hp]
  simp_rw [chi_pow]
  apply sum_pos' (fun i _ => pow_nonneg h₀ i)
  exact ⟨0,mem_range.mpr (Nat.succ_pos _),by simp⟩

theorem odd_pair {m : ℕ} (hm : split8 m) (hz : score m = 0) :
    ∃ p q, oddBlock m p ∧ oddBlock m q ∧ p ≠ q := by
  have hm₀ : m ≠ 0 := by unfold split8 at hm; omega
  have hchi : chi.IsMultiplicative := ⟨rfl,fun {_ _} _ => chi_mul ..⟩
  have hscore := hchi.mul (isMultiplicative_zeta.natCast (R := ℤ))
  have he : score m = ∏ p ∈ m.primeFactors, score (p^m.factorization p) := by
    simpa only [Finsupp.prod,Nat.support_factorization,coe_mul_zeta_apply,score] using
      hscore.multiplicative_factorization _ hm₀
  rw [he,prod_eq_zero_iff] at hz
  obtain ⟨p,hp,hz⟩ := hz
  have h₀ : oddBlock m p := by
    refine ⟨hp,?_⟩
    by_contra hn
    exact (score_prime_pos (Nat.prime_of_mem_primeFactors hp) hn).ne' hz
  have he' : (∏ p ∈ m.primeFactors, chi (p^m.factorization p)) = 1 := by
    simpa only [Finsupp.prod,Nat.support_factorization,chi_split hm] using
      (hchi.multiplicative_factorization _ hm₀).symm
  rw [← mul_prod_erase _ _ hp,(chi_factor hp).mpr h₀] at he'
  by_contra! h
  have hnn : 0 ≤ ∏ q ∈ m.primeFactors.erase p, chi (q^m.factorization q) := by
    apply prod_nonneg
    intro q hq
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    have hn : chi (q^m.factorization q) ≠ -1 :=
      fun he => hne (h p q h₀ ((chi_factor hq).mp he)).symm
    rw [chi_value] at hn ⊢
    split_ifs at * <;> omega
  linarith


theorem prime_cost {p K P : ℕ} (hp : p.Prime) (h₀ : 4 ≤ P) (h₁ : P < p) (hK : P ≤ K)
    (n t b : ℕ) : P*(badSets (forbidden n t b) K p).card ≤ 6*K := by
  have hc : (badSets (forbidden n t b) K p).card ≤
      ((forbidden n t b p) ×ˢ range (K/P+1)).card := by
    apply card_le_card_of_injOn (fun k => (k%p,k/p))
    · intro k hk
      obtain ⟨hk,he⟩ := mem_filter.mp hk
      apply mem_product.mpr
      refine ⟨he,mem_range.mpr (Nat.lt_succ_of_le ?_)⟩
      apply (Nat.le_div_iff_mul_le (by omega : 0 < P)).mpr
      exact (Nat.mul_le_mul_left (k/p) h₁.le).trans
        ((Nat.div_mul_le_self _ _).trans (mem_range.mp hk).le)
    · intro k _ l _ h
      simp only [Prod.mk.injEq] at h
      calc
        k = _ := (Nat.div_add_mod k p).symm
        _ = l := by rw [h.1,h.2,Nat.div_add_mod]
  rw [card_product,card_range] at hc
  have h := hc.trans (Nat.mul_le_mul_right _ (forbidden_card n t b hp (by omega)))
  apply (Nat.mul_le_mul_left _ h).trans
  linarith [Nat.mul_div_le K P]

theorem prime_event {p n t b k m : ℕ} (hp : p.Prime) (hd : p ∣ m)
    (he : 2*n = shift t (b+216*k)+9*m) : k%p ∈ forbidden n t b p := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),?_⟩
  have hd' : b+216*k ≡ b+216*(k%p) [MOD p] :=
    ((show k ≡ k%p [MOD p] from (Nat.mod_mod _ _).symm).mul_left 216).add_left b
  have hzero : 9*m ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd 9)
  rw [he]
  simpa only [Nat.add_zero] using (shift_mod t hd').add hzero

theorem free_index {j n t b K : ℕ} (hl : 4 ≤ level j) (hk : level j^1600 ≤ K)
    (B : Finset ℕ) (hb : ∀ p ∈ B, Nat.Prime p ∧ level j < p)
    (hc : 12*(B.card:ℝ) < level j * floorWt j) :
    ∃ k ∈ allowed j n t b K, ∀ p ∈ B, k%p ∉ forbidden n t b p := by
  let U := badSets (forbidden n t b) K
  let S := allowed j n t b K
  have hK : level j ≤ K := (Nat.le_self_pow (by decide : 1600 ≠ 0) _).trans hk
  have hK' : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have h₀ : level j * (B.biUnion U).card ≤ B.card * (6*K) := by
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
    rw [mul_sum,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro p h
    exact prime_cost (hb p h).1 hl (hb p h).2 hK _ _ _
  by_contra! h
  have hsub : S ⊆ B.biUnion U := by
    intro k he
    obtain ⟨p,hp,hpk⟩ := h k he
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨(mem_filter.mp he).1,hpk⟩⟩
  have h₁ : (level j:ℝ)*S.card ≤ B.card * (6*(K:ℝ)) := by
    exact_mod_cast (Nat.mul_le_mul_left _ (card_le_card hsub)).trans h₀
  have h₂ := mul_le_mul_of_nonneg_left (allowed_lower hk n t b)
    (Nat.cast_nonneg (α := ℝ) (level j))
  have h₃ := mul_lt_mul_of_pos_right hc hK'
  unfold S at h₁
  linarith only [h₁,h₂,h₃]


abbrev obstruction := ℕ × ℕ × ℕ

def usedPrimes (F : Finset obstruction) : Finset ℕ := F.biUnion (fun v => {v.2.1,v.2.2})

def obstructs (j n t b K : ℕ) (v : obstruction) : Prop :=
  v.1 ∈ allowed j n t b K ∧ v.2.1 ≠ v.2.2 ∧
    oddBlock (residual n t (b+216*v.1)) v.2.1 ∧ oddBlock (residual n t (b+216*v.1)) v.2.2

theorem family_matching {j n t b K : ℕ} (hl : 4 ≤ level j) (hk : level j^1600 ≤ K)
    (hf : family n t b K) (s : ℕ) (hs : 24*(s:ℝ) ≤ level j * floorWt j) :
    ∃ F : Finset obstruction, F.card = s ∧ (F.image Prod.fst).card = s ∧
      (usedPrimes F).card = 2*s ∧ ∀ v ∈ F, obstructs j n t b K v := by
  have hbig {k p : ℕ} (ha : k ∈ allowed j n t b K)
      (hb : oddBlock (residual n t (b+216*k)) p) : Nat.Prime p ∧ level j < p := by
    obtain ⟨he,h₈,h₃,_⟩ := hf k (mem_filter.mp ha).1
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hb.1
    refine ⟨hp,lt_of_not_ge fun h => ?_⟩
    exact hp.ne_one (((allowed_coprime ha he h₈ h₃).of_dvd_left (hp.dvd_factorial.mpr h)).eq_one_of_dvd hd)
  induction s with
  | zero => exact ⟨∅,by simp [usedPrimes]⟩
  | succ s ih =>
    push_cast at hs
    obtain ⟨F,hf₀,hf₁,hf₂,hf₃⟩ := ih (by linarith)
    have hb : ∀ p ∈ usedPrimes F, Nat.Prime p ∧ level j < p := by
      intro p h
      obtain ⟨v,hv,hp⟩ := mem_biUnion.mp h
      obtain ⟨ha,_,h₁,h₂⟩ := hf₃ v hv
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl
      · exact hbig ha h₁
      · exact hbig ha h₂
    have hc : 12*((usedPrimes F).card:ℝ) < level j*floorWt j := by
      rw [hf₂]; push_cast; linarith
    obtain ⟨k,ha,hfree⟩ := free_index (n := n) (t := t) (b := b) hl hk _ hb hc
    obtain ⟨he,h₈,h₃,hz⟩ := hf k (mem_filter.mp ha).1
    have hnew {p : ℕ} (hp : oddBlock (residual n t (b+216*k)) p) : p ∉ usedPrimes F := by
      intro hm
      exact hfree p hm (prime_event (hb p hm).1 (Nat.dvd_of_mem_primeFactors hp.1) he)
    obtain ⟨p,q,hp,hq,hne⟩ := odd_pair h₈ hz
    have h₁ : k ∉ F.image Prod.fst := by
      intro hm
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
      exact hnew (hf₃ v hv).2.2.1 (mem_biUnion.mpr ⟨v,hv,mem_insert_self ..⟩)
    have h₂ : (k,p,q) ∉ F := fun h => h₁ (mem_image_of_mem Prod.fst h)
    refine ⟨insert (k,p,q) F,by rw [card_insert_of_notMem h₂,hf₀],
      by rw [image_insert,card_insert_of_notMem h₁,hf₁],?_,?_⟩
    · have hu : usedPrimes (insert (k,p,q) F) = insert p (insert q (usedPrimes F)) := by
        simp [usedPrimes]
      rw [hu,card_insert_of_notMem (by simp [hne,hnew hp]),card_insert_of_notMem (hnew hq),hf₂]
      omega
    · intro v hv
      rcases mem_insert.mp hv with rfl|hm
      · exact ⟨ha,hne,hp,hq⟩
      · exact hf₃ v hm

theorem many_obstructions {j n K : ℕ} (hl : 4 ≤ level j) (hk : level j^1600 ≤ K)
    (hn : threshold (K+1) ≤ n) (ha : a n ≤ 1) (s : ℕ) (hs : 24*(s:ℝ) ≤ level j * floorWt j) :
    ∃ t b : ℕ, (t = 0 ∨ t = 2) ∧ b < 216 ∧
    ∃ F : Finset obstruction, F.card = s ∧ (F.image Prod.fst).card = s ∧
      (usedPrimes F).card = 2*s ∧ ∀ v ∈ F, obstructs j n t b K v := by
  obtain ⟨t,b,ht,hb,h⟩ := score_family ha hn
  have hf : family n t b K := fun k hk => h k (mem_range.mp hk).le
  exact ⟨t,b,ht,hb,family_matching hl hk hf s hs⟩


theorem obstruction_budget {j : ℕ} (h : 16000 ≤ j) :
    24*(level j:ℝ) ≤ (level (j+1):ℝ) * floorWt (j+1) := by
  have h₀ : 156*(j+1+1)+5 ≤ 2^j := by linarith [scale_large h]
  rw [level_succ,Nat.cast_pow,sq,mul_comm 24,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold floorWt
  rw [div_pow,one_pow,← div_eq_mul_one_div,le_div_iff₀ (by positivity)]
  unfold level
  push_cast
  apply le_trans (mul_le_mul_of_nonneg_right (show (24:ℝ) ≤ 2^5 by norm_num) (by positivity))
  rw [← pow_add,add_comm]
  exact pow_le_pow_right₀ (by norm_num) h₀

theorem threshold_large {P : ℕ} (hp : 3 ≤ P) :
    threshold ((P^2)^1600+1) ≤ P^10000 := by
  let V := (P^2)^1600
  have h₀ : 1 ≤ V := Nat.pow_pos (pow_pos (by omega) _)
  have h₁ : 216*(V+1)+4 ≤ 440*V := by omega
  have h₂ : 8*(440*V)^2 ≤ (440*V)^3 := by
    rw [pow_succ' _ 2]
    exact Nat.mul_le_mul_right _ (by omega)
  change threshold (V+1) ≤ _
  calc
    _ ≤ (440*V)^3 + 8*(440*V)^2 := by unfold threshold; gcongr
    _ ≤ 2*(440*V)^3 := by omega
    _ = 2*440^3*V^3 := by ring
    _ ≤ P^20*V^3 := Nat.mul_le_mul_right _ (le_trans (by decide : 2*440^3 ≤ 3^20)
        (Nat.pow_le_pow_left hp _))
    _ = P^9620 := by unfold V; rw [← pow_mul,← pow_mul,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

theorem obstruction_power :
    ∀ᶠ n in Filter.atTop, a n ≤ 1 →
      ∃ j t b : ℕ, (t = 0 ∨ t = 2) ∧ b < 216 ∧
      ∃ F : Finset obstruction, n < F.card^20000 ∧ (F.image Prod.fst).card = F.card ∧
        (usedPrimes F).card = 2*F.card ∧
        ∀ v ∈ F, obstructs (j+1) n t b ((level (j+1))^1600) v := by
  filter_upwards [Filter.eventually_ge_atTop (level 16000 ^ 10000)] with n hn
  intro ha
  obtain ⟨j,hj,hlo,hhi⟩ := between_levels (by decide : 0 < 10000) hn
  have hp := level_big hj
  have hl : 4 ≤ level (j+1) := by rw [level_succ]; nlinarith
  have he : threshold ((level (j+1))^1600+1) ≤ n := by
    rw [level_succ]
    exact (threshold_large hp).trans hlo
  obtain ⟨t,b,ht,hb,F,hF,hi,hu,hv⟩ := many_obstructions hl le_rfl he ha _ (obstruction_budget hj)
  exact ⟨j,t,b,ht,hb,F,by rw [hF]; exact hhi,hi.trans hF.symm,by rw [hF]; exact hu,hv⟩


end A275299

theorem OMA.solution : type_of% @OMA.S_oeis_a275299.main := by
  apply A275299.reduce_to_tail
  intro n hn

