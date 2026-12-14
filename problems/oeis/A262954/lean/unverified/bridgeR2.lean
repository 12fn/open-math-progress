import Mathlib
namespace OMA.S_oeis_a262954

/-- The condition in the name of A262954 on a tuple, for a given n. -/
def P (n : ℕ) (x y : ℕ) : Prop :=
  0 < y ∧ ∃ z : ℕ, x ^ 4 + y * (y + 1) / 2 + z ^ 2 = n ∨ x ^ 4 + y * (y + 1) / 2 + 8 * z ^ 2 = n

/-- A262954: the number of representations of n described in the OEIS name. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : ℕ × ℕ | P n t.1 t.2}

end OMA.S_oeis_a262954
open OMA.S_oeis_a262954
namespace OMA.R_oeis_a262954_R2
open Finset
open scoped Classical

/- The tag r specifies the allowed prime classes 1 and r modulo 8.
Only odd exponents matter, since square factors scale both variables of a norm.
The exclusions on n-x⁴ keep the triangular term strictly positive. -/

/-- Lower bound after sieving out the obstructing primes up to R^(1/6). -/
def H1 : Prop :=
  ∀ n : ℕ, 2000000 < n →
    let R : ℕ → ℕ := fun x => 8*(n-x^4)+1
    let E : ℕ × ℕ → Finset ℕ := fun t => (R t.2).primeFactors.filter fun p =>
      (R t.2).factorization p % 2 = 1 ∧ p%8 ≠ 1 ∧ p%8 ≠ t.1
    let S : Finset (ℕ × ℕ) := (({3,5} : Finset ℕ) ×ˢ range n).filter fun t : ℕ × ℕ =>
      t.2^4 < n ∧ (∀ z : ℕ, n-t.2^4 ≠ z^2) ∧ (∀ z : ℕ, n-t.2^4 ≠ 8*z^2) ∧
      ∀ p ∈ E t, R t.2 < p^6
    13 ≤ S.card

/-- First moment bound for the remaining prime divisors on the sifted set. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000000 < n →
    let R : ℕ → ℕ := fun x => 8*(n-x^4)+1
    let E : ℕ × ℕ → Finset ℕ := fun t => (R t.2).primeFactors.filter fun p =>
      (R t.2).factorization p % 2 = 1 ∧ p%8 ≠ 1 ∧ p%8 ≠ t.1
    let S : Finset (ℕ × ℕ) := (({3,5} : Finset ℕ) ×ˢ range n).filter fun t : ℕ × ℕ =>
      t.2^4 < n ∧ (∀ z : ℕ, n-t.2^4 ≠ z^2) ∧ (∀ z : ℕ, n-t.2^4 ≠ 8*z^2) ∧
      ∀ p ∈ E t, R t.2 < p^6
    3 * (∑ t ∈ S, (E t).card) ≤ 5 * S.card

theorem prime_sqrt_lt {p : ℕ} (hp : p.Prime) : p.sqrt ^ 2 < p := by
  have h := hp.two_le
  have hs : p.sqrt < p := Nat.sqrt_lt.mpr (by nlinarith)
  rw [sq]
  refine (Nat.sqrt_le p).lt_of_ne fun he => ?_
  have hd : p ∣ p.sqrt := or_self_iff.mp (hp.dvd_mul.mp (dvd_of_eq he.symm))
  exact hs.not_ge (Nat.le_of_dvd (by nlinarith) hd)

theorem small_multiple {p : ℕ} (hp : p.Prime) (hr : IsSquare (-2 : ZMod p)) :
    ∃ u v : ℕ, 0 < u^2 + 2*v^2 ∧ u^2 + 2*v^2 < 3*p ∧ p ∣ u^2 + 2*v^2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := hr
  let f : Fin (p.sqrt+1) × Fin (p.sqrt+1) → ZMod p :=
    fun t => t.1.val + r * t.2.val
  obtain ⟨⟨a,b⟩, ⟨c,d⟩, hn, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa only [Fintype.card_prod, Fintype.card_fin, ZMod.card] using Nat.lt_succ_sqrt p)
  let x : ℤ := (a.val : ℤ) - c.val
  let y : ℤ := (b.val : ℤ) - d.val
  have hx : x.natAbs ≤ p.sqrt := by unfold x; omega
  have hy : y.natAbs ≤ p.sqrt := by unfold y; omega
  refine ⟨x.natAbs,y.natAbs,?_,?_,?_⟩
  · by_cases h : x.natAbs = 0
    · have k : y.natAbs ≠ 0 := by
        intro k
        apply hn
        unfold x at h
        unfold y at k
        have hac : a = c := Fin.ext (by omega)
        have hbd : b = d := Fin.ext (by omega)
        rw [hac,hbd]
      positivity
    · positivity
  · have ha := Nat.pow_le_pow_left hx 2
    have hb := Nat.pow_le_pow_left hy 2
    have hc := prime_sqrt_lt hp
    omega
  · have hxy : (x : ZMod p) = -r * (y : ZMod p) := by
      dsimp [x,y]
      push_cast
      dsimp [f] at he
      linear_combination he
    apply Int.natCast_dvd_natCast.mp
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.natCast_natAbs,
      sq_abs, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hxy]
    linear_combination -(y : ZMod p)^2 * hr

theorem prime_norm {p : ℕ} (hp : p.Prime) (h : p%8 = 1 ∨ p%8 = 3) : (∃ u v : ℕ, p = u^2 + 2*v^2) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,v,hpos,hlt,k,hk⟩ := small_multiple hp
    ((ZMod.exists_sq_eq_neg_two_iff (by omega)).mpr h)
  have hk' : k = 1 ∨ k = 2 := by
    have hk₁ : k ≠ 0 := by intro e; rw [e, mul_zero] at hk; omega
    have hk₂ : k < 3 := by
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le p)
      nlinarith
    omega
  rcases hk' with rfl | rfl
  · exact ⟨u,v,by omega⟩
  · have hu : 2 ∣ u := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ u^2 by omega)
    obtain ⟨w,rfl⟩ := hu
    exact ⟨v,w,by nlinarith⟩

theorem norm_mul {m n : ℕ} (hm : (∃ u v : ℕ, m = u^2 + 2*v^2)) (hn : (∃ u v : ℕ, n = u^2 + 2*v^2)) : (∃ u v : ℕ, (m*n) = u^2 + 2*v^2) := by
  obtain ⟨a,b,rfl⟩ := hm
  obtain ⟨c,d,rfl⟩ := hn
  refine ⟨((a : ℤ)*c - 2*b*d).natAbs, a*d+b*c, ?_⟩
  zify
  simp only [sq_abs]
  ring

theorem allowed_induction {r : ℕ} {R : ℕ → Prop} (h₀ : R 0) (h₁ : R 1)
    (hm : ∀ m n, R m → R n → R (m*n))
    (hp : ∀ p : ℕ, p.Prime → (p%8 = 1 ∨ p%8 = r) → R p)
    {b : ℕ} (hb : (∀ p : ℕ, p.Prime → p ∣ b → p%8 = 1 ∨ p%8 = r)) : R b := by
  induction b using induction_on_primes with
  | zero => exact h₀
  | one => exact h₁
  | prime_mul p n h ih =>
    exact hm p n (hp p h (hb p h (dvd_mul_right p n)))
      (ih (fun q hq hd => hb q hq (dvd_mul_of_dvd_right hd p)))

theorem allowed_norm {b : ℕ} (h : (∀ p : ℕ, p.Prime → p ∣ b → p%8 = 1 ∨ p%8 = 3)) : (∃ u v : ℕ, b = u^2 + 2*v^2) :=
  allowed_induction (R := fun b => ∃ u v : ℕ, b = u^2 + 2*v^2) ⟨0,0,rfl⟩ ⟨1,0,rfl⟩ (fun _ _ => norm_mul)
    (fun _ => prime_norm) h

theorem normOne_mul {m n : ℕ} (hm : (∃ u v : ℕ, m = u^2 + v^2)) (hn : (∃ u v : ℕ, n = u^2 + v^2)) : (∃ u v : ℕ, (m*n) = u^2 + v^2) := by
  obtain ⟨a,b,ha⟩ := hm
  obtain ⟨c,d,hc⟩ := hn
  exact Nat.sq_add_sq_mul ha hc

theorem allowed_one {b : ℕ} (h : (∀ p : ℕ, p.Prime → p ∣ b → p%8 = 1 ∨ p%8 = 5)) : (∃ u v : ℕ, b = u^2 + v^2) := by
  refine allowed_induction (R := fun b => ∃ u v : ℕ, b = u^2 + v^2) ⟨0,0,rfl⟩ ⟨1,0,rfl⟩ (fun _ _ => normOne_mul) ?_ h
  intro p hp hp'
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,v,e⟩ := Nat.Prime.sq_add_sq (show p%4 ≠ 3 by omega)
  exact ⟨u,v,e.symm⟩

theorem square_cases (a : ℕ) :
    (a^2%8 = 0 ∧ a%4 = 0) ∨ (a^2%8 = 1 ∧ a%2 = 1) ∨ (a^2%8 = 4 ∧ a%4 = 2) := by
  rw [Nat.pow_mod]
  have : a%8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases h : a%8 <;> norm_num <;> omega

theorem five_form {m : ℕ} (h : (∃ u v : ℕ, m = u^2 + v^2)) (hm : m%8 = 5) :
    ∃ a b : ℕ, Odd a ∧ Odd b ∧ m = a^2 + (2*b)^2 := by
  obtain ⟨a,b,rfl⟩ := h
  have ha := square_cases a
  have hb := square_cases b
  by_cases e : a%2 = 1
  · exact ⟨a,b/2,Nat.odd_iff.mpr e,Nat.odd_iff.mpr (by omega), by rw [show 2*(b/2)=b by omega]⟩
  · exact ⟨b,a/2,Nat.odd_iff.mpr (by omega),Nat.odd_iff.mpr (by omega),
      by rw [show 2*(a/2)=a by omega, add_comm]⟩

theorem five_product {p q : ℕ} (hp : (∃ u v : ℕ, p = u^2 + v^2)) (hq : (∃ u v : ℕ, q = u^2 + v^2))
    (hp' : p%8 = 5) (hq' : q%8 = 5) : ∃ u z : ℕ, p*q = u^2 + 64*z^2 := by
  obtain ⟨a,b,ha,hb,rfl⟩ := five_form hp hp'
  obtain ⟨c,d,hc,hd,rfl⟩ := five_form hq hq'
  have h₁ := Nat.odd_iff.mp (ha.mul hd)
  have h₂ := Nat.odd_iff.mp (hb.mul hc)
  by_cases h : 4 ∣ a*d+b*c
  · obtain ⟨z,hz⟩ := h
    refine ⟨((a : ℤ)*c-4*b*d).natAbs,z,?_⟩
    zify at hz ⊢
    rw [sq_abs]
    linear_combination 4*(a*d+b*c+4*z) * hz
  · have h' : (4 : ℤ) ∣ (a : ℤ)*d - (b : ℤ)*c := by
      have h₃ : (a : ℤ)*d = ((a*d : ℕ) : ℤ) := by norm_cast
      have h₄ : (b : ℤ)*c = ((b*c : ℕ) : ℤ) := by norm_cast
      rw [h₃,h₄]
      omega
    obtain ⟨z,hz⟩ := h'
    refine ⟨a*c+4*b*d,z.natAbs,?_⟩
    zify
    rw [sq_abs]
    linear_combination 4*(a*d-b*c+4*z) * hz

theorem norm_of_good {N : ℕ} (hn : N%8 = 1) (h : (∃ k b : ℕ, N = k^2*b ∧ ((∀ p : ℕ, p.Prime → p ∣ b → p%8 = 1 ∨ p%8 = 3) ∨ (∀ p : ℕ, p.Prime → p ∣ b → p%8 = 1 ∨ p%8 = 5)))) :
    (∃ u v : ℕ, N = u^2 + 2*v^2) ∨ ∃ u z : ℕ, N = u^2 + 64*z^2 := by
  obtain ⟨k,b,hk,hb⟩ := h
  by_cases h3 : (∀ p : ℕ, p.Prime → p ∣ b → p%8 = 1 ∨ p%8 = 3)
  · rw [hk]
    exact .inl (norm_mul ⟨k,0,by simp⟩ (allowed_norm h3))
  have h5 := hb.resolve_left h3
  push Not at h3
  obtain ⟨p,hp,hd,hp1,_⟩ := h3
  have hp5 := (h5 p hp hd).resolve_left hp1
  obtain ⟨c,rfl⟩ := hd
  have hq : N = p*(k^2*c) := by rw [hk]; ring
  have hq5 : (k^2*c)%8 = 5 := by
    rw [hq, Nat.mul_mod, hp5] at hn
    omega
  have hnp : (∃ u v : ℕ, p = u^2 + v^2) := by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨a,b,e⟩ := Nat.Prime.sq_add_sq (show p%4 ≠ 3 by omega)
    exact ⟨a,b,e.symm⟩
  have hnc : (∃ u v : ℕ, c = u^2 + v^2) := allowed_one fun r hr he => h5 r hr (dvd_mul_of_dvd_right he p)
  rw [hq]
  exact .inr (five_product hnp (normOne_mul ⟨k,0,by simp⟩ hnc) hp5 hq5)

theorem normalized {m : ℕ} (h : (∃ k b : ℕ, (8*m+1) = k^2*b ∧ ((∀ p : ℕ, p.Prime → p ∣ b → p%8 = 1 ∨ p%8 = 3) ∨ (∀ p : ℕ, p.Prime → p ∣ b → p%8 = 1 ∨ p%8 = 5)))) :
    ∃ u z : ℕ, Odd u ∧ (8*m+1 = u^2 + 8*z^2 ∨ 8*m+1 = u^2 + 64*z^2) := by
  rcases norm_of_good (by omega) h with ⟨u,v,e⟩ | ⟨u,v,e⟩
  · have hu := square_cases u
    have hv := square_cases v
    refine ⟨u,v/2,Nat.odd_iff.mpr (by omega),.inl ?_⟩
    nlinarith [show 2*(v/2) = v by omega]
  · have hu := square_cases u
    exact ⟨u,v,Nat.odd_iff.mpr (by omega),.inr e⟩

theorem usable_pair {n x : ℕ} (h : x^4 < n ∧ (∃ k b : ℕ, (8*(n-x^4)+1) = k^2*b ∧ ((∀ p : ℕ, p.Prime → p ∣ b → p%8 = 1 ∨ p%8 = 3) ∨ (∀ p : ℕ, p.Prime → p ∣ b → p%8 = 1 ∨ p%8 = 5))) ∧ (∀ z : ℕ, n-x^4 ≠ z^2) ∧ (∀ z : ℕ, n-x^4 ≠ 8*z^2)) : ∃ y, P n x y := by
  obtain ⟨hx,hg,h₁,h₂⟩ := h
  obtain ⟨u,z,⟨y,rfl⟩,hz⟩ := normalized hg
  have ht := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self y)
  have h' : n-x^4 = y*(y+1)/2 + z^2 ∨ n-x^4 = y*(y+1)/2 + 8*z^2 := by
    rcases hz with hz | hz
    · left
      nlinarith
    · right
      nlinarith
  refine ⟨y,?_,z,by omega⟩
  by_contra! h0
  have : y = 0 := by omega
  subst y
  simp only [zero_mul, Nat.zero_div, zero_add] at h'
  exact h'.elim (h₁ z) (h₂ z)

theorem allowed_residue {b r : ℕ} (hr : r = 3 ∨ r = 5) (h : (∀ p : ℕ, p.Prime → p ∣ b → p%8 = 1 ∨ p%8 = r))
    (hb : b ≠ 0) : b%8 = 1 ∨ b%8 = r := by
  refine allowed_induction (R := fun m => m ≠ 0 → m%8 = 1 ∨ m%8 = r)
    (fun hn => (hn rfl).elim) (fun _ => .inl rfl) ?_ (fun _ _ h _ => h) h hb
  intro m n hm hn hmn
  rw [Nat.mul_mod]
  specialize hm (left_ne_zero_of_mul hmn)
  specialize hn (right_ne_zero_of_mul hmn)
  rcases hr with rfl | rfl <;> rcases hm with hm | hm <;> rcases hn with hn | hn <;>
    rw [hm,hn] <;> decide

theorem squarefree_residue {k b m : ℕ} (he : k^2*b = 8*m+1) :
    0 < k ∧ b%8 = 1 := by
  have hk : ¬ 2 ∣ k := by
    intro h
    have h' := dvd_mul_of_dvd_left (dvd_pow h (show 2 ≠ 0 by decide)) b
    rw [he] at h'
    omega
  have h₁ : k^2%8 = 1 := by have := square_cases k; omega
  have h₂ : (k^2*b)%8 = 1 := by omega
  rw [Nat.mul_mod, h₁, one_mul] at h₂
  omega


/-- A single exceptional prime in the squarefree part is impossible.
The cofactor would have to be in the same residue class as that prime. -/
theorem few_primes {m r k b : ℕ} (hr : r = 3 ∨ r = 5)
    (he : k^2*b = 8*m+1) (hb : Squarefree b)
    (hf : ((8*m+1).primeFactors.filter fun p =>
      (8*m+1).factorization p % 2 = 1 ∧ p%8 ≠ 1 ∧ p%8 ≠ r).card < 2) :
    ∀ p : ℕ, p.Prime → p ∣ b → p%8 = 1 ∨ p%8 = r := by
  let E := (8*m+1).primeFactors.filter fun p =>
    (8*m+1).factorization p % 2 = 1 ∧ p%8 ≠ 1 ∧ p%8 ≠ r
  obtain ⟨hk,h8⟩ := squarefree_residue he
  have inc (p : ℕ) (hp : p.Prime) (hd : p ∣ b) (h1 : p%8 ≠ 1) (h2 : p%8 ≠ r) : p ∈ E := by
    have hd' : p ∣ 8*m+1 := he ▸ dvd_mul_of_dvd_right hd (k^2)
    refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd',by omega⟩,?_,h1,h2⟩
    rw [← he, Nat.factorization_mul (by positivity) hb.ne_zero, Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.factorization_eq_one_of_squarefree hb hp hd]
    omega
  intro p hp hd
  by_contra! hp'
  have hpE := inc p hp hd hp'.1 hp'.2
  obtain ⟨d,hd⟩ := hd
  have hpd : p.Coprime d := (Nat.squarefree_mul_iff.mp (hd ▸ hb : Squarefree (p*d))).1
  have ha : ∀ q : ℕ, q.Prime → q ∣ d → q%8 = 1 ∨ q%8 = r := by
    intro q hq hqd
    by_contra! hq'
    have hqb : q ∣ b := by rw [hd]; exact dvd_mul_of_dvd_right hqd p
    have hqE := inc q hq hqb hq'.1 hq'.2
    have hne := (Nat.coprime_primes hp hq).mp (hpd.of_dvd_right hqd)
    have hlt : 1 < E.card := Finset.one_lt_card.mpr ⟨p,hpE,q,hqE,hne⟩
    exact (Nat.not_lt_of_ge hlt) hf
  rw [hd, Nat.mul_mod] at h8
  have hd8 := allowed_residue hr ha (by intro h; simp [h] at h8)
  rcases hr with rfl | rfl <;> rcases hd8 with h | h <;> rw [h] at h8 <;> omega

theorem sifted_pair {n x r : ℕ} (hr : r = 3 ∨ r = 5) (hx : x^4 < n)
    (h₁ : ∀ z : ℕ, n-x^4 ≠ z^2) (h₂ : ∀ z : ℕ, n-x^4 ≠ 8*z^2)
    (hf : ((8*(n-x^4)+1).primeFactors.filter fun p =>
      (8*(n-x^4)+1).factorization p % 2 = 1 ∧ p%8 ≠ 1 ∧ p%8 ≠ r).card < 2) :
    ∃ y, P n x y := by
  obtain ⟨b,k,_,_,he,hb⟩ := Nat.sq_mul_squarefree_of_pos (by omega : 0 < 8*(n-x^4)+1)
  have hp := few_primes hr he hb hf
  refine usable_pair ⟨hx,⟨k,b,he.symm,?_⟩,h₁,h₂⟩
  rcases hr with rfl | rfl
  · exact .inl hp
  · exact .inr hp

end OMA.R_oeis_a262954_R2
