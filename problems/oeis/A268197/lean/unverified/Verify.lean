import Mathlib

/-!
# A268197: Number of ordered ways to write n as w^2 + x^2 + y^2 + z^2 with w*(25*w + 24*x + 48*y + 96*z) a square, where w is a positive integer and x,y,z are nonnegative integers.

Source: https://oeis.org/A268197
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A268197 (Zhi-Wei Sun, May 04 2016), part (i): a(n) > 0
for all n > 0, and a(n) = 1 only for n = 3, 7, 15, 23, 43, 55, 463, 4^k*m (k = 0,1,2,... and m =
1, 31, 34).

Conventions:
* The sequence has offset 1 (data 1, 2, 1, 1, 2, 2, 1, 2, 3, 2, 2, 3, ...). `a n` is the number of
  quadruples (w, x, y, z) of natural numbers with w > 0, n = w^2 + x^2 + y^2 + z^2 and w*(25*w +
  24*x + 48*y + 96*z) a square, exactly as in the OEIS name.
* `a square` is the Mathlib predicate `IsSquare` (0 included).
* Only part (i) of the conjecture is formalized; the other parts are different statements.
* The set of such tuples is finite for every n, so `Set.ncard` is its number of elements.
* The `a(n) = 1 only for` part is rendered literally as an only-if: a(n) = 1 implies that n is one
  of the listed values.
-/

namespace OMA.S_oeis_a268197

/-- The condition in the name of A268197 on a tuple, for a given n. -/
def P (n : ℕ) (w x y z : ℕ) : Prop :=
  0 < w ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = n ∧ IsSquare (w * (25 * w + 24 * x + 48 * y + 96 * z))

/-- A268197: the number of representations of n described in the OEIS name. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}

/-- The conjecture recorded in A268197. -/
theorem main : ∀ n : ℕ, 0 < n → (0 < a n ∧ (a n = 1 →
      n ∈ ({3, 7, 15, 23, 43, 55, 463} : Finset ℕ) ∨
      (∃ k m : ℕ, m ∈ ({1, 31, 34} : Finset ℕ) ∧ n = 4 ^ k * m))) := by
  sorry

end OMA.S_oeis_a268197

namespace A268197
open OMA.S_oeis_a268197

abbrev Quad := ℕ × ℕ × ℕ × ℕ
def solutions (n : ℕ) : Set Quad :=
  {q | P n q.1 q.2.1 q.2.2.1 q.2.2.2}

lemma finite_solutions (n : ℕ) : (solutions n).Finite := by
  apply (Set.finite_Iic ((n, n, n, n) : Quad)).subset
  rintro ⟨w,x,y,z⟩ ⟨_, he, _⟩
  change w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = n at he
  change w ≤ n ∧ x ≤ n ∧ y ≤ n ∧ z ≤ n
  have bound : ∀ b : ℕ, b ≤ b ^ 2 := Nat.le_self_pow (by decide)
  have := bound w
  have := bound x
  have := bound y
  have := bound z
  omega

/-- The (1,2,4) case of Conjecture 4.13(v) in Z.-W. Sun,
    Refining Lagrange's four-square theorem, J. Number Theory 175 (2017). -/
def Sun124 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ w x y z r : ℕ, 0 < w ∧
    n = w^2 + x^2 + y^2 + z^2 ∧ w * (25*w + 24*(x + 2*y + 4*z)) = r^2

lemma positive_iff_sun124 : (∀ n : ℕ, 0 < n → 0 < a n) ↔ Sun124 := by
  constructor
  · intro h n hn
    obtain ⟨⟨w,x,y,z⟩, hw, he, r, hr⟩ := (Set.ncard_pos (finite_solutions n)).mp (h n hn)
    refine ⟨w,x,y,z,r,hw,he.symm,?_⟩
    change w * (25*w + 24*x + 48*y + 96*z) = r * r at hr
    linear_combination hr
  · intro h n hn
    obtain ⟨w,x,y,z,r,hw,he,hr⟩ := h n hn
    apply (Set.ncard_pos (finite_solutions n)).mpr
    refine ⟨(w,x,y,z),hw,he.symm,r,?_⟩
    change w * (25*w + 24*x + 48*y + 96*z) = r * r
    linear_combination hr

def B : Finset ℕ := {3, 7, 15, 23, 43, 55, 463}
def C : Finset ℕ := {1, 31, 34}
def Claim : Prop :=
  ∀ n : ℕ, 0 < n → (0 < a n ∧ (a n = 1 →
      n ∈ B ∨ (∃ k m : ℕ, m ∈ C ∧ n = 4 ^ k * m)))

theorem claim_implies_sun124 (h : Claim) : Sun124 :=
  positive_iff_sun124.mp fun n hn => (h n hn).1

lemma scale_count (m t : ℕ) (ht : 0 < t) : a m ≤ a (t^2*m) := by
  change (solutions m).ncard ≤ (solutions (t^2*m)).ncard
  let f : Quad → Quad := fun q => (t*q.1,t*q.2.1,t*q.2.2.1,t*q.2.2.2)
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_ (finite_solutions _)
  · rintro ⟨w,x,y,z⟩ ⟨hw, he, r, hr⟩
    change 0 < w at hw
    change w^2 + x^2 + y^2 + z^2 = m at he
    change w * (25*w + 24*x + 48*y + 96*z) = r*r at hr
    change P _ (t*w) (t*x) (t*y) (t*z)
    refine ⟨Nat.mul_pos ht hw, ?_, t*r, ?_⟩
    · rw [← he]; ring
    · rw [show t*w * (25*(t*w) + 24*(t*x) + 48*(t*y) + 96*(t*z)) =
        t^2 * (w * (25*w + 24*x + 48*y + 96*z)) by ring, hr]
      ring
  · rintro ⟨w,x,y,z⟩ _ ⟨u,b,c,d⟩ _ h
    simpa only [f, Prod.mk.injEq, Nat.mul_right_inj ht.ne'] using h

lemma exceptional_pos {m : ℕ} (hm : m ∈ B ∪ C) : 0 < a m := by
  apply (Set.ncard_pos (finite_solutions m)).mpr
  simp only [B, C, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl)
  · exact ⟨(1,0,1,1),by decide,by decide,13,by decide⟩
  · exact ⟨(1,1,1,2),by decide,by decide,17,by decide⟩
  · exact ⟨(1,3,2,1),by decide,by decide,17,by decide⟩
  · exact ⟨(3,2,3,1),by decide,by decide,33,by decide⟩
  · exact ⟨(3,3,3,4),by decide,by decide,45,by decide⟩
  · exact ⟨(3,1,6,3),by decide,by decide,45,by decide⟩
  · exact ⟨(3,18,11,3),by decide,by decide,63,by decide⟩
  · exact ⟨(1,0,0,0),by decide,by decide,5,by decide⟩
  · exact ⟨(1,1,2,5),by decide,by decide,25,by decide⟩
  · exact ⟨(1,1,4,4),by decide,by decide,25,by decide⟩

lemma exceptional_four {m : ℕ} (hm : m ∈ B) : 1 < a (4*m) := by
  apply (Set.one_lt_ncard (finite_solutions (4*m))).mpr
  simp only [B, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨(1,1,3,1), ⟨by decide,by decide,17,by decide⟩,
      (2,0,2,2), ⟨by decide,by decide,26,by decide⟩, by decide⟩
  · exact ⟨(1,5,1,1), ⟨by decide,by decide,17,by decide⟩,
      (1,3,3,3), ⟨by decide,by decide,23,by decide⟩, by decide⟩
  · exact ⟨(1,3,7,1), ⟨by decide,by decide,23,by decide⟩,
      (1,7,1,3), ⟨by decide,by decide,23,by decide⟩, by decide⟩
  · exact ⟨(1,3,9,1), ⟨by decide,by decide,25,by decide⟩,
      (3,7,3,5), ⟨by decide,by decide,51,by decide⟩, by decide⟩
  · exact ⟨(1,9,9,3), ⟨by decide,by decide,31,by decide⟩,
      (5,1,5,11), ⟨by decide,by decide,85,by decide⟩, by decide⟩
  · exact ⟨(5,5,11,7), ⟨by decide,by decide,85,by decide⟩,
      (6,2,12,6), ⟨by decide,by decide,90,by decide⟩, by decide⟩
  · exact ⟨(1,25,35,1), ⟨by decide,by decide,49,by decide⟩,
      (1,13,41,1), ⟨by decide,by decide,49,by decide⟩, by decide⟩

lemma exceptional_sqfree {m : ℕ} (hm : m ∈ B ∪ C) : Squarefree m := by
  simp only [B, C, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl) <;> decide +kernel

def Core : Prop := ∀ m : ℕ, 0 < m → Squarefree m → m ∉ B ∪ C → 1 < a m
def PrimeCases : Prop := ∀ m ∈ B ∪ C, ∀ p : ℕ, p.Prime → p ≠ 2 → 1 < a (p^2*m)

lemma scale_two {m s d : ℕ} (hs : 0 < s) (hd : d ∣ s) (h : 1 < a (d^2*m)) :
    1 < a (s^2*m) := by
  obtain ⟨t, rfl⟩ := hd
  have ht : 0 < t := Nat.pos_of_ne_zero fun ht => by simp [ht] at hs
  rw [show (d*t)^2*m = t^2*(d^2*m) by ring]
  exact h.trans_le (scale_count _ _ ht)
lemma core_of_claim (h : Claim) : Core := by
  intro m hm hsf hout
  obtain ⟨hpos,hclass⟩ := h m hm
  by_contra! hle
  rcases hclass (by omega) with hb|⟨k,c,hc,rfl⟩
  · exact hout (Finset.mem_union_left _ hb)
  cases k with
  | zero => exact hout (Finset.mem_union_right _ (by simpa using hc))
  | succ k =>
    have hd : 2*2 ∣ 4^(k+1)*c := by
      rw [pow_succ', mul_assoc]
      exact dvd_mul_right 4 _
    exact (by decide : (2 : ℕ) ≠ 1) (Nat.isUnit_iff.mp (hsf 2 hd))

lemma primeCases_of_claim (h : Claim) : PrimeCases := by
  intro m hm p hp hp2
  have hm0 := (exceptional_sqfree hm).ne_zero
  have hp0 := hp.ne_zero
  obtain ⟨hpos,hclass⟩ := h (p^2*m) (by positivity)
  by_contra! hle
  have hd : p*p ∣ p^2*m := by rw [sq]; exact dvd_mul_right _ _
  rcases hclass (by omega) with hb|⟨k,c,hc,he⟩
  · have hf := exceptional_sqfree (Finset.mem_union_left C hb)
    exact hp.ne_one (Nat.isUnit_iff.mp (hf p hd))
  · have hcop : p.Coprime 4 := hp.coprime_iff_not_dvd.mpr fun hd4 =>
      hp2 (((Nat.dvd_prime Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (m := 2) (n := 2) hd4)).resolve_left hp.ne_one)
    rw [he] at hd
    have hcop' : (p*p).Coprime (4^k) := by
      rw [← sq]
      exact (hcop.pow_left 2).pow_right k
    have hf := exceptional_sqfree (Finset.mem_union_right B hc)
    exact hp.ne_one (Nat.isUnit_iff.mp (hf p (hcop'.dvd_of_dvd_mul_left hd)))

lemma claim_of_core_prime (hcore : Core) (hprime : PrimeCases) : Claim := by
  intro n hn
  obtain ⟨m,s,rfl,hsq⟩ := Nat.sq_mul_squarefree n
  have hs : 0 < s := Nat.pos_of_ne_zero fun hs => by simp [hs] at hn
  have hm := Nat.pos_of_ne_zero hsq.ne_zero
  have hsc := scale_count m s hs
  by_cases he : m ∈ B ∪ C
  · refine ⟨(exceptional_pos he).trans_le hsc, fun h1 => ?_⟩
    obtain ⟨k,u,hu,hdec⟩ := Nat.exists_eq_two_pow_mul_odd hs.ne'
    by_cases hu1 : u = 1
    · rw [hu1, mul_one] at hdec
      rcases Finset.mem_union.mp he with hb | hc
      · cases k with
        | zero => left; simpa [hdec] using hb
        | succ k =>
          have hd : 2 ∣ s := hdec.symm ▸ dvd_pow_self 2 (Nat.succ_ne_zero k)
          have := scale_two hs hd (exceptional_four hb)
          omega
      · right
        refine ⟨k,m,hc,?_⟩
        rw [hdec, ← pow_mul, mul_comm k, pow_mul]
        rfl
    · obtain ⟨p,hp,hpu⟩ := Nat.exists_prime_and_dvd hu1
      have hp2 : p ≠ 2 := by
        rintro rfl
        have := Nat.odd_iff.mp hu
        omega
      have hd : p ∣ s := hdec.symm ▸ dvd_mul_of_dvd_right hpu _
      have := scale_two hs hd (hprime m he p hp hp2)
      omega
  · have := (hcore m hm hsq he).trans_le hsc
    exact ⟨by omega,fun _ => by omega⟩

theorem claim_iff : Claim ↔ Core ∧ PrimeCases :=
  ⟨fun h => ⟨core_of_claim h, primeCases_of_claim h⟩, fun h => claim_of_core_prime h.1 h.2⟩

theorem core_implies_sun124 (hcore : Core) : Sun124 := by
  apply positive_iff_sun124.mp
  intro n hn
  obtain ⟨m,s,rfl,hsq⟩ := Nat.sq_mul_squarefree n
  have hs : 0 < s := Nat.pos_of_ne_zero fun hs => by simp [hs] at hn
  apply lt_of_lt_of_le _ (scale_count m s hs)
  by_cases he : m ∈ B ∪ C
  · exact exceptional_pos he
  · exact Nat.zero_lt_one.trans (hcore m (Nat.pos_of_ne_zero hsq.ne_zero) hsq he)

end A268197

example : (type_of% @OMA.S_oeis_a268197.main) ↔ A268197.Core ∧ A268197.PrimeCases :=
  A268197.claim_iff

theorem implication : (type_of% @OMA.S_oeis_a268197.main) → A268197.Sun124 :=
  A268197.claim_implies_sun124

#print axioms implication
#print axioms A268197.claim_iff
#print axioms A268197.core_implies_sun124
