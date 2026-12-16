import SmallR
namespace A282161.Sum
open scoped NumberTheorySymbols
open Finset OMA.S_oeis_a282161

lemma bad_blocked {k : ℕ} (hk : 0<k) (hc : chi k=1) (hb : BadExp k) : Blocked k := by
  have hj : J(-5 | k)=1 := by unfold chi at hc;split at hc <;> omega
  obtain ⟨p,hp,hodd⟩ := hb
  obtain ⟨q,g,rfl,hq⟩ := Nat.sq_mul_squarefree k
  have hg : g≠0 := by intro h; simp [h] at hk
  have hd : p ∣ q := by
    by_contra h
    rw [Nat.factorization_mul (pow_ne_zero _ hg) hq.ne_zero,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h,Nat.factorization_pow,Finsupp.smul_apply,
      smul_eq_mul,add_zero,Nat.odd_iff] at hodd
    omega
  have hqj : J(-5 | q) = 1 := by
    rw [jacobiSym.mul_right' _ (pow_ne_zero _ hg) hq.ne_zero,jacobiSym.pow_right] at hj
    rcases jacobiSym.trichotomy (-5) g with h|h|h <;> simp [h] at hj <;> assumption
  obtain ⟨u,v,hu,hv,hne,he⟩ := two_bad_primes hq hqj (fun h => no_inert_root h hp hd)
  exact ⟨g,q,u,v,rfl,hq,hu,hv,hne,he⟩

def oddRem (n : ℕ) (v : Mark) := oddPart (remN n v)

lemma row_data {n M : ℕ} {v : Mark} (h : kept n M v) :
    1<oddRem n v ∧ chi (oddRem n v)=1 ∧ Odd (oddRem n v) ∧ ¬5 ∣ oddRem n v ∧
    R (oddRem n v)=2*shortSum (oddRem n v) ∧ oddRem n v ∣ remN n v := by
  obtain ⟨-,-,h₅,h₈,-⟩ := h
  obtain ⟨-,hc,hn,-⟩ := part h₅ h₈
  unfold oddRem
  refine ⟨?_,hc,?_,?_,halve hc hn,?_⟩
  · unfold oddPart;split <;>omega
  · rw [Nat.odd_iff];unfold oddPart;split <;>omega
  · unfold oddPart;split <;>omega
  · unfold oddPart;split
    · exact ⟨2,by omega⟩
    exact dvd_refl _

lemma unblocked {n M : ℕ} {v : Mark} (h : kept n M v) (hb : ¬Blocked (oddRem n v)) :
    1 ≤ shortSum (oddRem n v) := by
  obtain ⟨hk,hc,ho,h₅,he,-⟩ := row_data h
  have h₀ := (label_count h₅).1
  have hne : R (oddRem n v) ≠ 0 :=
    fun e => hb (bad_blocked (by omega) hc ((classify ho h₅).1 e))
  omega

noncomputable def viable (n M z : ℕ) : Finset Mark := by
  classical
  exact (screened n M z).filter (fun v => ¬Blocked (oddRem n v))

lemma viable_bound {n : ℕ} (hh : Hard n) (M z : ℕ) : (viable n M z).card ≤ a n := by
  classical
  have hmem : ∀ v ∈ viable n M z, kept n M v := by
    intro v h
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).2
  have h := estimate hh _ hmem
  have hl : (∑ _v ∈ viable n M z, (1:ℤ)) ≤ (a n:ℤ) :=
    le_trans (sum_le_sum fun v hv => unblocked (hmem v hv) (mem_filter.mp hv).2) h
  simpa using hl

lemma unique_shape {n M : ℕ} (hh : Hard n) (ha : a n ≤ 1)
    {v : Mark} (h : kept n M v) (hb : ¬Blocked (oddRem n v)) : Single (oddRem n v) := by
  have h' := estimate hh {v} (M:=M) (by simpa)
  rw [sum_singleton] at h'
  change shortSum (oddRem n v) ≤ (a n : ℤ) at h'
  obtain ⟨-,-,ho,h₅,he,-⟩ := row_data h
  have h₁ := unblocked h hb
  exact (classify ho h₅).2.2 (by omega)

theorem profile {n z : ℕ} (hn : 8388608 ≤ n) (hh : Hard n)
    (hz : 1≤z) (hu : z^16500 ≤ n) (ha : a n ≤ 1) (M : ℕ) :
    max 2 (z^2020) ≤ (screened n M z).card ∧ (viable n M z).card ≤ 1 ∧
    ∀ v ∈ screened n M z, (v ∈ viable n M z ∧ Single (oddRem n v)) ∨
      ∃ g q p r, oddRem n v=g^2*q ∧ Squarefree q ∧
        Inert p ∧ Inert r ∧ p ≠ r ∧ p*r ∣ q ∧ z<p ∧ z<r := by
  classical
  refine ⟨abundant hn hh hz hu M,(viable_bound hh M z).trans ha,?_⟩
  intro v hv
  obtain ⟨h,hp⟩ := mem_filter.mp hv
  have he := (mem_filter.mp h).2
  by_cases hb : Blocked (oddRem n v)
  · obtain ⟨g,q,p,r,hg,hq,h₁,h₂,hne,hd⟩ := hb
    have hdiv := (row_data he).2.2.2.2.2
    rw [hg] at hdiv
    have hpr := (dvd_mul_of_dvd_right hd (g^2)).trans hdiv
    exact .inr ⟨g,q,p,r,hg,hq,h₁,h₂,hne,hd,
      lt_of_not_ge (fun h => hp p h h₁ ((dvd_mul_right _ _).trans hpr)),
      lt_of_not_ge (fun h => hp r h h₂ ((dvd_mul_left _ _).trans hpr))⟩
  exact .inl ⟨mem_filter.mpr ⟨hv,hb⟩,unique_shape hh ha he hb⟩
end A282161.Sum
