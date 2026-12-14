import Half
open Finset OMA.S_oeis_a268298
namespace A268298

lemma not_power_three {k M : ℕ} (hM : 1 < M) (h3 : ¬3 ∣ M) :
    ¬ ∃ i : ℕ, 3^k*M=3^i := by
  rintro ⟨i,hi⟩
  have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
  have hd : M ∣ 3^i := hi ▸ dvd_mul_left M (3^k)
  exact hM.ne' ((hc.pow_right i).eq_one_of_dvd hd)

/-- Restrictions on the factors of any putative counterexample. -/
structure Candidate (k M : ℕ) : Prop where
  nontrivial : 1 < M
  three_free : ¬3 ∣ M
  large : 1000 < 3^k*M
  composite : ¬M.Prime
  low : 2*3^(k+1) < 5*M
  odd_low : Odd M → 3^(k+1) < M
  four_low : 4 ∣ M → 8*3^(k+1) < 5*M
  eight_low : 8 ∣ M → 4*3^(k+1) < M
  odd_factors : Odd M → closePair (3^(k+1)) M ∨ crossing (3^(k+1)) M
  least_factor : 20 ≤ M.minFac →
    (2*M < 3*3^(k+1) ∧ 3^(k+1) < M) ∨ 2*3^(k+1)*M.minFac^2 < 3*M
  dense : ∃ f g : ℕ, f*g=M ∧ 1 < f ∧ 3^(k+1)*M < 9*(min (3^(k+1)*g) f)^2
  proper : 3*3^(k+1) ≤ 2*M → cutoff (3^(k+1)) M < M/M.minFac
  no_isolated_three : 3^(k+1) ∣ M+1 → (3^(k+1))^2 ≤ M+1
  pure : ∀ p r : ℕ, p.Prime → 0 < r → M=p^r →
    p ≠ 2 ∧ 3 ≤ r ∧ 2*p^3 < 3*3^(k+1) ∧
      (20 ≤ p → ∃ b m : ℕ, r=b+2*m ∧ 2*3^(k+1)<3*p^b ∧ 2*p^b<3*3^(k+1))
  two_primes : ∀ p q : ℕ, p.Prime → q.Prime → p < q → M=p*q →
    1 ≤ k ∧ p ≠ 2 ∧ (20 ≤ p → (2*(p*q) < 3*3^(k+1) ∧ 3^(k+1) < p*q) ∨
      (2*3^(k+1)*p < 3*q ∧ 2*q < 3*(3^(k+1)*p)))
  small_left : k=0 → ∀ p r L : ℕ, p.Prime → (L=2 ∨ L=5 ∨ L=7) → M ≠ L*p^r
  large_factor : ∀ p L : ℕ, p.Prime → M=L*p → 2*p < 5*(3^(k+1)*L)
  lucas : ∀ p r L : ℕ, p.Prime → Odd p → L.Coprime p → 0 < r → M=L*p^r →
    (p:ℤ) ∣ reduced (p^r) (3^(k+1)) L
  no_isolated : ∀ p r L : ℕ, p.Prime → p ≠ 2 → L.Coprime p → 0 < r → M=L*p^r →
    p^r ∣ 3^(k+1)*L+1 → (p^r)^2 ≤ 3^(k+1)*L+1
  odd_factor : ∀ p s L : ℕ, p.Prime → 0 < s → M=L*p^(2*s+1) → p ≤ 3^(k+1)*L
  even_factor : ∀ p s L : ℕ, p.Prime → L.Coprime p → 0 < s → M=L*p^(2*s) →
    (∀ f ∈ L.divisors, avoids p s f ∧ avoids p s (3^(k+1)*f)) →
      (p:ℤ) ∣ central (3^(k+1)) L
  even_deep : ∀ p s L : ℕ, p.Prime → 2 ≤ s → M=L*p^(2*s) → 3^(k+1)*L < p →
    (p:ℤ)^2 ∣ central (3^(k+1)) L + p*((↑(3^(k+1) : ℕ) - 1) * ↑(∑ f ∈ L.divisors, f))

  endpoints : ∀ p r L s : ℕ, p.Prime → L.Coprime p → M=L*p^(r+2) →
    0 < s → 2*s ≤ r+3 → (p:ℤ)^s ∣ boundary p (r+2) (3^(k+1)) L
  lifted : ∀ p h i L : ℕ, p.Prime → L.Coprime p → M=L*p^(h+2*i+2) →
    (p:ℤ)^(h+2+i) ∣ (p:ℤ)^i * interior p h (3^(k+1)) L + boundary p (h+2*i+2) (3^(k+1)) L
  simple_factor : ∀ p L : ℕ, p.Prime → Odd p → L.Coprime p → M=L*p →
    (p:ℤ)^2 ∣ combined p (3^(k+1)) L
  paired_signs : ∀ f g D l : ℕ, 1 < f → 0 < g → f*g=M →
    min (3^(k+1)*g) f=D → 3^(k+1)*M=D*l → 3 ≤ D → 3*D ≤ 2*l →
    ∃ x y : ℕ, 1 < x ∧ 0 < y ∧ x*y=M ∧ G (3^(k+1)*y) x * G (3^(k+1)*g) f < 0 ∧
      cutoff D l < min (3^(k+1)*y) x

lemma candidate_of_eq {k M : ℕ} (hM : 1 < M) (h3 : ¬3 ∣ M) (he : a (3^k*M)=1) :
    Candidate k M := by
  have hM0 : 0 < M := by omega
  have hnp : ¬M.Prime := by
    intro hp
    exact prime_cofactor hp (fun h => h3 (by rw [h])) k he
  have ht3 : 3 ∣ 3^(k+1) := dvd_pow_self _ (by omega)
  have pos {L d : ℕ} (hh : M=L*d) : 0 < L := by
    by_contra! h;rw [show L=0 by omega,zero_mul] at hh;omega
  have cop {L d : ℕ} (hh : M=L*d) : ¬3 ∣ L := fun hd => h3 (hh.symm ▸ dvd_mul_of_dvd_left hd d)
  refine ⟨hM,h3,?_,hnp,?_,?_,?_,?_,fun ho => odd_crossing hM ho h3 he,
    fun hd => rough_window hM h3 hd he,?_,proper_required h3 he,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · by_contra! hu
    exact not_power_three hM h3 ((checked_prefix (by positivity) hu).mp he)
  · exact lt_of_not_ge fun h => high_cofactor_gap hM h3 h he
  · intro ho
    rcases lt_trichotomy (3^(k+1)) M with h|h|h
    · exact h
    · exact (h3 (h ▸ ht3)).elim
    · exact (high_odd hM h3 ho h he).elim
  · intro hd
    exact lt_of_not_ge fun h => (high_four hM0 h3 hd h).ne he
  · intro hd
    exact lt_of_not_ge fun h => (high_eight hM0 h3 hd h).ne he
  · by_contra! hn
    exact sparse hM h3 hn he
  · intro hd
    by_contra! hh
    have h := isolated_three hM0 h3 hd hh
    rw [he] at h
    exact (by decide : ¬ (1:ℤ) ≡ 0 [ZMOD 3]) h
  · intro p r hp hr hx
    have hp3 : p ≠ 3 := by
      intro h;apply h3;rw [hx,h];exact dvd_pow_self _ hr.ne'
    rw [hx] at he
    have hr3 : 3 ≤ r := by
      by_contra! h
      interval_cases r
      · rw [pow_one] at he;exact prime_cofactor hp hp3 k he
      · exact cofactor_prime_square hp hp3 k he
    exact ⟨fun h => cofactor_power_two k (r-1) (by rwa [Nat.sub_add_cancel hr,← h]),
      hr3,lt_of_not_ge fun h => cofactor_cubic hp hp3 hr h he,
      fun h => (pure_window hp h hr3 he).2⟩
  · intro p q hp hq hpq hx
    have hp3 : p ≠ 3 := fun h => cop hx (by rw [h])
    have hq3 : q ≠ 3 := fun h => h3 (by rw [hx,h];exact dvd_mul_left _ _)
    rw [hx] at he
    have hk : 1 ≤ k := by
      by_contra! h
      rw [show k=0 by omega,pow_zero,one_mul] at he
      exact semiprime hp hq hp3 hq3 hpq he
    refine ⟨hk,?_,fun h => (semiprime_window hp hq h hpq he).2⟩
    intro h
    rw [h] at he
    have h5 : 5 ≤ q := by
      obtain ⟨v,hv⟩ := hq.odd_of_ne_two (by omega)
      omega
    exact cofactor_twice_prime hq h5 k he
  · intro hk p r L hp hL hx
    rw [hk,pow_zero,one_mul,hx] at he
    by_cases h : p=3
    · cases r with
      | zero =>
        rw [pow_zero,mul_one] at hx
        apply hnp
        rcases hL with rfl|rfl|rfl <;> rw [hx] <;> decide
      | succ r =>
        apply h3
        rw [hx,h];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    rcases hL with rfl|hL
    · exact twice_prime_power hp h r he
    · exact small_cofactor_power hp h hL r he
  · intro p L hp hx
    exact lt_of_not_ge fun h => large_prime_gap hp (pos hx) (by rwa [← hx]) h (by rwa [← hx])
  · intro p r L hp ho hc hr hx
    exact lucas_obstruction hp ho hc (pos hx) (by rwa [← hx]) hr (by rwa [← hx])
  · intro p r L hp hp2 hc hr hx hd
    by_contra! h
    have hh := isolated_prime hp hp2 hc (pos hx) (by rwa [← hx]) hr hd h
    rw [← hx,he,Int.modEq_iff_dvd,show (2:ℤ)-1=1 by norm_num] at hh
    exact hp.not_dvd_one (by exact_mod_cast hh)
  · intro p s L hp hs hx
    exact le_of_not_gt fun h => odd_large_prime hp hs (pos hx) (cop hx) h (by rwa [← hx])
  · intro p s L hp hc hs hx hv
    exact even_general hp hc (pos hx) (by rwa [← hx]) hs hv (by rwa [← hx])
  · intro p s L hp hs hx hh
    exact deep_obstruction hp hs (pos hx) (cop hx) hh (by rwa [← hx])

  · intro p r L s hp hc hx hs hr
    exact endpoint_half hp hc (pos hx) (by rwa [← hx]) hs hr (by rwa [← hx])
  · intro p h i L hp hc hx
    exact boundary_obstruction hp hc (pos hx) (by rwa [← hx]) (by rwa [← hx])
  · intro p L hp ho hc hx
    exact combined_obstruction hp ho hc (pos hx) (by rwa [← hx]) (by rwa [← hx])
  · intro f g D l hf hg heq hd hp hd3 hl
    exact opposition h3 he hf hg heq hd hp hd3 hl

/-- The remaining nonvanishing problem on the reduced set of factors. -/
def Remaining : Prop :=
  ∀ k M : ℕ, Candidate k M →
    ∑ z ∈ M.divisorsAntidiagonal, G (3^(k+1)*z.2) z.1 ≠ 0

theorem reduced_iff :
    (∀ n : ℕ, 0 < n → (a n = 1 ↔ ∃ k : ℕ, n = 3 ^ k)) ↔ Remaining := by
  constructor
  · intro h k M hc
    have hp : 0 < M := lt_trans Nat.zero_lt_one hc.nontrivial
    rw [← residual hp hc.three_free]
    exact sub_ne_zero.mpr fun he => not_power_three hc.nontrivial hc.three_free
      ((h _ (by positivity)).mp he)
  · intro h n hn
    constructor
    · intro he
      obtain ⟨k,M,h3,hnM⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 3 (by decide)
      by_cases hM : M=1
      · exact ⟨k,by rw [hnM,hM,mul_one]⟩
      have hM0 : 0 < M := Nat.pos_of_ne_zero (fun hx => h3 (by rw [hx];simp))
      rw [hnM] at he
      have hc := candidate_of_eq (by omega : 1 < M) h3 he
      exact (h k M hc (by rw [← residual hM0 h3,he,sub_self])).elim
    · rintro ⟨k,rfl⟩
      exact power_three _

theorem outside_candidates {k M : ℕ} (hM : 0 < M) (h3 : ¬3 ∣ M) (hc : ¬Candidate k M) :
    a (3^k*M)=1 ↔ ∃ j : ℕ, 3^k*M=3^j := by
  constructor
  · intro he
    by_cases h : M=1
    · exact ⟨k,by rw [h,mul_one]⟩
    exact (hc (candidate_of_eq (by omega) h3 he)).elim
  · rintro ⟨j,hj⟩
    rw [hj]
    exact power_three _
#print axioms reduced_iff
#print axioms outside_candidates
