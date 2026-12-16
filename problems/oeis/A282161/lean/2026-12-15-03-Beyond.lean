import Choice
namespace A282161.Sum
open Finset OMA.S_oeis_a282161
open scoped NumberTheorySymbols

lemma small_sign {d : ℕ} (hd : d ≠ 0) (hi : ∀ p : ℕ, Inert p → ¬p ∣ d) : 0 ≤ chi d := by
  induction d using Nat.recOnMul with
  | zero => contradiction
  | one => simp
  | prime p hp =>
    rw [chi]
    split
    · rcases jacobiSym.trichotomy (-5) p with h|h|h
      · omega
      · omega
      exact (hi p ⟨hp,h⟩ (dvd_refl _)).elim
    · exact le_rfl
  | mul a b ih ih' =>
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hd
    rw [chi_mul ha hb]
    exact mul_nonneg (ih ha fun p h e => hi p h (dvd_mul_of_dvd_left e _))
      (ih' hb fun p h e => hi p h (dvd_mul_of_dvd_right e _))

def early (J z : ℕ) := ∑ d ∈ J.divisors, if d ≤ z ∧ d^2 < J then chi d else 0
def late (J z : ℕ) := ∑ d ∈ J.divisors, if z < d ∧ d^2 < J then chi d else 0

lemma cut (J z : ℕ) : early J z+late J z=shortSum J := by
  rw [early,late,shortSum,← sum_add_distrib]
  exact sum_congr rfl (fun d _ => by split_ifs <;> omega)

lemma early_unit {z n M : ℕ} (hz : 1≤z) {v : Mark} (hv : v ∈ screened n M z) :
    1 ≤ early (oddPart (remN n v)) z := by
  classical
  obtain ⟨hv,hp⟩ := mem_filter.mp hv
  obtain ⟨-,-,-,h8,-⟩ := (mem_filter.mp hv).2
  let J := oddPart (remN n v)
  have hJ : 1<J := by unfold J oddPart;split <;> omega
  have hdiv : J ∣ remN n v := by
    unfold J oddPart
    split
    · exact ⟨2,by omega⟩
    exact dvd_refl _
  have hmem : 1 ∈ J.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩
  let f := fun d : ℕ => if d≤z ∧ d^2 < J then chi d else 0
  have h₁ : f 1=1 := by simp [f,hz,hJ]
  rw [← h₁]
  apply single_le_sum _ hmem
  intro d hd
  unfold f
  split
  · rename_i h
    apply small_sign (Nat.pos_of_mem_divisors hd).ne'
    intro p hip he
    have hle := Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) he
    exact hp p (hle.trans h.1) hip (he.trans ((Nat.dvd_of_mem_divisors hd).trans hdiv))
  · exact le_rfl

noncomputable def initial (n M z : ℕ) : ℤ :=
  ∑ v ∈ screened n M z, early (oddPart (remN n v)) z
noncomputable def remainder (n M z : ℕ) : ℤ :=
  ∑ v ∈ screened n M z, late (oddPart (remN n v)) z

lemma initial_units {n M z : ℕ} (hz : 1≤z) : ((screened n M z).card:ℤ) ≤ initial n M z := by
  simpa [initial] using sum_le_sum (s:=screened n M z) (f:=fun _ => (1:ℤ))
    (g:=fun v => early (oddPart (remN n v)) z) (fun _ hv => early_unit hz hv)

lemma initial_lower {n M z : ℕ} (hn : 8388608 ≤ n) (hh : Hard n) (hz : 1≤z)
    (hu : z^16500 ≤ n) : (↑(max 2 (z^2020)):ℤ) ≤ initial n M z :=
  le_trans (by exact_mod_cast abundant hn hh hz hu M) (initial_units hz)

lemma signed_bound {n : ℕ} (hh : Hard n) (M z : ℕ) :
    initial n M z + remainder n M z ≤ (a n:ℤ) := by
  classical
  rw [initial,remainder,← sum_add_distrib]
  simp_rw [cut]
  exact estimate (M:=M) hh _ (fun _ hv => (mem_filter.mp (mem_filter.mp hv).1).2)

lemma scale_exists {n : ℕ} (hn : 0<n) :
    ∃ z : ℕ, 1≤z ∧ z^16500 ≤ n ∧ n < (z+1)^16500 := by
  obtain ⟨z,-,⟨hz,hu⟩,hh⟩ := round_down 1 1 (by decide) (fun x => 1≤x ∧ x^16500 ≤ n)
    ⟨le_rfl,by rw [one_pow];exact hn⟩ n
    (fun x h => (Nat.le_self_pow (by decide) _).trans h.2)
  exact ⟨z,hz,hu,lt_of_not_ge fun e => hh ⟨by omega,e⟩⟩

theorem cancellation {n z : ℕ} (hn : 8388608 ≤ n) (hh : Hard n)
    (hz : 1≤z) (hu : z^16500 ≤ n) (ha : a n ≤ 1) (M : ℕ) :
    remainder n M z ≤ 1-initial n M z ∧ 1-initial n M z ≤ 1-↑(max 2 (z^2020)) := by
  have ha' : (a n:ℤ) ≤ 1 := by exact_mod_cast ha
  exact ⟨by linarith [signed_bound hh M z],sub_le_sub_left (initial_lower hn hh hz hu) _⟩

theorem reduce_cancellation
    (h : ∀ n : ℕ, Critical n → ∀ z : ℕ, 1≤z → z^16500 ≤ n → n < (z+1)^16500 →
      1-initial n modulus z < remainder n modulus z) :
    ∀ n : ℕ, 0 < n → GoalAt n := by
  apply critical_iff.mpr
  intro n hc
  by_contra! ha
  obtain ⟨z,hz,hu,he⟩ := scale_exists (by have := hc.1;omega : 0<n)
  exact (h n hc z hz hu he).not_ge (cancellation hc.1 hc.2.1 hz hu ha modulus).1
end A282161.Sum
