import Single
open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

variable {n x : ℕ}
open Remaining

def emptyCase (n : ℕ) := ∀ x : ℕ, x^4<n → obstruction n x
def loneCase (n : ℕ) := ∃ x : ℕ, x^4<n ∧ singleton (n-x^4) ∧
    ∀ u : ℕ, u^4<n → u ≠ x → obstruction n u

theorem none_iff : OMA.S_oeis_a262954.a n = 0 ↔ emptyCase n := by
  rw [← atX_sum,Finset.sum_eq_zero_iff_of_nonneg (by intros; omega)]
  exact ⟨fun h x hx => (zero_at hx).mp (h x (index_iff.mpr hx)),
    fun h x hx => (zero_at (index_iff.mp hx)).mpr (h x (index_iff.mp hx))⟩

theorem lone_iff : OMA.S_oeis_a262954.a n = 1 ↔ loneCase n := by
  have he (x : ℕ) (hx : x^4<n) (hu : ∀ u : ℕ, u^4<n → u ≠ x → obstruction n u) :
      OMA.S_oeis_a262954.a n = (atX n x).ncard := by
    rw [← atX_sum]
    exact sum_eq_single_of_mem x (index_iff.mpr hx)
      fun u h hne => (zero_at (index_iff.mp h)).mpr (hu u (index_iff.mp h) hne)
  constructor
  · intro ha
    have hh : ¬emptyCase n := fun h => by have := none_iff.mpr h; omega
    unfold emptyCase at hh
    push Not at hh
    obtain ⟨x,hx,h⟩ := hh
    have hu (u : ℕ) (hv : u^4<n) (hd : u ≠ x) : obstruction n u := by
      by_contra hz
      have h₁ := mt (zero_at hx).mp h
      have h₂ := mt (zero_at hv).mp hz
      have ht : (atX n u).ncard + (atX n x).ncard ≤ OMA.S_oeis_a262954.a n := by
        rw [← atX_sum]
        have hsub : ({u,x} : Finset ℕ) ⊆ indices n := by
          intro z hz
          rcases mem_insert.mp hz with rfl|hz
          · exact index_iff.mpr hv
          rwa [mem_singleton.mp hz,index_iff]
        simpa [hd] using sum_le_sum_of_subset_of_nonneg (f:=fun t => (atX n t).ncard)
          hsub (by intros;omega)
      omega
    exact ⟨x,hx,(one_at hx).mp ((he x hx hu).symm.trans ha),hu⟩
  · rintro ⟨x,hx,hh,hu⟩
    exact (he x hx hu).trans ((one_at hx).mpr hh)

theorem failure_iff (hn : 51334 < n) : ¬GoalAt n ↔ emptyCase n ∨ loneCase n := by
  have h : n ∉ exceptions := by
    simp only [exceptions,mem_insert,mem_singleton]
    omega
  rw [← none_iff,← lone_iff,GoalAt]
  simp [h,show 0<n by omega]
  omega

theorem equivalent :
    (∀ n : ℕ, 3000 < n → GoalAt n) ↔
    ∀ n : ℕ, 40000000 < n → admissible n → ¬(emptyCase n ∨ loneCase n) := by
  constructor
  · intro h n hn _
    exact fun he => (failure_iff (by omega)).mpr he (h n (by omega))
  intro h n
  suffices ∀ t : ℕ, 0<t → GoalAt t from fun ht => this n (by omega)
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    by_cases hb : t ≤ 40000000
    · exact Pack.million40 ht hb
    by_contra hf
    exact h t (by omega) (Fourth.least_33 hf ih) ((failure_iff (by omega)).mp hf)
end A262954.Twist
