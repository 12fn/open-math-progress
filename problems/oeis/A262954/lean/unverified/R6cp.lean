import R6co
open OMA.S_oeis_a262954
namespace A262954
namespace Remaining
open Full
open scoped Classical
noncomputable section
variable {n m q N x : ℕ}

def obstruction (n x : ℕ) : Prop :=
  two7 (core n x) ∨ mixed (core n x) ∨ four35 (core n x) ∨
    ∃ t, n-x^4=8*t^2 ∧ SemiFive (value n x)

theorem obs (h : x^4 < n) : obstruction n x ↔ ¬∃ y, P n x y := by
  rw [test_exact_all,and_iff_right h]
  have ht := Full.three_exact (n:=n) (x:=x)
  unfold obstruction
  push Not
  tauto

def covered (n : ℕ) := ∃ x, ∀ u : ℕ, u^4 < n → u ≠ x → obstruction n u

theorem cover (hf : ¬ GoalAt n) : covered n := by
  by_cases he : ∃ x y, P n x y
  · obtain ⟨x,y,h⟩ := he
    refine ⟨x,fun u hu hv => (obs hu).mpr ?_⟩
    rintro ⟨v,hv'⟩
    have hh := (two_iff n).mp ⟨u,v,x,y,hv',h,Or.inl hv⟩
    exact hf ⟨fun _ => by omega,fun _ => by omega⟩
  exact ⟨0,fun u hu _ => (obs hu).mpr fun h => he ⟨u,h⟩⟩

def admissible (n : ℕ) := FourthFree (8*n+1) ∨
  ∃ p d : ℕ, p.Prime ∧ d ∈ special ∧ DivSum.inertBase p d ∧
    (d=0 → p%24=23 ∧ ¬IsSquare (-33:ZMod p)) ∧ 8*n+1 = p^4*(8*d+1)

def joint (q n : ℕ) := (Spectrum.Burst n 1 ∨ Spectrum.Burst n 2) ∧
  (Radius.Shift q n 1 ∨ Radius.Shift q n 2)

theorem combined (q : ℕ) : ∃ N, ∀ n ≥ N, ¬GoalAt n → joint q n := by
  obtain ⟨i,hi⟩ := Spectrum.main
  obtain ⟨j,hj⟩ := Radius.main q
  exact ⟨i+j,fun n hn hf => ⟨hi n (by omega) hf,hj n (by omega) hf⟩⟩

theorem sufficient (hN : ∀ n ≥ N, ¬GoalAt n → joint q n)
    (hfin : ∀ n, 40000000 < n → n < N → admissible n → covered n → Two n)
    (hbig : ∀ n ≥ N, 40000000 < n → admissible n → covered n → ¬joint q n) :
    ∀ n, 0 < n → GoalAt n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases he : n ≤ 40000000
    · exact Pack.million40 hn he
    by_contra hf
    have ha : admissible n := Fourth.least_33 hf ih
    rcases lt_or_ge n N with h|h
    · have ht := (two_iff n).mp (hfin n (by omega) h ha (cover hf))
      exact hf ⟨fun _ => by omega,fun _ => by omega⟩
    exact hbig n h (by omega) ha (cover hf) (hN n h hf)

end
end Remaining

end A262954
