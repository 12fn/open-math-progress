import Lines
namespace A282161.Sum
open Finset OMA.S_oeis_a282161
open scoped NumberTheorySymbols

def weigh (r : ℕ) : ℤ :=
  if r=1 ∨ r=3 ∨ r=7 ∨ r=9 then 1 else if r=11 ∨ r=13 ∨ r=17 ∨ r=19 then -1 else 0

lemma chi_mod (d : ℕ) : chi d=weigh (d%20) := by
  have h := Nat.mod_lt d (by decide : 0<20)
  unfold chi
  split
  · rename_i ho
    rw [jacobiSym.mod_right (-5) ho]
    change J(-5 | d%20) = weigh (d%20)
    rw [Nat.odd_iff] at ho
    interval_cases he : d%20 <;> first | omega | norm_num [weigh]
  · rename_i h
    rw [Nat.odd_iff] at h
    unfold weigh
    split_ifs <;> omega

def inRow (J d : ℕ) : Prop := d ∣ J ∧ d^2<J
instance (J d : ℕ) : Decidable (inRow J d) := by unfold inRow; infer_instance

lemma row_sum {J B : ℕ} (hj : 0<J) (hjb : J≤B) :
    shortSum J = ∑ d ∈ Icc 1 B.sqrt, if inRow J d then weigh (d%20) else 0 := by
  let S := J.divisors.filter (fun d => d^2<J)
  let T := (Icc 1 B.sqrt).filter (inRow J)
  have h : S=T := by
    ext d
    simp only [S,T,mem_filter,mem_Icc,inRow]
    constructor
    · rintro ⟨hd,h⟩
      exact ⟨⟨Nat.pos_of_mem_divisors hd,Nat.le_sqrt.mpr (by rw [← sq];omega)⟩,
        Nat.dvd_of_mem_divisors hd,h⟩
    · rintro ⟨-,hd,h⟩
      exact ⟨Nat.mem_divisors.mpr ⟨hd,hj.ne'⟩,h⟩
  rw [shortSum,← sum_filter,← sum_filter]
  exact sum_congr h (fun d _ => chi_mod d)

noncomputable def freq (n M d : ℕ) : ℕ :=
  ((lines n M).filter (fun v => inRow (oddPart (remN n v)) d)).card

noncomputable def balance (n M : ℕ) : ℤ :=
  ∑ d ∈ Icc 1 (5*n).sqrt, weigh (d%20)*(freq n M d:ℤ)

theorem rearrange (n M : ℕ) :
    balance n M = ∑ v ∈ lines n M, shortSum (oddPart (remN n v)) := by
  classical
  unfold balance
  have h (d : ℕ) : weigh (d%20)*(freq n M d:ℤ) =
      ∑ v ∈ lines n M, if inRow (oddPart (remN n v)) d then weigh (d%20) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,freq]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro v hv
  obtain ⟨-,-,h5,h8,-⟩ := (mem_filter.mp hv).2
  have hl := (part h5 h8).2.2.2
  apply Eq.symm
  apply row_sum
  · unfold oddPart;split <;> omega
  · exact hl.trans (Nat.sub_le _ _)

theorem lower {n : ℕ} (hh : Hard n) (M : ℕ) : balance n M ≤ (a n:ℤ) := by
  classical
  rw [rearrange]
  exact estimate hh _ (fun _ hv => (mem_filter.mp hv).2)

def modulus := 64*9*7*11*13*17*19

theorem reduce_balance (h : ∀ n : ℕ, Critical n → 2 ≤ balance n modulus) :
    ∀ n : ℕ, 0 < n → GoalAt n := by
  apply critical_iff.mpr
  intro n hn
  have := (h n hn).trans (lower hn.2.1 modulus)
  omega
end A282161.Sum
