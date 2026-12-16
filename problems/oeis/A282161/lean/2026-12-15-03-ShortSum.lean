import CountNorm
namespace A282161.Sum
open Finset
open scoped NumberTheorySymbols

def oddPart (k : ℕ) := if k%2=0 then k/2 else k
def shortSum (m : ℕ) := ∑ d ∈ m.divisors, if d^2< m then chi d else 0

lemma part {k : ℕ} (h₅ : k%5=1 ∨ k%5=4) (h₈ : k%8=5 ∨ k%8=6) :
    R k=R (oddPart k) ∧ chi (oddPart k)=1 ∧
    (∀ d : ℕ, d^2≠oddPart k) ∧ oddPart k ≤ k := by
  have h := symbol_one h₅ h₈
  unfold oddPart
  split
  · have hk : 2*(k/2)=k := by omega
    have ho : Odd (k/2) := Nat.odd_iff.mpr (by omega)
    have hco : Nat.Coprime 2 (k/2) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hr : R 2=1 := by
      have := r_prime Nat.prime_two 1
      rw [pow_one,sum_range_succ,sum_range_one,pow_zero,pow_one,
        show chi 2=0 by norm_num [chi]] at this
      simpa using this
    have hs := r_mul hco
    rw [hk,hr,one_mul] at hs
    have hsym := jacobiSym.mul_right' (-5) (by decide : 2 ≠ 0) (by omega : k/2 ≠ 0)
    rw [hk,h,show J(-5 | 2)=1 by norm_num,one_mul] at hsym
    exact ⟨hs,by rw [chi,if_pos ho,← hsym],fun d => by have := square8 d;omega,by omega⟩
  · exact ⟨rfl,by rw [chi,if_pos (Nat.odd_iff.mpr (by omega)),h],
      fun d => by have := square8 d; omega,le_rfl⟩

lemma complementary {m d : ℕ} (hm : chi m=1) (hd : d ∈ m.divisors) :
    chi (m/d)=chi d := by
  have e := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have h₁ := Nat.pos_of_mem_divisors hd
  have h₂ : 0< m/d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero
    (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)) h₁
  have h := chi_mul h₁.ne' h₂.ne'
  rw [e,hm] at h
  have hsq : (chi d)^2=1 := by
    have hu : IsUnit (chi d) := isUnit_iff_exists_inv.mpr ⟨_,h.symm⟩
    rcases Int.isUnit_iff.mp hu with hh|hh <;> rw [hh] <;> norm_num
  calc
    _ = (chi d)^2*chi (m/d) := by rw [hsq,one_mul]
    _ = _ := by rw [sq,mul_assoc,← h,mul_one]

lemma halve {m : ℕ} (hm : chi m=1) (hns : ∀ d : ℕ, d^2≠m) :
    R m=2*shortSum m := by
  let f := fun d : ℕ => if d^2< m then chi d else 0
  rw [two_mul]
  change R m=(∑ d ∈ m.divisors, f d)+(∑ d ∈ m.divisors, f d)
  conv_rhs => rhs; rw [← Nat.sum_div_divisors m f]
  rw [R,← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  have e := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have h₁ := Nat.pos_of_mem_divisors hd
  have h₂ : 0< m/d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero
    (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)) h₁
  dsimp only [f]
  rw [complementary hm hd]
  have : d≠m/d := by intro h;apply hns d;rw [← h] at e;exact (sq d).trans e
  split_ifs <;> simp
  all_goals
    rcases lt_or_gt_of_ne this with h|h <;> nlinarith
end A282161.Sum
