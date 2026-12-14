import TransProbe6
namespace FourSquareRefinement.Transfer
open Finset Real Weight
open scoped ArithmeticFunction
variable {N M A B X L i j n : ℕ} {f g h r : ArithmeticFunction ℝ}
variable {p q : ℕ} [Fact p.Prime]


lemma at_power (hx : X<p) (h : excludes p X) (hq : IsPrimePow n) (hl : n≤X) :
    probe p false n=1 ∨ (probe p false n= -1 ∧ chi n= -1) := by
  obtain ⟨q,k,hprime,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hq
  have hh := at_prime hx h hprime ((Nat.le_self_pow hk.ne' q).trans hl)
  clear hl hk hq
  rcases hh with he|⟨he,ht⟩
  · left
    induction k with
    | zero => simp [probe_one]
    | succ k ih => rw [pow_succ,probe_mul,ih,he,one_mul]
  suffices h : probe p false (q^k)=1 ∧ chi (q^k)=1 ∨ probe p false (q^k)= -1 ∧ chi (q^k)= -1 by exact h.imp_left And.left
  induction k with
  | zero => simp [probe_one,chi]
  | succ k ih =>
    rw [pow_succ,probe_mul,chi_mul]
    rcases ih with ⟨hi,hu⟩|⟨hi,hu⟩ <;> simp [hi,hu,he,ht]

noncomputable def diff (p : ℕ) [Fact p.Prime] (b : Bool) := kernel (probe p b)-kernel base

lemma diff_val (b : Bool) (n : ℕ) : diff p b n=Λ n*(probe p b n-chi n) := by
  change Λ n*probe p b n-Λ n*chi n=_
  ring

lemma pair (hx : X<p) (h : excludes p X) (hl : n≤X) :
    (∀ b, 0≤diff p b n ∧ diff p b n≤2*Λ n) ∧
    diff p false n+diff p true n=Λ n*(1-chi n) := by
  simp only [diff_val]
  by_cases he : Λ n=0
  · simp [he]
  have hu := ArithmeticFunction.vonMangoldt_nonneg (n:=n)
  have ht : probe p true n=chi n*probe p false n := by simp [probe,phase4]
  have hv := abs_le.mp (chi_abs n)
  rcases at_power hx h (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp he) hl with e|⟨e,hc⟩
  · constructor
    · intro b
      cases b <;> constructor <;> simp only [ht,e,mul_one] <;> nlinarith
    rw [ht,e];ring
  constructor
  · intro b
    cases b <;> simp [ht,e,hc]; linarith
  rw [ht,e,hc];ring

end FourSquareRefinement.Transfer
