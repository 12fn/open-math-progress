import Remove
namespace A282161.Sum
open scoped NumberTheorySymbols
open Finset

def chi (d : ℕ) : ℤ := if Odd d then J(-5 | d) else 0
def R (k : ℕ) : ℤ := ∑ d ∈ k.divisors, chi d

lemma chi_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    chi (m*n) = chi m*chi n := by
  simp only [chi,Nat.odd_mul,jacobiSym.mul_right' (-5) hm hn]
  split_ifs <;> simp_all

@[simp] lemma chi_one : chi 1=1 := by norm_num [chi]

lemma chi_pow {p : ℕ} (hp : p.Prime) (i : ℕ) : chi (p^i)=chi p^i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ,pow_succ,chi_mul (pow_ne_zero _ hp.ne_zero) hp.ne_zero,ih]

lemma r_mul {m n : ℕ} (hc : m.Coprime n) : R (m*n)=R m*R n := by
  rw [R,hc.divisors_mul,sum_map]
  have h : ∀ v : ↥(m.divisors ×ˢ n.divisors), chi (v.val.1*v.val.2)=chi v.val.1*chi v.val.2 := by
    intro v
    obtain ⟨ha,hb⟩ := mem_product.mp v.property
    exact chi_mul (Nat.pos_of_mem_divisors ha).ne' (Nat.pos_of_mem_divisors hb).ne'
  rw [R,R,sum_mul_sum,← sum_product (f:=fun v : ℕ × ℕ => chi v.1*chi v.2),← sum_attach (m.divisors ×ˢ n.divisors)
    (fun v => chi v.1*chi v.2)]
  exact sum_congr rfl (fun v _ => h v)

@[simp] lemma r_one : R 1 = 1 := by simp [R]

lemma r_prime {p : ℕ} (hp : p.Prime) (e : ℕ) :
    R (p^e)=∑ i ∈ range (e+1), (chi p)^i := by
  rw [R,Nat.sum_divisors_prime_pow hp]
  exact sum_congr rfl fun i _ => chi_pow hp i

lemma prime_step {p : ℕ} (hp : p.Prime) (h5 : p ≠ 5) (e : ℕ) :
    R (p^(e+2))=R (p^e)+(if p=2 then 0 else 1+chi p) := by
  rw [r_prime hp,r_prime hp,sum_range_succ _ (e+2),sum_range_succ _ (e+1)]
  split
  · subst p
    have : chi 2=0 := by norm_num [chi]
    simp [this]
  rename_i h
  have hzero : J(-5 | p) ≠ 0 := jacobiSym.ne_zero (by
    change Nat.gcd 5 p=1
    exact (Nat.coprime_primes (by decide : Nat.Prime 5) hp).mpr (Ne.symm h5))
  have hc : chi p=1 ∨ chi p= -1 := by
    rw [chi,if_pos (hp.odd_of_ne_two h)]
    exact (jacobiSym.trichotomy (-5) p).resolve_left hzero
  rw [pow_succ _ (e+1)]
  rcases hc with hc|hc <;> rw [hc] <;> simp ; ring
end A282161.Sum
