import RayBound
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


def Quartet (s : Multiset ℕ) := ∀ e ∈ s, 1 ≤ e ∧ e ≤ 4

lemma Quartet.cons {a : ℕ} {s : Multiset ℕ} (h : Quartet (a ::ₘ s)) :
    (1 ≤ a ∧ a ≤ 4) ∧ Quartet s :=
  ⟨h _ (Multiset.mem_cons_self _ _),fun _ he => h _ (Multiset.mem_cons_of_mem he)⟩

lemma value_cons (s : Multiset ℕ) (e j : ℕ) :
    sigPolyVal (e ::ₘ s) j = (e+j-1).choose e * sigPolyVal s j := by simp [sigPolyVal]

lemma Quartet.vfour {s : Multiset ℕ} (h : Quartet s) :
    sigPolyVal s 4 ≤ 4^s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPolyVal]
  | cons e s ih =>
    obtain ⟨⟨he,hf⟩,hh⟩ := h.cons
    rw [value_cons,Multiset.sum_cons,pow_add]
    exact Nat.mul_le_mul (by interval_cases e <;> decide) (ih hh)

lemma Quartet.weight {s : Multiset ℕ} (h : Quartet s) :
    s.sum = s.count 1 + 2*s.count 2 + 3*s.count 3 + 4*s.count 4 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons e s ih =>
    obtain ⟨⟨he,hf⟩,hh⟩ := h.cons
    interval_cases e <;> norm_num [Multiset.count_cons,ih hh] <;> omega

lemma Quartet.values {s : Multiset ℕ} (h : Quartet s) :
    sigPolyVal s 4 = 2^(2*s.count 1+s.count 2+2*s.count 3) *
      5^(s.count 2+s.count 3+s.count 4) * 7^s.count 4 := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPolyVal]
  | cons e s ih =>
    obtain ⟨⟨he,hf⟩,hh⟩ := h.cons
    rw [value_cons,ih hh]
    interval_cases e <;> norm_num [Nat.choose,Multiset.count_cons,mul_add,pow_add] <;> ring

lemma prime_exponents {a b c x y z : ℕ} (he : 2^a * 5^b * 7^c = 2^x * 5^y * 7^z) :
    a=x ∧ b=y ∧ c=z := by
  have hf (i j k : ℕ) : (2^i * 5^j * 7^k).factorization =
      i • Finsupp.single 2 1 + j • Finsupp.single 5 1 + k • Finsupp.single 7 1 := by
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_pow,
      Nat.factorization_pow, Nat.factorization_pow,
      Nat.Prime.factorization (by decide : Nat.Prime 2),
      Nat.Prime.factorization (by decide : Nat.Prime 5),
      Nat.Prime.factorization (by decide : Nat.Prime 7)]
  have hr := congrArg Nat.factorization he
  rw [hf,hf] at hr
  have hh (p : ℕ) := congrArg (fun n : ℕ →₀ ℕ => n p) hr
  have h1 := hh 2
  have h2 := hh 5
  have h3 := hh 7
  norm_num [Finsupp.single_apply] at h1 h2 h3
  exact ⟨h1,h2,h3⟩

lemma Quartet.injective {s t : Multiset ℕ} (h : Quartet s) (k : Quartet t)
    (hd : s.sum = t.sum) (he : sigPolyVal s 4 = sigPolyVal t 4) : s=t := by
  rw [h.values,k.values] at he
  obtain ⟨h1,h2,h3⟩ := prime_exponents he
  rw [h.weight,k.weight] at hd
  ext i
  by_cases hi : 1 ≤ i ∧ i ≤ 4
  · obtain ⟨hi,hj⟩ := hi
    interval_cases i <;> omega
  rw [Multiset.count_eq_zero.mpr (fun hh => hi (h i hh)),
    Multiset.count_eq_zero.mpr (fun hh => hi (k i hh))]

end
end Granvik
