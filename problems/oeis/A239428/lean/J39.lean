import J38
namespace A239428.Cyclic
open OMA.S_oeis_a239428 Finset ZMod AddChar
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {L T : Finset ℕ} {a b m n k r d : ℕ}

variable {f g : ZMod P → ℂ} {t : ZMod P}

theorem Cost.mul (hf : Cost k f) (hg : Cost r g) : Cost (k+r) (f*g) := by
  intro n v hv
  rw [← add_assoc,← mul_assoc]
  exact hg (hf hv)

theorem Cost.pow (hf : Cost k f) (n : ℕ) : Cost (k*n) (f^n) := by
  induction n with
  | zero => simpa using cost_one P 0
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ]
    exact ih.mul hf

theorem Cost.add (hf : Cost k f) (hg : Cost k g) : Cost k (f+g) := by
  intro n v hv t ht
  rw [mul_add] at ht
  have he : evalAt (v*f+v*g) t = evalAt (v*f) t + evalAt (v*g) t := by
    simp only [evalAt,Pi.add_apply,add_mul,sum_add_distrib]
  by_cases hh : evalAt (v*f) t = 0
  · rw [he,hh,zero_add] at ht
    exact hg hv t ht
  exact hf hv t hh

theorem Cost.div (hf : Cost k f) (c : ℂ) : Cost k (fun z => f z/c) := by
  intro n v hv t ht
  apply hf hv t
  intro he
  apply ht
  have hh : evalAt (v * fun z => f z/c) t = evalAt (v*f) t / c := by
    rw [evalAt,evalAt,Finset.sum_div]
    apply sum_congr rfl
    intro z hz
    simp only [Pi.mul_apply]
    ring
  rw [hh,he,zero_div]

theorem cost_sum {ι : Type*} {S : Finset ι} {F : ι → ZMod P → ℂ}
    (h : ∀ i ∈ S, Cost k (F i)) : Cost k (∑ i ∈ S, F i) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    intro n v hv t ht
    simp [evalAt] at ht
  | insert i S hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem cost_prod {ι : Type*} {S : Finset ι} {F : ι → ZMod P → ℂ}
    (h : ∀ i ∈ S, Cost k (F i)) : Cost (k*S.card) (∏ i ∈ S, F i) := by
  induction S using Finset.induction_on with
  | empty => simpa using cost_one P 0
  | insert i S hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,Nat.mul_succ,add_comm]
    exact (h i (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

end
end A239428.Cyclic
