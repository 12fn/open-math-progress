import J39
namespace A239428.Cyclic
open OMA.S_oeis_a239428 Finset ZMod AddChar
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {L T : Finset ℕ} {a b m n k r d : ℕ}

theorem mu_cost (ha : ∀ t ∈ A, Realized 1 t) : Cost 1 (mu A) := by
  have hs := cost_sum (F:=shiftBy) (fun t ht => (ha t ht).shift)
  have he : mu A = fun z => (∑ t ∈ A, shiftBy t) z/(A.card:ℂ) := by
    funext z
    simp only [mu,Finset.sum_apply,shiftBy]
  rw [he]
  exact hs.div _

theorem lazy_cost (ha : ∀ t ∈ A, Realized 1 t) : Cost 1 (lazyStep A) :=
  ((mu_cost ha).add (cost_one P 1)).div 2

theorem Move.cost (M : Move P) : Cost 2 M.factor := by
  have h₁ : Realized 2 (M.start:ZMod P) :=
    ⟨M.start,M.left,by have := M.bound;omega,rfl⟩
  have h₂ : Realized 2 ((M.start+M.width:ℕ):ZMod P) :=
    ⟨_,M.right,by have := M.bound;omega,rfl⟩
  exact (h₁.shift.add h₂.shift).div 2

variable {ι : Type*} [Fintype ι]

theorem boost_cost (M : ι → Move P) (r : ℕ) :
    Cost (2*r*Fintype.card ι) (boost M r) := by
  have hs := cost_prod (S:=univ) (F:=fun i => (M i).factor^r)
    (fun i _ => (M i).cost.pow r)
  have he : boost M r = ∏ i, (M i).factor^r := by
    funext z
    simp only [boost,Finset.prod_apply,Pi.pow_apply]
  rw [he]
  exact hs

def expense (d n : ℕ) := 2 + tours d + 2*repeats d*n

theorem mix_cost (ha : ∀ t ∈ A, Realized 1 t) (M : ι → Move P) (d : ℕ) :
    Cost (expense d (Fintype.card ι)) (mix A M d) := by
  have ht := (((mu_cost ha).pow 2).mul ((lazy_cost ha).pow (tours d))).mul
    (boost_cost M (repeats d))
  rw [one_mul,one_mul] at ht
  exact ht

end
end A239428.Cyclic
