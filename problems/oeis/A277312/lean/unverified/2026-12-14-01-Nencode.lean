import Ntuples
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def orderAtoms {t n : ℕ} (e : Fin t ≃ n.primeFactors) (σ : Equiv.Perm (Fin t)) (i : Fin t) :=
  (e (σ i)).val - 1

lemma orderAtoms_in {t n : ℕ} (e : Fin t ≃ n.primeFactors) (σ : Equiv.Perm (Fin t))
    (hn : Squarefree n) :
    orderAtoms e σ ∈ Nat.finMulAntidiag t n.totient := by
  have hpos := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn.ne_zero)
  refine Nat.mem_finMulAntidiag.mpr ⟨?_,hpos.ne'⟩
  rw [totient_sf hn]
  refine ((σ.trans e).prod_comp (fun q => q.val - 1)).trans ?_
  exact prod_attach n.primeFactors (fun q => q-1)

lemma orderAtoms_recover {t n : ℕ} (e : Fin t ≃ n.primeFactors) (σ : Equiv.Perm (Fin t))
    (hn : Squarefree n) : (∏ i, (orderAtoms e σ i + 1)) = n := by
  calc
    _ = ∏ i, (e (σ i)).val := prod_congr rfl fun i _ =>
      Nat.sub_add_cancel (Nat.prime_of_mem_primeFactors (e (σ i)).property).pos
    _ = ∏ q : n.primeFactors, q.val := (σ.trans e).prod_comp Subtype.val
    _ = _ := (prod_attach n.primeFactors id).trans (Nat.prod_primeFactors_of_squarefree hn)

lemma orderAtoms_injective {t n : ℕ} (e : Fin t ≃ n.primeFactors) :
    Function.Injective (orderAtoms e) := by
  intro σ τ he
  apply Equiv.ext
  intro i
  apply e.injective
  apply Subtype.ext
  have h := congrFun he i
  unfold orderAtoms at h
  have := (Nat.prime_of_mem_primeFactors (e (σ i)).property).pos
  have := (Nat.prime_of_mem_primeFactors (e (τ i)).property).pos
  omega
#print axioms orderAtoms_recover
end OMA.A277312
