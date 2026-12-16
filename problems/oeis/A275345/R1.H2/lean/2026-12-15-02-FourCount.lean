import FourCode
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


theorem four_count {ι : Type} [Fintype ι] (s t : ι → Multiset ℕ) (u : ι → ℝ) (d : ℕ)
    (h : ∀ i, MatchAt (s i) (t i) (u i))
    (hs : ∀ i, Quartet (s i)) (ht : ∀ i, Quartet (t i))
    (hd : ∀ i, d ≤ (s i).sum) (he : ∀ i, (s i).sum ≤ 2*d)
    (hinj : ∀ i j, s i + t j = t i + s j → i = j) :
    Fintype.card ι ≤ 64000^4 := by
  let f : ι → Fin 4 → Fin 64000 :=
    fun i k => ⟨pairCode (s i) (t i) d k,(hs i).code_lt (he i) _ _⟩
  have hi : Function.Injective f := by
    intro i j hij
    apply hinj
    apply (h i).four_code (h j) (hs i) (ht i) (hs j) (ht j) (hd i) (he i) (hd j) (he j)
    funext k
    exact congrArg Fin.val (congrFun hij k)
  have hh := Fintype.card_le_of_injective f hi
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hh
  exact hh

end
end Granvik
