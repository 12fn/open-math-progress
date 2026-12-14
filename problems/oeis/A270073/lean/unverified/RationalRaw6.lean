import RationalCorr6
namespace FourSquareRefinement.RationalSum
open Polynomial Finset Moment
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p m W : ℕ}
lemma crude {n : ℕ} (hc : Fintype.card F=p) (a : Fin n → F) :
    (∑ x : F, ∏ j, χ (x+a j))≤(p:ℝ) := by
  apply (sum_le_card_nsmul _ _ 1 ?_).trans
  · simp [hc]
  intro x _
  rw [← High.chi_prod]
  exact (le_abs_self _).trans (Moment.abs_le _)


open High
variable [CharP F p]


lemma raw (hc : Fintype.card F=p) (hp : 80≤ m) (hm : m^2≤p) (hl : p≤(m+1)^2) (ho : p%2=1)
    (V : Finset F) :
    (∑ x : F, win V x^64) ≤ (V.card:ℝ)^64*(10000*m)+
      (32:ℝ)^64*V.card^32*p := by
  let S := diagonals (Fin 64) 32 (↥V)
  let f := fun a : Fin 64 → V => ∑ x : F, ∏ j, χ (x+(a j:F))
  have hs : ∀ a∉S, f a≤10000*m := by
    intro a ha
    obtain ⟨j,hj⟩ := heavy (by rw [Fintype.card_fin] : Fintype.card (Fin 64)=2*32) ha
    exact singleton_bound hc hp hm hl ho (fun k => (a k:F)) j (fun k hk => hj k (Subtype.ext hk))
  have ht := expend S f (by positivity : (0:ℝ)≤10000*m)
    (fun a => crude hc (fun j => (a j:F))) hs
  rw [expand_power]
  apply ht.trans
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,Nat.cast_pow]
  apply add_le_add le_rfl
  have hh : S.card ≤ 32^64*V.card^32 := by
    simpa only [Fintype.card_fin,Fintype.card_coe] using
      (diag_card (α:=↥V) (β:=Fin 64) (n:=32))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (Nat.cast_nonneg _)


end FourSquareRefinement.RationalSum
