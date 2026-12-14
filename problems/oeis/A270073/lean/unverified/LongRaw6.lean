import LongCorr6
namespace FourSquareRefinement.LongSum
open Polynomial Finset Moment
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p m W : ℕ}
open High
variable [CharP F p]


lemma raw {r : ℕ} (hr0 : 0<r) (hr : 2*r≤1000000000) (hc : Fintype.card F=p) (hp : 2000000000000≤ m) (hm : m^2≤p) (hl : p≤(m+1)^2) (ho : p%2=1)
    (V : Finset F) :
    (∑ x : F, win V x^(2*r)) ≤ (V.card:ℝ)^(2*r)*(10^25*m)+
      (r:ℝ)^(2*r)*V.card^r*p := by
  let S := diagonals (Fin (2*r)) r (↥V)
  let f := fun a : Fin (2*r) → V => ∑ x : F, ∏ j, χ (x+(a j:F))
  have hs : ∀ a∉S, f a≤10^25*m := by
    intro a ha
    have : Nonempty (Fin (2*r)) := ⟨⟨0,by omega⟩⟩
    obtain ⟨j,hj⟩ := heavy (by rw [Fintype.card_fin] : Fintype.card (Fin (2*r))=2*r) ha
    exact LongSum.singleton_bound hr hc hp hm hl ho (fun k => (a k:F)) j (fun k hk => hj k (Subtype.ext hk))
  have ht := expend S f (by positivity : (0:ℝ)≤10^25*m)
    (fun a => RationalSum.crude hc (fun j => (a j:F))) hs
  rw [expand_power]
  apply ht.trans
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,Nat.cast_pow]
  apply add_le_add le_rfl
  have hh : S.card ≤ r^(2*r)*V.card^r := by
    simpa only [Fintype.card_fin,Fintype.card_coe] using
      (diag_card (α:=↥V) (β:=Fin (2*r)) (n:=r))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (Nat.cast_nonneg _)


end FourSquareRefinement.LongSum
