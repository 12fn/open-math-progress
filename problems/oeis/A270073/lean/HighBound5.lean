import HighExpand5
namespace FourSquareRefinement.High
open Polynomial Finset Moment
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ}

variable [CharP F p]

lemma raw (hc : Fintype.card F=p^2) (hp : 80≤p) (ho : p%2=1)
    (V : Finset F) :
    (∑ x : F, win V x^64) ≤ (V.card:ℝ)^64*(10000*p)+
      (32:ℝ)^64*V.card^32*p^2 := by
  let S := diagonals (Fin 64) 32 (↥V)
  let f := fun a : Fin 64 → V => ∑ x : F, ∏ j, χ (x+(a j:F))
  have hs : ∀ a∉S, f a≤10000*p := by
    intro a ha
    obtain ⟨j,hj⟩ := heavy (by rw [Fintype.card_fin] : Fintype.card (Fin 64)=2*32) ha
    exact singleton_bound hc hp ho (fun k => (a k:F)) j (fun k hk => hj k (Subtype.ext hk))
  have ht := expend S f (by positivity : (0:ℝ)≤10000*p)
    (fun a => crude hc (fun j => (a j:F))) hs
  rw [expand_power]
  apply ht.trans
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,Nat.cast_pow]
  apply add_le_add le_rfl
  have hh : S.card ≤ 32^64*V.card^32 := by
    simpa only [Fintype.card_fin,Fintype.card_coe] using
      (diag_card (α:=↥V) (β:=Fin 64) (n:=32))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (sq_nonneg _)

theorem moment (hc : Fintype.card F=p^2) (hp : 80≤p) (ho : p%2=1)
    (V : Finset F) (hv : p≤V.card^32) :
    (∑ x : F, win V x^64)≤(10000+32^64)*(p:ℝ)*V.card^64 := by
  apply (raw hc hp ho V).trans
  have ht := mul_le_mul_of_nonneg_left (show (p:ℝ)≤(V.card:ℝ)^32 by exact_mod_cast hv)
    (show 0≤(32:ℝ)^64*V.card^32*p by positivity)
  linarith only [ht]

end FourSquareRefinement.High
