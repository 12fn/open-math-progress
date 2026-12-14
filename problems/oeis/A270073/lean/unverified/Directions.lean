import NumBase
namespace FourSquareRefinement.Sieve
open Finset Fractions
variable {p : ℕ} [Fact p.Prime]

open scoped Classical in
noncomputable def bad (p : ℕ) [Fact p.Prime] :=
  (univ : Finset (ZMod p)).filter (fun v => ¬IsSquare (1+v^2))

lemma manyBad (hp : p%4=3) : p ≤ 2*#(bad p) := by
  classical
  let E := (univ : Finset (ZMod p)).filter (fun v => IsSquare (1+v^2))
  have hg (v : ↥E) : ∃ u : ZMod p, 1+v.val^2=u^2 := by
    obtain ⟨u,hu⟩ := (mem_filter.mp v.property).2
    exact ⟨u,by simpa [sq] using hu⟩
  choose g he using hg
  have h₂ : (2:ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa)
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  let f : ↥E × Bool → ZMod p := fun t => sgn t.2 (g t.1)+t.1.val
  have hi : Function.Injective f := by
    rintro ⟨x,b⟩ ⟨y,c⟩ h
    obtain ⟨hz,hv⟩ := pointUnique h₂ (show (sgn b (g x))^2=1+x.val^2 by
      rw [sgn_sq,he]) (show (sgn c (g y))^2=1+y.val^2 by rw [sgn_sq,he]) h
    have hg : g x ≠ 0 := by
      intro h0
      have ht := he x
      rw [h0] at ht
      have hm : IsSquare (-1:ZMod p) := ⟨x.val,by linear_combination -ht⟩
      rw [ZMod.exists_sq_eq_neg_one_iff] at hm
      omega
    have hxy : x=y := Subtype.ext hv
    subst y
    rw [signInj h₂ hg hz]
  have hc := Fintype.card_le_of_injective _ hi
  rw [ZMod.card,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] at hc
  have hs : #E+#(bad p)=p := by
    simpa [E,bad,ZMod.card] using card_filter_add_card_filter_not
      (s:=(univ : Finset (ZMod p))) (fun v => IsSquare (1+v^2))
  omega

end FourSquareRefinement.Sieve
