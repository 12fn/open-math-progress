import ProductRoute
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {F G H₁ J₁ : ℕ → ℕ} {R₁ : ℕ}
variable {Q T : ℕ → ℕ} {P : ℕ → ℕ → Prop}
variable {S : Finset ℕ} {H₂ : ℕ → ℕ}
variable {f g : ℕ → ℕ} {t₁ t₂ : ℕ → ℕ} {marks : ℕ → ℕ → ℕ}
variable {I : Finset (ℕ × ℕ)} {Z₁ : ℕ × ℕ → ℕ → ℕ} {P₁ : ℕ → ℕ → ℕ}
variable {E T₁ : Finset ℕ} {a₁ a₂ a₃ a₄ : ℕ}
variable {P₂ Q₂ X₂ Y₂ : ℕ → ℕ}

lemma factor_floor (he : 1 ≤ e) (hx : 4^(8*e) ≤ X) :
    ∃ W ≥ 4, W^(8*e) ≤ X ∧ X < (W+1)^(8*e) := by
  let S := {t : ℕ | t^(8*e) ≤ X}
  have h4 : 4 ∈ S := hx
  have hb : BddAbove S :=
    ⟨X,fun n hn => (Nat.le_self_pow (by omega : 8*e ≠ 0) n).trans hn⟩
  refine ⟨sSup S,le_csSup hb h4,Nat.sSup_mem ⟨_,h4⟩ hb,?_⟩
  exact lt_of_not_ge fun hle => (Nat.lt_succ_self _).not_ge
    (le_csSup hb (show sSup S+1 ∈ S from hle))

lemma outer_product (o : Outer H₂ F e) (he : 1 ≤ e) (hw : 4 ≤ W)
    (hlo : W^(8*e) ≤ X) : (X*W^2)^2 < X*F X := by
  have hx := (Nat.le_self_pow (by omega : 8*e ≠ 0) W).trans hlo
  have hs : W^4+1 ≤ W^8 := by
    have hh := Nat.pow_lt_pow_right (by omega : 1 < W) (by decide : 4 < 8)
    omega
  have hu : X*(W^4+1) ≤ F X := by
    have hh : (X*(W^4+1))^e ≤ X^(e+1) := by
      rw [mul_pow,pow_succ]
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hs e).trans
        (by rw [← pow_mul]; exact hlo))
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_left (by omega : e ≠ 0)).mp
      (hh.trans_lt (o.lower X)))
  rw [show (X*W^2)^2 = X*(X*W^4) by ring]
  exact Nat.mul_lt_mul_of_pos_left ((Nat.mul_lt_mul_of_pos_left
    (Nat.lt_succ_self _) (by omega : 0 < X)).trans_le hu) (by omega)

lemma inner_product (he : 1 ≤ e) (hp : ∀ V, H₁ V^(24*e) ≤ V^(24*e+1))
    (hx : 1 ≤ X) (hhi : X < (W+1)^(8*e)) :
    (H₁ (H₁ X)+1)^2 ≤ (X*(W+2))^2 := by
  have hh : H₁ (H₁ X)^(8*e) ≤ X^(8*e+1) :=
    narrow_iter hp hx (by omega) (n := 2) (by norm_num; omega)
  have hle : H₁ (H₁ X) ≤ X*(W+1) := by
    apply (Nat.pow_le_pow_iff_left (by omega : 8*e ≠ 0)).mp
    rw [mul_pow]
    apply hh.trans
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ hhi.le
  apply Nat.pow_le_pow_left
  rw [show X*(W+2) = X*(W+1)+X by ring]
  omega
#print axioms inner_product

structure ProductInterval (k e A X Y R₁ W K : ℕ) : Prop where
  base : 35 ≤ A
  lo : A ≤ X
  middle : X ≤ Y
  hi : Y ≤ R₁
  narrow : R₁^k ≤ A^(k+1)
  floor : 4 ≤ W
  lower : W^(8*e) ≤ X
  upper : X < (W+1)^(8*e)
  pos : 1 ≤ K
  all : ∀ Z, (X*(W+2))^2 ≤ Z → Z ≤ (X*W^2)^2 → ProductSet A X Y R₁ Z K

def ProductTest (k : ℕ) : Prop :=
  ∀ D M : ℕ, ∃ A ≥ D, ∃ X Y R₁ W K,
    ProductInterval k (255*k) A X Y R₁ W K ∧ (RareFalls k ∨ M < K)

theorem product_test (hs : SlowJoint) (hk : 4 ≤ k) : ProductTest k := by
  let e := 255*k
  have he : 9*k ≤ e := by unfold e; omega
  obtain ⟨H₂,F,C,w,o⟩ := hs.outer (by omega : 3 ≤ e)
  obtain ⟨H₁,B,w',hp⟩ := hs (24*e) (by omega)
  intro D M
  obtain ⟨N,hN⟩ : ∃ N, ∀ A ≥ N, RareFalls k ∨ M < Nat.card (Falls joint F A) := by
    by_cases hf : RareFalls k
    · exact ⟨0,fun _ _ => .inl hf⟩
    obtain ⟨N,hN⟩ := many_falls hf w he o.upper M
    exact ⟨N,fun V hv => .inr (hN V hv)⟩
  obtain ⟨A,hA,hm⟩ := falls_minimum F (max (max N D) (max (max B (C^4)) (4^(8*e))))
  have hc : C ≤ A := (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans (by omega)
  have ha := w.low.trans hc
  have hK := hN A (by omega)
  have hR : (F^[8] A)^k ≤ A^(k+1) :=
    narrow_iter o.upper (by omega) (by omega) (by unfold e; norm_num)
  have hR4 := exponent_weaken (by omega) (by omega) hk hR
  obtain ⟨X,hax,hxy,hyr,hchoice⟩ := w.product_choice o (by omega) (by omega) hR4 hm
  obtain ⟨W,hw,hlo,hhi⟩ := factor_floor (by omega : 1 ≤ e) (by omega : 4^(8*e) ≤ X)
  refine ⟨A,by omega,X,_,_,W,max 1 (Nat.card (Falls joint F A)),⟨ha,hax,hxy,hyr,hR,hw,hlo,hhi,?_,?_⟩,?_⟩
  · exact le_max_left 1 (Nat.card (Falls joint F A))
  · intro Z hz1 hz2
    exact hchoice H₁ B Z ⟨w',by omega,(inner_product (by omega) hp (by omega) hhi).trans hz1,
      hz2.trans_lt (outer_product o (by omega) hw hlo)⟩
  exact hK.imp_right fun h => h.trans_le (le_max_right _ _)

theorem product_alternative (hnp : ¬Perm) :
    ControlFailure ∨ ∀ k ≥ 4, ProductTest k := by
  by_cases hs : SlowJoint
  · exact .inr (fun _ hk => product_test hs hk)
  exact .inl (high_of_fast hnp hs)
#print axioms product_alternative
