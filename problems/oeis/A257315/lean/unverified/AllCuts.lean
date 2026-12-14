import CellCost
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

lemma Outer.fit (o : Outer H₁ F e) (hx : 1 ≤ X)
    (hj : ∀ V, J₁ V ^ b ≤ V^(b+1)) (hb : 1 ≤ b) (hw : (2^n-1)*e ≤ b) :
    J₁^[n] X ≤ F X := by
  have hle := narrow_iter hj hx hb hw
  by_contra! h
  exact (o.lower X).not_ge ((Nat.pow_le_pow_left h _).trans hle)

structure CutBand (k d b m n A L Z R₁ K : ℕ) (F : ℕ → ℕ) : Prop where
  base : 35 ≤ A
  lower : A ≤ L
  width : L^(b+1) < (Z+1)^b
  upper : Z ≤ R₁
  narrow : R₁^k ≤ A^(k+1)
  grows : ∀ x, x ≤ F x
  scale : ∀ x, (F x)^m ≤ x^(m+1) ∧ x^(m+1) < (F x+1)^m
  room : F^[n] L ≤ Z
  cuts : ∀ V ≥ L, ∀ U ≥ F V, F U ≤ Z → CutResult A R₁ V U (F U) K d

def GradedCuts (k d : ℕ) :=
  ∃ b ≥ 3, ∀ n M D : ℕ, ∃ m ≥ n, ∃ A ≥ D, ∃ L Z R₁ K F,
    M < K ∧ CutBand k d b m n A L Z R₁ K F

lemma SlowJoint.graded (hs : SlowJoint) (hk : 4 ≤ k) (hf : ¬RareFalls k)
    (d : ℕ) : GradedCuts k d := by
  let e := 255*k
  have he : 9*k ≤ e := by unfold e; omega
  obtain ⟨G,F,C,w,o⟩ := hs.outer (by omega : 3 ≤ e)
  let b := 3+(2^(cells d)-1)*e
  have hb : 3 ≤ b := by unfold b; omega
  obtain ⟨G',J₁,_,_,o'⟩ := hs.outer hb
  refine ⟨b,hb,fun n M D => ?_⟩
  let m := 3+n+(2^n-1)*b
  have hm : 3 ≤ m ∧ n ≤ m ∧ (2^n-1)*b ≤ m := by unfold m; omega
  obtain ⟨G₁,H₁,B,w',o₁⟩ := hs.outer hm.1
  obtain ⟨N,hN⟩ := many_falls hf w he o.upper M
  obtain ⟨A,hA,hmin⟩ := falls_minimum F (max N (max D (max B (C^4))))
  have hc : C ≤ A := (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans (by omega)
  have ha := w.low.trans hc
  have hK := hN A (by omega)
  have hR : (F^[8] A)^k ≤ A^(k+1) :=
    narrow_iter o.upper (by omega) (by omega) (by unfold e; norm_num)
  have hR4 := exponent_weaken (by omega) (by omega) hk hR
  obtain ⟨X,Y,h⟩ := w.five o (by omega) hR4 rfl (by omega) hmin
  obtain ⟨_,hx,_,hy⟩ := h.ax w
  have hmid : J₁^[cells d] X ≤ Y := by
    rw [← h.upper]
    exact o.fit (by omega) o'.upper (by omega) (by unfold b; omega)
  obtain ⟨L,hl,hly,hcost⟩ := h.light w rfl o' hmid
  refine ⟨m,hm.2.1,A,by omega,L,J₁ L,_,_,H₁,hK,ha,hx.trans hl,
    o'.lower L,hly.trans hy,hR,o₁.le,fun x => ⟨o₁.upper _,o₁.lower _⟩,
    o'.fit (by omega) o₁.upper (by omega) hm.2.2,?_⟩
  intro V hv U hu hu'
  exact h.all_cuts w (by omega : 1 ≤ e) o.upper w' (by omega)
    ((o₁.mono (hl.trans hv)).trans hu) (by omega) hu (hu'.trans hly)
    ((Nat.mul_le_mul_left _ (cutCost_mono hv hu')).trans_lt hcost)

#print axioms SlowJoint.graded
