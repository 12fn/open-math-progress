import RowCount
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {F G H₁ J₁ : ℕ → ℕ} {R₁ : ℕ}
variable {Q T : ℕ → ℕ} {P : ℕ → ℕ → Prop}
variable {S : Finset ℕ} {H₂ : ℕ → ℕ}

structure GridData (H₁ : ℕ → ℕ) (B e d k n A X Y R₁ : ℕ) : Prop where
  inner : Ramp joint H₁ B
  start : B ≤ X
  power : ∀ V, H₁ V ^ d ≤ V^(d+1)
  base : 35 ≤ A
  lo : A ≤ X
  last : H₁^[n] X ≤ Y
  hi : Y ≤ R₁
  wide : X^(e+1) < (Y+1)^e
  narrow : R₁^k ≤ A^(k+1)

def ManySweeps (k : ℕ) : Prop :=
  ∃ e ≥ 9*k, ∀ n m M D : ℕ, ∃ A ≥ D, ∃ (X Y R₁ B d : ℕ) (H₁ : ℕ → ℕ),
    m ≤ d ∧ GridData H₁ B e d k n A X Y R₁ ∧
    ∃ S : Finset ℕ, M < S.card ∧ ∃ t₁ t₂ marks, CleanRows H₁ A X Y R₁ n S t₁ t₂ marks

theorem many_sweeps (hs : SlowJoint) (hk : 4 ≤ k) (hf : ¬RareFalls k) :
    ManySweeps k := by
  let e := 255*k
  have he : 9*k ≤ e := by unfold e; omega
  obtain ⟨H₂,F,C,w,o⟩ := hs.outer (by omega : 3 ≤ e)
  refine ⟨e,he,fun n m M D => ?_⟩
  let d := 3+m+(2^n-1)*e
  have hd : 3 ≤ d ∧ m ≤ d ∧ (2^n-1)*e ≤ d := by unfold d; omega
  obtain ⟨H₁,B,w',hp⟩ := hs d hd.1
  obtain ⟨N,hN⟩ := many_falls hf w he o.upper (2*M)
  obtain ⟨A,hA,hm⟩ := falls_minimum F (max N (max D (max B (C^4))))
  have hc : C ≤ A := (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans (by omega)
  have ha := w.low.trans hc
  have hK := hN A (by omega)
  have hR : (F^[8] A)^k ≤ A^(k+1) :=
    narrow_iter o.upper (by omega) (by omega) (by unfold e; norm_num)
  have hR4 := exponent_weaken (by omega) (by omega) hk hR
  obtain ⟨X,Y,h⟩ := w.five o (by omega) hR4 rfl (by omega) hm
  obtain ⟨_,hx,_,hy⟩ := h.ax w
  have hY : H₁^[n] X ≤ Y := by
    have hle := narrow_iter hp (by omega : 1 ≤ X) (by omega : 1 ≤ d) hd.2.2
    rw [← h.upper]
    by_contra! hh
    exact (o.lower X).not_ge ((Nat.pow_le_pow_left hh _).trans hle)
  have hb : B ≤ X := by omega
  obtain ⟨S,hS,hrows⟩ := h.clean_rows w (by omega : 1 ≤ e) o.upper w' hb hY
  exact ⟨A,by omega,X,Y,F^[8] A,B,d,H₁,hd.2.1,⟨w',hb,hp,ha,hx,hY,hy,
    by rw [← h.upper]; exact o.lower X,hR⟩,S,by omega,hrows⟩

#print axioms many_sweeps

