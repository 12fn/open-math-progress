import StainLimit
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {F G H₁ J₁ : ℕ → ℕ} {R₁ : ℕ}

lemma exponent_weaken (hx : 1 ≤ X) (hd : 1 ≤ d)
    (hk : k ≤ d) (hp : Y^d ≤ X^(d+1)) : Y^k ≤ X^(k+1) := by
  apply (Nat.pow_le_pow_iff_left (by omega : d ≠ 0)).mp
  rw [← pow_mul,mul_comm k,pow_mul]
  apply (Nat.pow_le_pow_left hp k).trans
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right hx (by nlinarith)

lemma double_power (hx : 1 ≤ X) (hk : 1 ≤ k)
    (hu : U^(3*k) ≤ X^(3*k+1)) (hr : Y^(3*k) ≤ U^(3*k+1)) :
    Y^k ≤ X^(k+1) := by
  have h := (Nat.pow_le_pow_left hr (3*k))
  rw [← pow_mul U,mul_comm (3*k+1),pow_mul U] at h
  have hh := h.trans (Nat.pow_le_pow_left hu (3*k+1))
  rw [← pow_mul,← pow_mul] at hh
  apply (Nat.pow_le_pow_iff_left (by positivity : 3*k*(3*k) ≠ 0)).mp
  rw [← pow_mul,mul_comm k,pow_mul]
  apply (Nat.pow_le_pow_left hh k).trans
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right hx
  nlinarith [Nat.mul_le_mul_left k hk]

structure PureRegion (k b A X Y R₁ : ℕ) : Prop where
  base : 35 ≤ A
  lo : A ≤ X
  range : X ≤ Y
  hi : Y ≤ R₁
  narrow : R₁^k ≤ A^(k+1)
  wide : X^(b+1) < (Y+1)^b
  all : Entire A X Y R₁

lemma Ramp.region (w : Ramp joint F C) (hk : 4 ≤ k) (he : 9*k ≤ e)
    (hp : ∀ U : ℕ, F U ^ e ≤ U^(e+1)) (ha : C^4 ≤ A)
    (hf : Nat.card (Falls joint F A) ≤ K)
    (o : Outer H₁ J₁ b) (hb : 3 ≤ b)
    (hw : (2^(2*K+1)-1)*(3*k) ≤ b) :
    ∃ X Y R₁, PureRegion k b A X Y R₁ := by
  let U := F (F A)
  let Z := J₁^[2*K+1] U
  have hca := (Nat.le_self_pow (by decide : 4 ≠ 0) C).trans ha
  have ha35 := w.low.trans hca
  have hu : A ≤ U := (w.grows A).trans (w.grows _)
  have hu' : U^(3*k) ≤ A^(3*k+1) := by
    exact narrow_iter (n := 2) hp (by omega) (by omega) (by norm_num; omega)
  have hz : Z^(3*k) ≤ U^(3*k+1) := narrow_iter o.upper (by omega) (by omega) hw
  have hn := double_power (by omega) (by omega) hu' hz
  have h4 := exponent_weaken (by omega) (by omega) hk hn
  obtain ⟨j,hj,hgood⟩ := w.unstained hca h4 o hu hf
  have hl : U ≤ J₁^[j] U := o.iter (Nat.zero_le j)
  refine ⟨_,_,Z,ha35,hu.trans hl,o.iter (Nat.le_succ j),o.iter (show j+1 ≤ 2*K+1 from hj),hn,
    ?_,w.entire (by omega : 1 ≤ e) hp ha h4 hl hgood⟩
  rw [Function.iterate_succ_apply']
  exact o.lower _

#print axioms Ramp.region


lemma PureRegion.room (h : PureRegion k b A X Y R₁) (hd : 1 ≤ d)
    (_hb : 3 ≤ b) (hw : (2^n-1)*b ≤ d)
    (hp : ∀ U : ℕ, F U ^ d ≤ U^(d+1)) : F^[n] X ≤ Y := by
  have hle := narrow_iter hp (show 1 ≤ X from le_trans (by decide) (h.base.trans h.lo)) hd hw
  by_contra! hgt
  exact h.wide.not_ge ((Nat.pow_le_pow_left hgt b).trans hle)

def RareFalls (k : ℕ) : Prop :=
  ∃ (e C K : ℕ) (F : ℕ → ℕ), 9*k ≤ e ∧ Ramp joint F C ∧
    (∀ U : ℕ, F U ^ e ≤ U^(e+1)) ∧ ∀ M, ∃ A ≥ M, Nat.card (Falls joint F A) ≤ K

def SlowJoint : Prop :=
  ∀ d ≥ 3, ∃ (F : ℕ → ℕ) (C : ℕ), Ramp joint F C ∧ ∀ U : ℕ, F U ^ d ≤ U^(d+1)

lemma RareFalls.regions (hf : RareFalls k) (hs : SlowJoint) (hk : 4 ≤ k) :
    ∃ b ≥ 3, ∀ n M, ∃ (A X Y R₁ C : ℕ) (H₁ : ℕ → ℕ), M ≤ A ∧ C ≤ A ∧
      PureRegion k b A X Y R₁ ∧ Ramp joint H₁ C ∧ H₁^[n] X ≤ Y := by
  obtain ⟨e,C,K,F,he,w,hp,hf⟩ := hf
  let b := 3+(2^(2*K+1)-1)*(3*k)
  have hb : 3 ≤ b := by unfold b; omega
  refine ⟨b,hb,fun n M => ?_⟩
  let d := b + (2^n-1)*b
  have hd : b ≤ d := by unfold d; omega
  obtain ⟨H₁,C₁,w',hp'⟩ := hs d (by omega)
  obtain ⟨J₁,o⟩ := make_outer hp' hb hd
  obtain ⟨A,ha,hf'⟩ := hf (max M (max C₁ (C^4)))
  obtain ⟨X,Y,R₁,h⟩ := w.region hk he hp (by omega) hf' o hb (by unfold b; omega)
  exact ⟨A,X,Y,R₁,C₁,H₁,by omega,by omega,h,w',h.room (by omega : 1 ≤ d) hb
    (by unfold d; omega) hp'⟩

#print axioms RareFalls.regions

