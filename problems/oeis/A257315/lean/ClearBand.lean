import Cover
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {E w : ℕ}

def ClearBand (e X V : ℕ) : Prop :=
  ∀ i ≥ 2, X < joint i → joint i ≤ V → (dirty e (joint i) (a (i+1))).card = 0

def BoundedDips (l C : ℕ) : Prop := ∀ D, ∃ A ≥ D, downCount l A ≤ C

def spanExp (l w n : ℕ) : ℕ := l*w^n

lemma spanExp_step (A l w n : ℕ) :
    A^(spanExp l w (n+1)) = (A^(spanExp l w n))^w := by
  unfold spanExp
  rw [pow_succ,← pow_mul,mul_assoc]

lemma spoiled_bands (_hl : 2 ≤ l) (hw : 1 ≤ w) (ha : 1 ≤ A)
    (h : ∀ X ≥ A^l, ¬ClearBand e X (X^w)) (n : ℕ) :
    ∃ S : Finset ℕ, n ≤ S.card ∧ Set.InjOn joint (↑S : Set ℕ) ∧
      ∀ i ∈ S, 2 ≤ i ∧ A^l < joint i ∧ joint i ≤ A^(spanExp l w n) ∧
        (dirty e (joint i) (a (i+1))).card ≠ 0 := by
  classical
  induction n with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨S,hs,hi,hS⟩ := ih
    let X := A^(spanExp l w n)
    have hx : A^l ≤ X := Nat.pow_le_pow_right ha
      (Nat.le_mul_of_pos_right _ (pow_pos hw _))
    have hxx : X ≤ X^w := Nat.le_self_pow (by omega) _
    have hn := h X hx
    unfold ClearBand at hn
    push Not at hn
    obtain ⟨i,hi2,hj,hj',hd⟩ := hn
    have hsep (j : ℕ) (hj' : j ∈ S) : joint j < joint i :=
      (hS j hj').2.2.1.trans_lt hj
    have hnot : i ∉ S := fun hm => (lt_irrefl _) (hsep i hm)
    rw [spanExp_step]
    refine ⟨insert i S,?_,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hnot]; omega
    · intro j h1 k h2 he
      rcases Finset.mem_insert.mp h1 with rfl|h1s <;> rcases Finset.mem_insert.mp h2 with rfl|h2s
      · rfl
      · exact ((hsep k h2s).ne he.symm).elim
      · exact ((hsep j h1s).ne he).elim
      exact hi h1s h2s he
    intro j h1
    rcases Finset.mem_insert.mp h1 with rfl|h1
    · exact ⟨hi2,hx.trans_lt hj,hj',hd⟩
    obtain ⟨h1,h2,h3,h4⟩ := hS j h1
    exact ⟨h1,h2,h3.trans hxx,h4⟩


lemma spoiled_bound (hn : ¬Perm) (hr : Regime l B)
    (ha : B^(l*l) ≤ A) (he : E*(l*l) ≤ e) (S : Finset ℕ)
    (hi : Set.InjOn joint (↑S : Set ℕ))
    (hh : ∀ i ∈ S, 2 ≤ i ∧ A^l < joint i ∧ joint i ≤ A^E ∧
      (dirty e (joint i) (a (i+1))).card ≠ 0) :
    S.card ≤ l * downCount l A := by
  classical
  have hl := hr.1
  have hba : B ≤ A := (Nat.le_self_pow (by positivity : l*l ≠ 0) _).trans ha
  have hbx := hba.trans (hr.2.2.1 _ hba).1
  let P := S.image joint
  have hex (p : ℕ) (hp : p ∈ P) : ∃ i ∈ S, joint i = p := Finset.mem_image.mp hp
  choose! f hf using hex
  let Y (p : ℕ) := a (f p+1)
  have hd := down_total (N := S.sup id + 1) hn hr ha he P Y (by
    intro p hp
    obtain ⟨hi',h1,h2,_⟩ := hh _ (hf p hp).1
    have hs := joint_spec hi'
    have h3 := (hr.2.2.1 _ (hbx.trans h1.le)).2 _ hi' _ hs.2.1 hs.2.2.1 le_rfl
    rw [(hf p hp).2] at h1 h2 h3 hs
    exact ⟨h1,h2,⟨hs.2.1,f p,Nat.lt_succ_of_le (Finset.le_sup (f := id) (hf _ hp).1),
      hi',hs.2.2.1,rfl⟩,h3⟩)
  apply le_trans _ hd
  rw [← Finset.card_image_of_injOn hi,show P.card = ∑ _ ∈ P, (1:ℕ) by simp]
  apply Finset.sum_le_sum
  intro p hp
  have h := (hh _ (hf p hp).1).2.2.2
  rw [(hf p hp).2] at h
  exact Nat.one_le_iff_ne_zero.mpr h

lemma clear_band_exists (hn : ¬Perm) (hr : Regime l B) (hw : 1 ≤ w)
    (hc : BoundedDips l C) (he : spanExp l w (l*C+1)*(l*l) ≤ e) (D : ℕ) :
    ∃ X ≥ D, ClearBand e X (X^w) := by
  obtain ⟨A,ha,hA⟩ := hc (max D (B^(l*l)))
  have hl := hr.1
  have hb := hr.2.1
  have hba := (Nat.le_self_pow (by positivity : l*l ≠ 0) B).trans
    (by omega : B^(l*l) ≤ A)
  by_contra! h
  obtain ⟨S,hs,hi,hS⟩ := spoiled_bands hr.1 hw (by omega : 1 ≤ A)
    (fun X hx => h X ((by omega : D ≤ A).trans ((hr.2.2.1 _ hba).1.trans hx))) (l*C+1)
  have hle := spoiled_bound hn hr (by omega) he S hi hS
  exact (Nat.not_succ_le_self _ (hs.trans (hle.trans (Nat.mul_le_mul_left _ hA))))

