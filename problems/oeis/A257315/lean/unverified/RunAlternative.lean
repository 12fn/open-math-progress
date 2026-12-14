import JointLink
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

def CleanString (l b X W n : ℕ) : Prop :=
  ∃ P E F : ℕ → ℕ, P 0 < P 1 ∧
    (∀ j < n, JointLink l b X (P j) (P (j+1)) (E j) (F j) ∧ E j ≤ X^W ∧
      ¬Hit X (P j) ∧ Desert W (P j)) ∧
    ∀ j k, j < k → k < n → JointOrder (P j) (E j) (F j) (E k) (F k)

def BusySource (l b X W d : ℕ) : Prop :=
  ∃ p ≤ X^W, Hit X p ∧ ∃ S : Finset ℕ, ∃ R E F : ℕ → ℕ,
    d*(initialHits p X).card < S.card ∧
    (∀ i ∈ S, JointLink l b X p (R i) (E i) (F i)) ∧
    ∀ i ∈ S, ∀ j ∈ S, i < j → JointOrder p (E i) (F i) (E j) (F j)

lemma Crowded.busy (h : Crowded l X W d) (hr : Regime l B) (hx : B ≤ X)
    (hs : Sealed b D) (hd : D ≤ X) : BusySource l b X W d := by
  obtain ⟨p,hp,hh,S,hS,h⟩ := h
  refine ⟨p,hp,hh,S,fun j => joint (j+1),fun j => a (j+1),fun j => a (j+2),hS,
    fun i hi => ?_,fun i hi j _ hij => ?_⟩
  · rw [← (h i hi).2]
    exact (h i hi).1.link hr hx hs hd
  rw [← (h i hi).2]
  exact joint_order (h i hi).1.1.1 hij

lemma GoodRun.string (hnp : ¬Perm) (hr : Regime l B) (hx : B ≤ X)
    (hs : Sealed b D) (hd : D ≤ X) (hn : 1 ≤ n)
    (h : GoodRun hnp l X n i) (hup : joint i < joint (i+1))
    (hu : joint i ≤ X^(l^m)) : CleanString l b X (l^(m+n)) n := by
  have hl := hr.1
  have hb := hr.2.1.trans hx
  have hc := (h 0 hn).1.1
  have hi : JChange i := hc
  let f (j : ℕ) := advance hnp j i
  refine ⟨fun j => joint (f j),fun j => a (f j+1),fun j => a (f j+2),?_,?_,?_⟩
  · dsimp only [f]
    rw [show 1 = 0+1 from rfl,advance_joint,advance_zero]
    exact hup
  · intro j hj
    have hj' := (h j hj).1.link hr hx hs hd
    have hjb := advance_bound hnp hr hx hi hu j
    have hjc := Nat.pow_le_pow_right (by omega : 0 < X)
      (Nat.pow_le_pow_right (by omega : 0 < l) (by omega : m+j ≤ m+n))
    have hje := hj'.bound.trans (Nat.pow_le_pow_left hjb l)
    rw [← pow_mul,← pow_succ] at hje
    have hjd := Nat.pow_le_pow_right (by omega : 0 < X)
      (Nat.pow_le_pow_right (by omega : 0 < l) (by omega : m+j+1 ≤ m+n))
    dsimp only [f]
    rw [advance_joint]
    exact ⟨hj',hje.trans hjd,(h j hj).2,Hit.desert_of_not (hjb.trans hjc)
      (by positivity) (h j hj).2⟩
  intro j k hjk hk
  exact joint_order (h j (hjk.trans hk)).1.1.1 (advance_strict hnp i hjk)

theorem run_alternative (hnp : ¬Perm) :
    ∃ l ≥ 2, ∀ b M : ℕ, ∃ X ≥ M, ∀ n ≥ 1, ∀ d : ℕ,
      BusySource l b X (runWidth l n d) d ∨ CleanString l b X (runWidth l n d) n := by
  obtain ⟨l,B,hr⟩ := exists_regime hnp
  refine ⟨l,hr.1,fun b M => ?_⟩
  obtain ⟨D,hs⟩ := seal_exists hnp b
  obtain ⟨X,hX,h⟩ := j_minimum l (max (max D M) (max B (joint 2)))
  refine ⟨X,by omega,fun n hn d => ?_⟩
  rcases h.long hnp hr (by omega) (by omega) hn d with hc | ⟨i,hi,hu,hg⟩
  · exact Or.inl (hc.busy hr (by omega) hs (by omega))
  exact Or.inr (hg.string hnp hr (by omega) hs (by omega) hn hi hu)

#print axioms run_alternative
