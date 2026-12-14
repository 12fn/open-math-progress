import ClearChanges
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

def ClearedLinks (l b X W n : ℕ) : Prop :=
  ∃ P E F : ℕ → ℕ, P 0 < P 1 ∧
    (∀ j < n, JointLink l b (X^(l^2)) (P j) (P (j+1)) (E j) (F j) ∧
      max (E j) (F j) ≤ X^W ∧ ClearTo X (P j) (max (E j) (F j))) ∧
    ∀ j k, j < k → k < n → JointOrder (P j) (E j) (F j) (E k) (F k)

def FrequentLinks (l b X W d : ℕ) : Prop :=
  ∃ p ≤ X^W, ∃ S : Finset ℕ, ∃ R E F : ℕ → ℕ, ∃ i ∈ S,
    d*(smallSet X p (max (E i) (F i))).card < S.card ∧
    (∀ j ∈ S, JointLink l b (X^(l^2)) p (R j) (E j) (F j) ∧
      max (E j) (F j) ≤ max (E i) (F i) ∧ ¬ClearTo X p (max (E j) (F j))) ∧
    ∀ j ∈ S, ∀ k ∈ S, j < k → JointOrder p (E j) (F j) (E k) (F k)

lemma JHigh.large_link (h : JHigh (X^(l^3)) i) (hr : Regime l B) (hx : B ≤ X)
    (hs : Sealed b D) (hd : D ≤ X) :
    JointLink l b (X^(l^2)) (joint i) (joint (i+1)) (a (i+1)) (a (i+2)) := by
  have hl := hr.1
  have he := Nat.le_self_pow (by positivity : l^2 ≠ 0) X
  rw [show X^(l^3) = (X^(l^2))^l by rw [← pow_mul]; ring] at h
  exact h.link hr (hx.trans he) hs (hd.trans he)

lemma Overloaded.frequent (h : Overloaded l X W d) (hr : Regime l B) (hx : B ≤ X)
    (hs : Sealed b D) (hd : D ≤ X) : FrequentLinks l b X W d := by
  obtain ⟨p,hp,S,i,hi,hc,hj⟩ := h
  refine ⟨p,hp,S,fun j => joint (j+1),fun j => a (j+1),fun j => a (j+2),i,hi,hc,
    fun j h => ?_,fun j h k _ hjk => ?_⟩
  · obtain ⟨hh,he,h1,h2⟩ := hj j h
    refine ⟨?_,h1,h2⟩
    rw [← he]
    exact hh.large_link hr hx hs hd
  rw [← (hj j h).2.1]
  exact joint_order (hj j h).1.1.1 hjk

lemma Ready.cleared {hnp : ¬Perm} (h : Ready hnp (X^(l^3)) n i) (hr : Regime l B)
    (hx : B ≤ X) (hs : Sealed b D) (hd : D ≤ X)
    (hu : joint i ≤ X^(l^m)) (hup : joint i < joint (i+1))
    (hc : ∀ j < n, OpenChange X (advance hnp j i)) :
    ClearedLinks l b X (l^(m+n)) n := by
  let f (j : ℕ) := advance hnp j i
  refine ⟨fun j => joint (f j),fun j => a (f j+1),fun j => a (f j+2),?_,?_,?_⟩
  · dsimp only [f]
    rw [show 1 = 0+1 from rfl,advance_joint,advance_zero]
    exact hup
  · intro j hj
    dsimp only [f]
    rw [advance_joint]
    exact ⟨(h j hj).large_link hr hx hs hd,(h.bound hr hx hu hj).2,hc j hj⟩
  intro j k hjk hk
  exact joint_order (h j (hjk.trans hk)).1.1 (advance_strict hnp i hjk)

def LinkTest (l : ℕ) : Prop :=
  ∀ b M : ℕ, ∃ X ≥ M, ∀ n ≥ 1, ∀ d ≥ 1,
    FrequentLinks l b X (stringWidth l n d) d ∨ ClearedLinks l b X (stringWidth l n d) n

lemma Regime.link_test (hr : Regime l B) (hnp : ¬Perm) : LinkTest l := by
  intro b M
  obtain ⟨D,hs⟩ := seal_exists hnp b
  obtain ⟨X,hX,h⟩ := j_minimum l (max (max D M) (max B (joint 2)))
  refine ⟨X,by omega,fun n hn d hd => ?_⟩
  rcases h.clear_or_many hnp hr (by omega) (by omega) hn hd with ho|⟨i,hu,hg,hup,hc⟩
  · exact Or.inl (ho.frequent hr (by omega) hs (by omega))
  exact Or.inr (hg.cleared hr (by omega) hs (by omega) hu hup hc)

theorem link_test (hnp : ¬Perm) : ∃ l ≥ 2, LinkTest l := by
  obtain ⟨l,B,hr⟩ := exists_regime hnp
  exact ⟨l,hr.1,hr.link_test hnp⟩

#print axioms link_test
