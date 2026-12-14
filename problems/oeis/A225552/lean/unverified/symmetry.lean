namespace OMA.A225552Work
open OMA.S_oeis_a225552

structure SquareInvolution (n : ℕ) (f : (ℤ × ℤ) → (ℤ × ℤ)) : Prop where
  inv : Function.Involutive f
  board : ∀ s, OnBoard n (f s) ↔ OnBoard n s
  adj : ∀ s t, KAdj (f s) (f t) ↔ KAdj s t
  attack : ∀ w q b, Attacked (f w) (f q) (f b) ↔ Attacked w q b

namespace SquareInvolution

variable {n : ℕ} {f : (ℤ × ℤ) → (ℤ × ℤ)} (h : SquareInvolution n f)
include h

lemma apply_twice (s : ℤ × ℤ) : f (f s) = s := h.inv s

lemma wmove (wk q bk w r : ℤ × ℤ) :
    WMove n (f wk) (f q) (f bk) (f w) (f r) ↔ WMove n wk q bk w r := by
  simp only [wmove_decomposed, ne_eq, h.inv.injective.eq_iff, h.board, h.adj, h.attack]

lemma bmove (w q bk b : ℤ × ℤ) :
    BMove n (f w) (f q) (f bk) (f b) ↔ BMove n w q bk b := by
  simp only [BMove, ne_eq, h.inv.injective.eq_iff, h.board, h.adj, h.attack]

lemma start (w q b : ℤ × ℤ) :
    Start n (f w) (f q) (f b) ↔ Start n w q b := by
  simp only [Start, ne_eq, h.inv.injective.eq_iff, h.board, h.adj, h.attack]

lemma win_forward {k : ℕ} {wk q bk : ℤ × ℤ}
    (hw : Win n k wk q bk) : Win n k (f wk) (f q) (f bk) := by
  induction k generalizing wk q bk with
  | zero => exact False.elim hw
  | succ k ih =>
    obtain ⟨w,r,hm,hnstal,hb⟩ := hw
    refine ⟨f w,f r,(h.wmove _ _ _ _ _).mpr hm,?_,?_⟩
    · rcases hnstal with ha | ⟨b,hb⟩
      · exact Or.inl ((h.attack _ _ _).mpr ha)
      · exact Or.inr ⟨f b,(h.bmove _ _ _ _).mpr hb⟩
    · intro b hb'
      have hb0 : BMove n w r bk (f b) := by
        apply (h.bmove _ _ _ _).mp
        simpa only [h.apply_twice] using hb'
      obtain ⟨hc,hwin⟩ := hb (f b) hb0
      refine ⟨?_,?_⟩
      · intro he
        apply hc
        simp only [he,h.apply_twice]
      · simpa only [h.apply_twice] using ih hwin

lemma win (k : ℕ) (wk q bk : ℤ × ℤ) :
    Win n k (f wk) (f q) (f bk) ↔ Win n k wk q bk := by
  constructor
  · intro hw
    simpa only [h.apply_twice] using h.win_forward hw
  · exact h.win_forward

end SquareInvolution

theorem swapInvolution (n : ℕ) : SquareInvolution n Prod.swap where
  inv s := by cases s; rfl
  board s := by simp only [OnBoard, Prod.fst_swap, Prod.snd_swap]; tauto
  adj s t := by
    simp only [KAdj, ne_eq, Prod.swap_inj, Prod.fst_swap, Prod.snd_swap]
    tauto
  attack w q b := by
    simp only [attacked_coordinates, Prod.fst_swap, Prod.snd_swap]
    tauto

def reflectX (n : ℕ) (s : ℤ × ℤ) : ℤ × ℤ := ((n : ℤ)-1-s.1,s.2)

theorem reflectXInvolution (n : ℕ) : SquareInvolution n (reflectX n) where
  inv s := by
    apply Prod.ext
    · simp only [reflectX]; omega
    · rfl
  board s := by
    simp only [reflectX, OnBoard]
    omega
  adj s t := by
    simp only [reflectX, KAdj, ne_eq, Prod.ext_iff, abs_le]
    omega
  attack w q b := by
    simp only [attacked_coordinates,reflectX]
    omega

lemma win_swap (n k : ℕ) (wk q bk : ℤ × ℤ) :
    Win n k wk.swap q.swap bk.swap ↔ Win n k wk q bk :=
  (swapInvolution n).win k wk q bk

lemma win_reflectX (n k : ℕ) (wk q bk : ℤ × ℤ) :
    Win n k (reflectX n wk) (reflectX n q) (reflectX n bk) ↔ Win n k wk q bk :=
  (reflectXInvolution n).win k wk q bk

end OMA.A225552Work
