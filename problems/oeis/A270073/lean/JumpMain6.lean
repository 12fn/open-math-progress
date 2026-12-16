import JumpShort6
namespace FourSquareRefinement.Nearest
open River
variable {n : ℕ} {x y a b c D j L R u : ℤ} {s t : State}

def search (n : ℕ) :=
  ∃ (x y : ℤ), 0<x ∧ x≤y ∧
    (direct n x y ∨ single n x y ∨
      (10*(x*y)<(n:ℤ) ∧ ∃ t l, Record n x y t l ∧ 2≤l.length))

lemma Record.split {l : List ℤ} (h : Record n x y t l) :
    direct n x y ∨ single n x y ∨
      (10*(x*y)<(n:ℤ) ∧ ∃ t l, Record n x y t l ∧ 2≤l.length) := by
  by_cases hh : 2≤l.length
  · rcases lt_or_ge (10*(x*y)) (n:ℤ) with hl|hl
    · exact .inr (.inr ⟨hl,t,l,h,hh⟩)
    exact (h.one hl).imp_right Or.inl
  have hd := h.hd
  unfold disc at hd
  obtain ⟨ha,hc⟩ := h.mix
  cases l with
  | nil =>
    exact .inl ⟨-t.A,t.C,t.B,by omega,hc,by linarith,by rw [neg_sq];exact h.he⟩
  | cons j l =>
    have he : l=[] := by simp at hh;exact hh
    subst l
    obtain ⟨h₁,h₂⟩ := h.cen (by simp)
    refine .inr (.inl ⟨-t.A,t.C,t.B,j,by omega,hc,h₁,by linarith,h₂,h.hb _ (by simp),?_⟩)
    rw [h.he]
    simp only [replay,List.foldl_cons,List.foldl_nil,lift]
    ring

theorem search.good (h : search n) : Good n := by
  obtain ⟨x,y,hx,hy,h⟩ := h
  rcases h with h|h|⟨_,t,l,hr,_⟩
  · exact h.good
  · exact h.good
  exact hr.good (mul_nonneg hx.le (hx.le.trans hy))

theorem search_iff (hn : n%8=7) : Good n ↔ search n := by
  refine ⟨?_,search.good⟩
  intro h
  obtain ⟨x,y,s,hx,hy,hs⟩ := Rep.exists_of_good hn h
  obtain ⟨t,l,hr⟩ := hs.record
  exact ⟨x,y,hx,hy,hr.split⟩

end FourSquareRefinement.Nearest
