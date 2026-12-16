import JumpBound6
namespace FourSquareRefinement.Nearest
open River
variable {n : ℕ} {x y a b c D j L R u : ℤ} {s t : State}

def direct (n : ℕ) (x y : ℤ) :=
  ∃ L R u : ℤ, 0<L ∧ 0<R ∧ L*R+u^2=x*y ∧
    4*((n:ℤ)-x^2-y^2)=4*L^2+R^2

def single (n : ℕ) (x y : ℤ) :=
  ∃ L R u j : ℤ, 0<L ∧ 0<R ∧ 2*|u|≤R ∧ L*R+u^2=x*y ∧
    R≤n.sqrt ∧ |j|≤n.sqrt ∧
    4*((n:ℤ)-x^2-y^2)=4*R^2+(R*j^2+2*u*j-L)^2

lemma direct.good (h : direct n x y) : Good n := by
  obtain ⟨L,R,u,hL,hR,hd,he⟩ := h
  exact River.good_of (a:=-L) (c:=R) (b:=u)
    (by rw [← hd];positivity) (by linarith) (by linarith)

lemma single.good (h : single n x y) : Good n := by
  obtain ⟨L,R,u,j,hL,hR,_,hd,_,_,he⟩ := h
  exact River.good_of (a:=R) (c:=R*j^2+2*u*j-L) (b:=u+j*R)
    (by rw [← hd];positivity) (by rw [← hd];ring) he

lemma costBound.one {l : List ℤ} (h : costBound n x y l) (hb : (n:ℤ)≤10*(x*y)) :
    l=[] ∨ ∃ j, l=[j] := by
  cases l with
  | nil => exact .inl rfl
  | cons j l =>
    cases l with
    | nil => exact .inr ⟨j,rfl⟩
    | cons k l =>
      have hh := h 0 (by simp)
      nlinarith only [hb,hh,sq_nonneg (x-y)]

lemma Record.one {l : List ℤ} (h : Record n x y t l) (hb : (n:ℤ)≤10*(x*y)) :
    direct n x y ∨ single n x y := by
  have hd := h.hd
  unfold disc at hd
  obtain ⟨ha,hc⟩ := h.mix
  rcases h.hl.one hb with rfl|⟨j,rfl⟩
  · left
    exact ⟨-t.A,t.C,t.B,by omega,hc,by linarith,by rw [neg_sq];exact h.he⟩
  obtain ⟨h₁,h₂⟩ := h.cen (by simp)
  right
  refine ⟨-t.A,t.C,t.B,j,by omega,hc,h₁,by linarith,h₂,h.hb _ (by simp),?_⟩
  rw [h.he]
  simp only [replay,List.foldl_cons,List.foldl_nil,lift]
  ring

end FourSquareRefinement.Nearest
