import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Tactic

/-! The first component is the lifted cost. The second is a phase in R/Z.
Equality of phases on each minimizing pair encodes the kernel of the
edge matrix acting on a torus. -/
noncomputable section
namespace Cel
abbrev Circle1 := AddCircle (1 : ℝ)
abbrev D := ℝ × Circle1
def r (x : ℝ) : D := (x,0)
@[simp] theorem r_fst (x : ℝ) : (r x).1 = x := rfl
@[simp] theorem r_snd (x : ℝ) : (r x).2 = 0 := rfl

-- A tie on at least one pair with equal phases.
def tri (a b c : D) : Prop :=
  (a = b ∧ a.1 ≤ c.1) ∨ (a = c ∧ a.1 ≤ b.1) ∨ (b = c ∧ b.1 ≤ a.1)

variable {I : Type} [LinearOrder I] [OrderTop I]

structure Heights (I : Type) [LinearOrder I] where
  h : I → ℝ
  c : I → ℝ
  L : ℝ
  C : ℝ
  T : ℝ
  pos : ∀ i, 0 < h i
  mono : StrictMono h
  low : ∀ i, h i ≤ L
  sep : ∀ {i j}, i < j → c i + L < c j
  mid : ∀ i, L < c i
  high : ∀ i, c i ≤ C
  big : 2*C + 3*L < T

def many (x : D) (f : I → D) : Prop :=
  (x = 0 ∧ ∀ i, 0 ≤ (f i).1) ∨
  (∃ i, f i = 0 ∧ 0 ≤ x.1 ∧ ∀ k, 0 ≤ (f k).1) ∨
  (∃ i, f i = x ∧ x.1 ≤ 0 ∧ ∀ k, x.1 ≤ (f k).1) ∨
  (∃ i j, i ≠ j ∧ f i = f j ∧ (f i).1 ≤ 0 ∧ (f i).1 ≤ x.1 ∧
    ∀ k, (f i).1 ≤ (f k).1)

variable (H : Heights I)
def link (i : I) (x a : D) : Prop :=
  if i = ⊤ then a = x else tri (r (H.c i)) x a

@[ext] structure Point (I : Type) where
  x : D
  y : D
  a : I → D
  b : I → D
  w : I → D

def F (s : Point I) (i : I) := r H.T + s.a i + 3 • s.w i
def G (s : Point I) (i : I) := r (H.T + 2 * H.h i) + s.b i + 3 • s.w i

omit [OrderTop I] in
@[simp] lemma F_fst (s : Point I) (i : I) :
    (F H s i).1 = H.T + (s.a i).1 + 3 * (s.w i).1 := by simp [F]
omit [OrderTop I] in
@[simp] lemma G_fst (s : Point I) (i : I) :
    (G H s i).1 = H.T + 2 * H.h i + (s.b i).1 + 3 * (s.w i).1 := by simp [G]

structure Good (s : Point I) : Prop where
  a : ∀ i, link H i s.x (s.a i)
  b : ∀ i, link H i s.y (s.b i)
  dist : ∀ i, tri 0 (s.a i + s.w i) (s.b i + r (H.h i) + s.w i)
  f : many s.x (F H s)
  g : many s.y (G H s)

def Active (s : Point I) (i : I) := (F H s i).1 ≤ 0 ∨ (G H s i).1 ≤ 0
def Large (s : Point I) (i : I) := H.C < (s.a i).1 ∧ H.C < (s.b i).1
def EqualCost (s : Point I) (i : I) := (s.a i).1 = (s.b i).1 + H.h i

variable {H} {s : Point I} {i j : I} {x a : D}

omit [OrderTop I] in
lemma Heights.cp (H : Heights I) (i : I) : 0 < H.c i :=
  (H.pos i).trans ((H.low i).trans_lt (H.mid i))
omit [OrderTop I] in
lemma Heights.lt (H : Heights I) {i j : I} (ij : i < j) : H.c i < H.c j := by
  linarith [H.sep ij, H.low i, H.pos i]

lemma link.top (e : link H (⊤ : I) x a) : a = x := by simpa [link] using e
lemma link.below (e : link H i x a) (h : x.1 < H.c i) : a = x := by
  unfold link at e
  split at e
  · exact e
  rcases e with ⟨e,_⟩|⟨_,le⟩|⟨e,_⟩
  · rw [← e] at h
    exact False.elim (lt_irrefl _ h)
  · exact False.elim (h.not_ge le)
  · exact e.symm
lemma link.above (e : link H i x a) (ne : i ≠ ⊤) (h : H.c i < x.1) :
    a = r (H.c i) := by
  rw [link, if_neg ne] at e
  rcases e with ⟨e,_⟩|⟨e,_⟩|⟨_,le⟩
  · rw [← e] at h
    exact False.elim (lt_irrefl _ h)
  · exact e.symm
  · exact False.elim (h.not_ge le)
lemma link.bound (e : link H i x a) :
    min x.1 (H.c i) ≤ a.1 := by
  unfold link at e
  split at e
  · rw [e]; exact min_le_left _ _
  rcases e with ⟨_,l⟩|⟨p,_⟩|⟨p,_⟩
  · exact (min_le_right _ _).trans l
  · rw [← p]; exact min_le_right _ _
  · rw [← p]; exact min_le_left _ _
lemma link.large (e : link H i x a) (ne : i ≠ ⊤) (h : H.C < a.1) :
    x = r (H.c i) := by
  rw [link, if_neg ne] at e
  rcases e with ⟨p,_⟩|⟨p,_⟩|⟨p,l⟩
  · exact p.symm
  · rw [← p] at h
    exact False.elim (h.not_ge (H.high i))
  · rw [p] at l
    exact False.elim (h.not_ge (l.trans (H.high i)))

omit [OrderTop I] in
lemma active_eq_of_dist (d : tri 0 (s.a i + s.w i) (s.b i + r (H.h i) + s.w i)) (act : Active H s i) (sm : ¬ Large H s i) :
    s.a i = s.b i + r (H.h i) := by
  unfold Large at sm
  unfold Active at act
  simp only [F_fst, G_fst] at act
  unfold tri at d
  rcases d with ⟨e,l⟩|⟨e,l⟩|⟨e,_⟩
  · have q := congrArg Prod.fst e
    simp only [Prod.fst_add, Prod.fst_zero, r_fst] at l q
    exfalso
    apply sm
    rcases act with h|h <;> constructor <;> linarith [H.pos i, H.big, H.low i]
  · have q := congrArg Prod.fst e
    simp only [Prod.fst_add, Prod.fst_zero, r_fst] at l q
    exfalso
    apply sm
    rcases act with h|h <;> constructor <;> linarith [H.pos i, H.big, H.low i]
  · exact add_right_cancel e

lemma Good.active_eq (g : Good H s) (act : Active H s i) (sm : ¬ Large H s i) :
    s.a i = s.b i + r (H.h i) := active_eq_of_dist (g.dist i) act sm

lemma Good.equal (g : Good H s) (act : Active H s i) (sm : ¬ Large H s i) :
    EqualCost H s i := congrArg Prod.fst (g.active_eq act sm)

lemma Good.pair (g : Good H s) (ij : i < j) (ei : EqualCost H s i) (ej : EqualCost H s j) :
    ((s.y).1 = H.c i - H.h i ∧ (s.x).1 = H.c i - H.h i + H.h j) := by
  unfold EqualCost at ei ej
  have ni := ne_top_of_lt ij
  have lo : s.x.1 ≤ H.c i ∨ s.y.1 ≤ H.c i := by
    by_contra! l
    rw [(g.a i).above ni l.1, (g.b i).above ni l.2, r_fst] at ei
    linarith [H.pos i]
  have xj : s.x.1 < H.c j := by
    rcases lo with l|l
    · exact l.trans_lt (H.lt ij)
    rw [(g.b j).below (l.trans_lt (H.lt ij))] at ej
    by_contra! hj
    have b := (g.a j).bound
    rw [min_eq_right hj] at b
    linarith [H.sep ij, H.low j]
  rw [(g.a j).below xj] at ej
  have yj : s.y.1 < H.c j := by
    by_contra! hj
    have b := (g.b j).bound
    rw [min_eq_right hj] at b
    linarith [H.pos j]
  rw [(g.b j).below yj] at ej
  have yi : s.y.1 < H.c i := by
    by_contra! hi
    have b := (g.b i).bound
    rw [min_eq_right hi] at b
    rw [(g.a i).above ni (by linarith [H.pos j]), r_fst] at ei
    linarith [H.pos i]
  rw [(g.b i).below yi] at ei
  have xi : H.c i < s.x.1 := by
    by_contra! hi
    have a' := (g.a i).bound
    rw [min_eq_left hi] at a'
    linarith [H.mono ij]
  rw [(g.a i).above ni xi, r_fst] at ei
  constructor <;> linarith

end Cel
