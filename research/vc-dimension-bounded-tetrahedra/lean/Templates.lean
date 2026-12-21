import Perturb

noncomputable section
namespace Tetra
abbrev Z := Triple ℤ

def liftV (z : Z) : E := (z.1,z.2.1,z.2.2)

lemma dot_cast (a b : Z) : dot (liftV a) (liftV b) = (dot a b : ℤ) := by
  simp [liftV,dot]

lemma det_cast (a b c : Z) : det (liftV a) (liftV b) (liftV c) = (det a b c : ℤ) := by
  simp [liftV,det,dot,cross]

lemma weights_cast (n : J → Z) (j : J) :
    weights (fun k => liftV (n k)) j = (weights n j : ℤ) := by
  fin_cases j <;> simp [weights, det_cast]

structure Face where
  n : Z
  b : ℤ
  a : I
  c : I
  d : I

abbrev Tag := I × Bool
structure Row where
  w : Tag
  x : Tag
  y : Tag
  z : Tag
  f : J → Face

def fits (r : Row) (s : I → Bool) :=
  s r.w.1 = r.w.2 ∧ s r.x.1 = r.x.2 ∧ s r.y.1 = r.y.2 ∧ s r.z.1 = r.z.2

abbrev allowed (r : Row) (i : I) (t : Bool) :=
  (i = r.w.1 → t = r.w.2) ∧ (i = r.x.1 → t = r.x.2) ∧
  (i = r.y.1 → t = r.y.2) ∧ (i = r.z.1 → t = r.z.2)

lemma fits_allowed {r : Row} {s : I → Bool} (h : fits r s) (i : I) : allowed r i (s i) := by
  obtain ⟨hw,hx,hy,hz⟩ := h
  exact ⟨fun e => e.symm ▸ hw, fun e => e.symm ▸ hx, fun e => e.symm ▸ hy, fun e => e.symm ▸ hz⟩

abbrev valid (p : I → Z) (r : Row) :=
  (∀ j, 0 < (r.f j).b) ∧
  (∀ j, 0 < weights (fun k => (r.f k).n) j) ∧
  (∀ j, det (p (r.f j).a) (p (r.f j).c) (p (r.f j).d) ≠ 0) ∧
  (∀ j i, dot (r.f j).n (p i) = (r.f j).b →
    i = (r.f j).a ∨ i = (r.f j).c ∨ i = (r.f j).d) ∧
  (∀ i, allowed r i true → ∀ j, dot (r.f j).n (p i) ≤ (r.f j).b) ∧
  (∀ i, allowed r i false → ∃ j, (r.f j).b ≤ dot (r.f j).n (p i))

theorem certify {p : I → Z} {r : Row} {s : I → Bool} (h : valid p r) (e : fits r s) :
    Realizes (fun i => liftV (p i)) s := by
  obtain ⟨hb,hp,hn,he,hi,ho⟩ := h
  apply perturb _ _ (fun j => liftV (r.f j).n) (fun j => ((r.f j).b : ℝ))
  · intro j
    exact_mod_cast hb j
  · intro j
    rw [weights_cast]
    exact_mod_cast hp j
  · intro j
    have hd : det (liftV (p (r.f j).a)) (liftV (p (r.f j).c)) (liftV (p (r.f j).d)) ≠ 0 := by
      rw [det_cast]
      exact_mod_cast hn j
    let g := fun i => if s i then (-1:ℝ) else 1
    obtain ⟨d,ha,hc,hf⟩ := solve hd (g (r.f j).a) (g (r.f j).c) (g (r.f j).d)
    refine ⟨d, fun i hi' => ?_⟩
    rw [dot_cast] at hi'
    rcases he j i (by exact_mod_cast hi') with rfl | rfl | rfl
    · exact ha
    · exact hc
    · exact hf
  · intro i h
    have a := fits_allowed e i
    rw [h] at a
    intro j
    rw [dot_cast]
    exact_mod_cast hi i a j
  · intro i h
    have a := fits_allowed e i
    rw [h] at a
    obtain ⟨j,hj⟩ := ho i a
    refine ⟨j, ?_⟩
    rw [dot_cast]
    exact_mod_cast hj

end Tetra
