import Count
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.Sum

namespace Oct
open Port
open Relation
instance : Finite Port := Finite.of_surjective (fun b : Bool × Bool => if b.1 then (if b.2 then N else W) else (if b.2 then S else E)) (by
  intro d; cases d
  · exact ⟨(true,true), rfl⟩
  · exact ⟨(true,false), rfl⟩
  · exact ⟨(false,true), rfl⟩
  · exact ⟨(false,false), rfl⟩)

variable {m n : ℕ} {u v r : V} {f g : Field}

theorem box_fin (m n : ℕ) : {v | inside m n v}.Finite := by
  let h : Fin m × Fin n × Port → V := fun z => (z.1, z.2.1, z.2.2)
  apply (Set.finite_range h).subset
  exact fun v hv => ⟨(⟨_,hv.1⟩,⟨_,hv.2⟩,v.2.2),rfl⟩

theorem connected (hr : inside m n r) (S' : V → Prop) (b : S' r)
    (c : ∀ u v, Edge m n u v → (S' u ↔ S' v)) :
    ∀ v, inside m n v → S' v := by
  have cell (x y : ℕ) (i : x < m) (j : y < n) (d : Port) :
      S' (x,y,d) ↔ S' (x,y,N) := by
    cases d with
    | N => rfl
    | W => exact (c _ _ (.a i j)).symm
    | S => exact ((c _ _ (.a i j)).trans (c _ _ (.b i j))).symm
    | E => exact c _ _ (.d i j)
  have sw (v) (hv : inside m n v) : S' v ↔ S' (0,0,N) := by
    obtain ⟨x,y,d⟩ := v
    change x < m ∧ y < n at hv
    rw [cell x y hv.1 hv.2]
    clear d
    induction x with
    | succ x ih =>
      exact (cell x y (by omega) hv.2 E |>.symm.trans
        ((c _ _ (.h hv.1 hv.2)).trans (cell _ _ hv.1 hv.2 W))).symm.trans (ih (by omega))
    | zero =>
      induction y with
      | zero => rfl
      | succ y ih =>
        exact ((c _ _ (.v hv.1 hv.2)).trans (cell _ _ hv.1 hv.2 S)).symm.trans (ih (by omega))
  exact fun v hv => (sw v hv).mpr ((sw r hr).mp b)

def Ranked (m n : ℕ) (f : Field) (t : V → ℤ) :=
  ∀ u v, Edge m n u v → (f u v = 1 ∧ t u < t v) ∨ (f u v = 0 ∧ t v < t u)

theorem ranks (hf : Valid m n r f) : ∃ t, Ranked m n f t := by
  obtain ⟨M,t,hm,e⟩ := hf.order
  refine ⟨t, fun u v a => ?_⟩
  have h := e u v a
  have := hf.bits u v a
  rcases (show f u v = 0 ∨ f u v = 1 by omega) with b|b <;> simp [b] at h ⊢ <;> omega

theorem bounded (m n : ℕ) (t : V → ℤ) :
    ∃ B : ℤ, 0 < B ∧ ∀ u, inside m n u → -B < t u ∧ t u < B := by
  classical
  let s := (box_fin m n).toFinset
  refine ⟨↑(s.sup fun v => (t v).natAbs) + 1, by omega, fun v i => ?_⟩
  have hv : v ∈ s := by simpa [s] using i
  have h := Finset.le_sup (f := fun v => (t v).natAbs) hv
  omega

def EquivOn (m n : ℕ) (f g : Field) :=
  ∃ t, Grad m n (fun u v => f u v - g u v) t

theorem equiv_unique (hf : Valid m n r f) (hg : Valid m n r g)
    {p : Field} (a : EquivOn m n f p) (b : EquivOn m n g p) : f = g := by
  obtain ⟨s,a⟩ := a
  obtain ⟨t,b⟩ := b
  have h : Grad m n (fun u v => f u v - g u v) (fun v => s v - t v) := by
    intro u v e
    specialize a u v e
    specialize b u v e
    dsimp only at a b ⊢
    omega
  exact grad_unique hf hg h

def reached (m n : ℕ) (r : V) (f : Field) : Set V :=
  {v | ReflTransGen (Arrow m n f) r v}

theorem expand {t : V → ℤ} (ht : Ranked m n f t) (hr : inside m n r) :
    ∃ g t', Ranked m n g t' ∧ EquivOn m n g f ∧
    reached m n r f ⊆ reached m n r g ∧
    (reached m n r g ⊆ reached m n r f → ∀ v, inside m n v → v ∈ reached m n r f) := by
  classical
  let R := reached m n r f
  let s : V → ℤ := fun u => if u ∈ R then 0 else 1
  let g : Field := fun u v => f u v + s v - s u
  obtain ⟨B,hB,h⟩ := bounded m n t
  let t' : V → ℤ := fun v => t v + 2*B*s v
  have step (u v) (e : Arrow m n f u v) (i : u ∈ R) : v ∈ R :=
    ReflTransGen.tail (show ReflTransGen _ r u from i) e
  have hg : Ranked m n g t' := by
    intro u v e
    have p := h u (endpoints e).1
    have q := h v (endpoints e).2
    rcases ht u v e with ⟨a,b⟩|⟨a,b⟩
    · have z := step u v (.inl ⟨e,a⟩)
      by_cases i : u ∈ R <;> by_cases j : v ∈ R <;> simp [g,t',s,i,j,a] <;> first | omega | tauto
    · have z := step v u (.inr ⟨e,a⟩)
      by_cases i : u ∈ R <;> by_cases j : v ∈ R <;> simp [g,t',s,i,j,a] <;> first | omega | tauto
  have sub : R ⊆ reached m n r g := by
    intro v hv
    change ReflTransGen (Arrow m n f) r v at hv
    change ReflTransGen (Arrow m n g) r v
    induction hv with
    | refl => exact .refl
    | @tail u v p a ih =>
      have i : u ∈ R := p
      have j := step u v a i
      exact ih.tail (by simpa [Arrow,g,s,i,j] using a)
  refine ⟨g,t',hg,⟨s,?_⟩,sub,?_⟩
  · intro u v e
    dsimp [g]
    omega
  intro rev
  apply connected hr (· ∈ R) ReflTransGen.refl
  intro u v e
  constructor
  · intro i
    by_contra j
    have a : g u v = 1 := by
      rcases ht u v e with ⟨a,b⟩|⟨a,b⟩
      · exact (j (step u v (.inl ⟨e,a⟩) i)).elim
      · simp [g,s,i,j,a]
    exact j (rev (ReflTransGen.tail (sub i) (.inl ⟨e,a⟩)))
  · intro j
    by_contra i
    have a : g u v = 0 := by
      rcases ht u v e with ⟨a,b⟩|⟨a,b⟩
      · simp [g,s,i,j,a]
      · exact (i (step v u (.inr ⟨e,a⟩) j)).elim
    exact i (rev (ReflTransGen.tail (sub j) (.inr ⟨e,a⟩)))

theorem realize {t : V → ℤ} (h : Ranked m n f t) (hr : inside m n r) :
    ∃ g : Orient m n r, EquivOn m n g.val f := by
  classical
  let sets := {s : Set V | ∃ g t', Ranked m n g t' ∧ EquivOn m n g f ∧ s = reached m n r g}
  have fin : sets.Finite := by
    apply (box_fin m n).powerset.subset
    rintro _ ⟨g,_,_,_,rfl⟩ v p
    change ReflTransGen (Arrow m n g) r v at p
    cases p with
    | refl => exact hr
    | tail _ e =>
      rcases e with ⟨e,_⟩|⟨e,_⟩
      · exact (endpoints e).2
      · exact (endpoints e).1
  have ne : sets.Nonempty :=
    ⟨_,f,t,h,⟨fun _ => 0,fun u v _ => by simp⟩,rfl⟩
  obtain ⟨_,⟨g,t',hg,⟨w,hw⟩,rfl⟩,maxi⟩ := fin.exists_maximalFor id sets ne
  obtain ⟨p,l,hp,⟨s,hs⟩,sub,done⟩ := expand hg hr
  have ep : EquivOn m n p f := by
    refine ⟨fun v => s v + w v,fun u v e => ?_⟩
    specialize hw u v e
    specialize hs u v e
    dsimp only at hw hs ⊢
    omega
  have all := done (maxi (j := reached m n r p) ⟨p,l,hp,ep,rfl⟩ sub)
  let a : Field := fun u v => if Edge m n u v then g u v else 0
  have eq (u v) (e : Edge m n u v) : a u v = g u v := if_pos e
  refine ⟨⟨a,?_,?_,?_,?_⟩,w,?_⟩
  · intro u v e
    exact if_neg e
  · intro u v e
    rw [eq u v e]
    rcases hg u v e with ⟨b,_⟩|⟨b,_⟩ <;> omega
  · obtain ⟨B,b,z⟩ := bounded m n t'
    refine ⟨2*B,t',by omega,fun u v e => ?_⟩
    have := z u (endpoints e).1
    have := z v (endpoints e).2
    rw [eq u v e]
    rcases hg u v e with ⟨b,_⟩|⟨b,_⟩ <;> rw [b] <;> simp only [mul_one,mul_zero] <;> omega
  · intro v i
    refine ReflTransGen.mono (r := Arrow m n g) ?_ _ _ (all v i)
    intro u v e
    rcases e with ⟨e,b⟩|⟨e,b⟩
    · exact .inl ⟨e,(eq _ _ e).trans b⟩
    · exact .inr ⟨e,(eq _ _ e).trans b⟩
  · intro u v e
    dsimp only
    rw [eq u v e]
    exact hw u v e
end Oct
