import Result
open Finset
namespace Quipu.Tree
variable {V : Type} [DecidableEq V] (T : Tree V)

/-- No nonempty subgraph can have minimum degree at least two. -/
theorem peel (A : Finset V) (ha : A ⊆ T.s) (hne : A.Nonempty) :
    ∃ x ∈ A, ∀ y ∈ A, T.edge x y → ∀ z ∈ A, T.edge x z → y = z := by
  obtain ⟨r,hr⟩ := hne
  obtain ⟨x,hx,mx⟩ := A.exists_max_image (fun v => T.d v r) ⟨r,hr⟩
  refine ⟨x,hx,?_⟩
  intro y hy ey z hz ez
  by_cases e : x = r
  · subst r
    have := mx y hy
    rw [T.zero,T.sym,(T.memN.mp ey.2).2] at this
    contradiction
  obtain ⟨w,_,_,f⟩ := T.step x (ha hx) r (ha hr) e
  have one (v) (hv : v ∈ A) (ev : T.edge x v) : v = w := by
    by_contra n; have := mx v hv; have := f v ev.2 n; omega
  exact (one y hy ey).trans (one z hz ez).symm

/-- An unordered tree edge, a vertex of the first line graph. -/
def isEdge (e : Finset V) := ∃ x y, T.edge x y ∧ e = {x,y}
/-- An unordered pair of distinct intersecting tree edges. -/
def twice (p : Finset (Finset V)) :=
  #p = 2 ∧ (∀ e ∈ p, T.isEdge e) ∧ ∃ x, ∀ e ∈ p, x ∈ e

def encode (u : V × Finset V) := u.2.image fun a => ({u.1,a} : Finset V)
lemma pairEq {x a b : V} (e : ({x,a} : Finset V) = {x,b}) : a = b := by
  have h : a ∈ ({x,b} : Finset V) := by rw [← e]; simp
  have g : b ∈ ({x,a} : Finset V) := by rw [e]; simp
  simp at h g
  grind
lemma sameCard (u : V × Finset V) : #(encode u) = #u.2 :=
  card_image_of_injective _ (fun _ _ h => pairEq h)
lemma center {u : V × Finset V} {e} (h : e ∈ encode u) : u.1 ∈ e := by
  obtain ⟨_,_,rfl⟩ := mem_image.mp h; simp
lemma belongs {u : V × Finset V} {x} : ({u.1,x} : Finset V) ∈ encode u ↔ x ∈ u.2 := by
  constructor
  · intro h
    obtain ⟨a,ha,e⟩ := mem_image.mp h
    rwa [← pairEq e]
  exact fun h => mem_image_of_mem _ h

lemma uniqueCenter {u : V × Finset V} (hu : T.valid u) {x}
    (h : ∀ e ∈ encode u, x ∈ e) : x = u.1 := by
  obtain ⟨a,b,n,e⟩ := card_eq_two.mp (T.memP.mp hu.2).2
  have l := h _ (belongs (u:=u) (x:=a) |>.mpr (by simp [e]))
  have r := h _ (belongs (u:=u) (x:=b) |>.mpr (by simp [e]))
  simp at l r; grind

lemma encodes {u : V × Finset V} (h : T.valid u) : T.twice (encode u) := by
  refine ⟨(sameCard u).trans (T.memP.mp h.2).2,?_,u.1,fun _ he => center he⟩
  intro e he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  exact ⟨_,_,⟨h.1,(T.memP.mp h.2).1 ha⟩,rfl⟩

lemma injective {u v : V × Finset V} (hu : T.valid u)
    (h : encode u = encode v) : u = v := by
  have ec : v.1 = u.1 := T.uniqueCenter hu (fun _ e => center (h ▸ e))
  apply Prod.ext ec.symm
  ext a
  rw [← belongs,← belongs (u:=v),h,ec]

lemma readEdge {x : V} {e} (he : T.isEdge e) (hx : x ∈ e) :
    x ∈ T.s ∧ ∃ y ∈ T.N x, e = {x,y} := by
  obtain ⟨a,b,⟨ha,hb⟩,rfl⟩ := he
  simp at hx
  rcases hx with rfl|rfl
  · exact ⟨ha,_,hb,rfl⟩
  · exact ⟨(T.memN.mp hb).1,_,T.rev ha hb,pair_comm _ _⟩

lemma decode {p} (h : T.twice p) : ∃ u, T.valid u ∧ encode u = p := by
  obtain ⟨hc,he,x,hx⟩ := h
  obtain ⟨e,f,n,rfl⟩ := card_eq_two.mp hc
  obtain ⟨hs,a,ha,rfl⟩ := T.readEdge (he e (by simp)) (hx e (by simp))
  obtain ⟨_,b,hb,rfl⟩ := T.readEdge (he f (by simp)) (hx f (by simp))
  have ab : a ≠ b := by rintro rfl; contradiction
  exact ⟨(x,{a,b}),⟨hs,T.pair ha hb ab⟩,by simp [encode]⟩

lemma literal {u v : V × Finset V} (hu : T.valid u) (hv : T.valid v) :
    T.adj u v ↔ encode u ≠ encode v ∧ ∃ e ∈ encode u, e ∈ encode v := by
  have ne : encode u ≠ encode v ↔ u ≠ v := not_congr
    ⟨fun h => T.injective hu h,fun e => congrArg encode e⟩
  rw [ne,adj,and_iff_right hu,and_iff_right hv]
  by_cases g : u.1 = v.1
  · rw [if_pos g]
    constructor
    · rintro ⟨n,a,ha,ka⟩
      exact ⟨fun e => n (congrArg Prod.snd e),_,belongs.mpr ha,by rw [g]; exact belongs.mpr ka⟩
    rintro ⟨n,e,h,k⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    rw [g] at k
    exact ⟨fun e => n (Prod.ext g e),a,ha,belongs.mp k⟩
  rw [if_neg g]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨fun e => g (congrArg Prod.fst e),_,belongs.mpr h,by rw [pair_comm]; exact belongs.mpr k⟩
  rintro ⟨_,e,h,k⟩
  have m := center k
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  simp [Ne.symm g] at m
  subst a
  rw [pair_comm] at k
  exact ⟨ha,belongs.mp k⟩
end Quipu.Tree

#print axioms Quipu.Tree.peel
#print axioms Quipu.Tree.encodes
#print axioms Quipu.Tree.decode
#print axioms Quipu.Tree.injective
#print axioms Quipu.Tree.literal
