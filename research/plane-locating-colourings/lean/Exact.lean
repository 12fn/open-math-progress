import Geometry
import Q7
open Finset
namespace Plane

variable {F : Type} [Field F] {K : Type}

-- Same-part test in the incidence graph.
def part : S F ⊕ S F → Bool := Sum.elim (fun _ => false) (fun _ => true)
noncomputable def distCode (c : S F ⊕ S F → K) (v : S F ⊕ S F) (i : K) : ℕ := by
  classical
  exact if c v = i then 0 else if seesC adj c v i then 1
    else if ∃ w, c w = i ∧ part w = part v then 2
    else if ∃ w, c w = i then 3 else 4

def Loc (c : S F ⊕ S F → K) : Prop :=
  (∀ v w, adj v w → c v ≠ c w) ∧
    ∀ v w, c v = c w → distCode c v = distCode c w → v = w

theorem loc_of_nl {c : S F ⊕ S F → K} (h : NL adj c) : Loc c := by
  classical
  refine ⟨h.1,?_⟩
  intro v w own e
  apply h.2 v w own
  funext i
  apply propext
  by_cases hi : c v = i
  · have off (u) (hu : c u = i) : ¬seesC adj c u i := by
      rintro ⟨a,ha,hc⟩
      exact h.1 u a ha (hu.trans hc.symm)
    simp [off v hi,off w (own.symm.trans hi)]
  have a := congrFun e i
  simp only [distCode,← own, if_neg hi] at a
  split_ifs at a <;> first | contradiction | tauto

theorem loc_inj {c : S F ⊕ S F → K} (h : Loc c)
    {v w} (own : c v = c w) (s : seesC adj c v = seesC adj c w)
    (same : part v = part w ∨ ∀ i b, ∃ u, c u = i ∧ part u = b) : v = w := by
  apply h.2 v w own
  funext i
  have e₁ : c v = i ↔ c w = i := by rw [own]
  have e₂ : seesC adj c v i ↔ seesC adj c w i := Iff.of_eq (congrFun s i)
  have e₃ : (∃ u, c u = i ∧ part u = part v) ↔ (∃ u, c u = i ∧ part u = part w) := by
    rcases same with eq|all
    · rw [eq]
    · exact iff_of_true (all _ _) (all _ _)
  classical
  exact if_congr e₁ rfl (if_congr e₂ rfl (if_congr e₃ rfl rfl))

namespace OrderSeven
variable [Fintype F] [DecidableEq F]
theorem noSix (ord : Fintype.card F = 7) (c : S F ⊕ S F → C) : ¬Loc c := by
  intro h
  let G := design ord
  let p (x : S F) := c (.inl x)
  let l (x : S F) := c (.inr x)
  have left (x : S F) (i : C) : seesC adj c (.inl x) i ↔ i ∈ word G l x := by
    simp [seesC,adj,Sum.exists,word,G,design,blk,l]
  have right (x : S F) (i : C) : seesC adj c (.inr x) i ↔ i ∈ word G p x := by
    simp [seesC,adj,Sum.exists,word,G,design,blk,p,mirror x]
  have free (v) : ¬seesC adj c v (c v) := by
    rintro ⟨w,ha,hc⟩
    exact h.1 v w ha hc.symm
  have hp : valid G p l := by
    refine ⟨fun x hx => free _ ((left x _).mpr hx),?_⟩
    intro x y co we
    exact Sum.inl.inj (loc_inj h (v:=.inl x) (w:=.inl y) co
      (by funext i; exact propext (by rw [left,left,we])) (Or.inl rfl))
  have hl : valid G l p := by
    refine ⟨fun x hx => free _ ((right x _).mpr hx),?_⟩
    intro x y co we
    exact Sum.inr.inj (loc_inj h (v:=.inr x) (w:=.inr y) co
      (by funext i; exact propext (by rw [right,right,we])) (Or.inl rfl))
  apply exclusion G hp hl
  intro fp fl x y co we
  have all (i : C) (b : Bool) : ∃ u, c u = i ∧ part u = b := by
    cases b
    · obtain ⟨a,ha⟩ := card_pos.mp (fp i)
      exact ⟨.inl a,(mem_filter.mp ha).2,rfl⟩
    · obtain ⟨a,ha⟩ := card_pos.mp (fl i)
      exact ⟨.inr a,(mem_filter.mp ha).2,rfl⟩
  have e := loc_inj h (v:=.inl x) (w:=.inr y) co
    (by funext i; exact propext (by rw [left,right,we])) (Or.inr all)
  contradiction

theorem exact7 :
    HasNL (@adj Q7.K _) 7 ∧
    (∃ c : S Q7.K ⊕ S Q7.K → Fin 7, Loc c) ∧
    (∀ c : S Q7.K ⊕ S Q7.K → Fin 6, ¬Loc c) ∧
    ¬HasNL (@adj Q7.K _) 6 := by
  have ord : Fintype.card Q7.K = 7 := ZMod.card _
  obtain ⟨c,h⟩ := Q7.upper
  refine ⟨Q7.upper,⟨c,loc_of_nl h⟩,noSix ord,?_⟩
  rintro ⟨d,hd⟩
  exact noSix ord d (loc_of_nl hd)

#print axioms Plane.OrderSeven.noSix
#print axioms Plane.OrderSeven.exact7
end OrderSeven
end Plane
