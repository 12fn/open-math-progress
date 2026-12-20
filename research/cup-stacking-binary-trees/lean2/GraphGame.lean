import Cup.Graph

/-! An interface stated entirely on the vertices of a Mathlib graph. -/
namespace Cup
namespace Game

variable {α : Type} [DecidableEq α]

/-- Both endpoints have cups, and the entire source stack moves by
its own size in graph distance. -/
def Jump (G : SimpleGraph α) (a b : α → ℕ) : Prop :=
  ∃ u v : α, u ≠ v ∧ 0 < a u ∧ 0 < a v ∧ G.dist u v = a u ∧
    b = fun x => if x = u then 0 else if x = v then a u + a v else a x

def Target (G : SimpleGraph α) (s : α) : Prop :=
  Relation.ReflTransGen (Jump G) (fun _ => 1)
    (fun x => if x = s then Nat.card α else 0)

def Stackable (G : SimpleGraph α) : Prop := ∀ s : α, Target G s

end Game

def restrictBoard (h : ℕ) (a : Config) : TV h → ℕ := fun x => a x.1

theorem Step.graph {h a b} (p : Step h a b) :
    Game.Jump (treeGraph h) (restrictBoard h a) (restrictBoard h b) := by
  cases p with
  | mk u v hu hv ha hb hd =>
    refine ⟨⟨u,hu⟩,⟨v,hv⟩,?_,Nat.pos_of_ne_zero ha,Nat.pos_of_ne_zero hb,?_,?_⟩
    · intro e
      have eq : u = v := congrArg Subtype.val e
      subst v
      exact ha (hd.symm.trans (dist_self _))
    · rw [treeGraph_dist]
      exact hd
    · funext x
      simp [restrictBoard,move,Subtype.ext_iff]

theorem Reach.graph {h a b} (r : Reach h a b) :
    Relation.ReflTransGen (Game.Jump (treeGraph h)) (restrictBoard h a) (restrictBoard h b) := by
  induction r with
  | refl => exact .refl
  | tail _ p ih => exact .tail ih p.graph

theorem Solvable.graph {h : ℕ} (s : TV h) (hs : Solvable h s.val) :
    Game.Target (treeGraph h) s := by
  have i : restrictBoard h (init h) = fun _ => 1 := by
    funext x; simp [restrictBoard,init,x.property]
  have f : restrictBoard h (solved h s.val) =
      fun x => if x = s then Nat.card (TV h) else 0 := by
    funext x
    simp only [restrictBoard,solved,card_TV,Subtype.ext_iff]
  unfold Game.Target
  have r := hs.2.graph
  rw [i,f] at r
  exact r

end Cup
