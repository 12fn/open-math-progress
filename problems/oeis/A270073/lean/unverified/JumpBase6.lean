import TwoMain6
namespace FourSquareRefinement.Nearest
open River
variable {n : ℕ} {x y a b c D j L R u : ℤ} {s t : State}

def drop (s : State) (j : ℤ) : State := ⟨s.C-2*j*s.B+j^2*s.A,s.B-j*s.A,s.A⟩
def lift (s : State) (j : ℤ) : State := ⟨s.C,s.B+j*s.C,s.A+2*j*s.B+j^2*s.C⟩
def replay (s : State) (l : List ℤ) := l.foldl lift s

lemma restore (s : State) (j : ℤ) : lift (drop s j) j=s := by
  cases s
  simp only [drop,lift,State.mk.injEq]
  exact ⟨trivial, by ring, by ring⟩

lemma lift_disc (s : State) (j : ℤ) : disc (lift s j)=disc s := by
  simp only [disc,lift];ring

lemma drop_disc (s : State) (j : ℤ) : disc (drop s j)=disc s := by
  rw [← lift_disc (drop s j) j,restore]

lemma replay_disc (s : State) (l : List ℤ) : disc (replay s l)=disc s := by
  induction l generalizing s with
  | nil => rfl
  | cons j l ih => exact (ih (lift s j)).trans (lift_disc s j)

lemma undo {l : List ℤ} (h : replay t l=drop s j) : replay t (l++[j])=s := by
  simp only [replay,List.foldl_append,List.foldl_cons,List.foldl_nil]
  exact (congrArg (fun v => lift v j) h).trans (restore _ _)

lemma choose (ha : 0<s.A) : ∃ j, 2*|(drop s j).B|≤ s.A := by
  obtain ⟨j,hj⟩ := PivotMin.center_signed ha.ne' s.B
  rw [abs_of_pos ha,mul_comm s.A] at hj
  exact ⟨j,hj⟩

end FourSquareRefinement.Nearest
