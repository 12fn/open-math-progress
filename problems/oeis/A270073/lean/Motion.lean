import Polar
namespace FourSquareRefinement.Frame

lemma minWord {α : Type} (f : List α → ℕ) :
    ∃ w : List α, ∀ l, f w ≤ f l := by
  classical
  have hex : ∃ n, ∃ w, f w = n := ⟨_, [], rfl⟩
  obtain ⟨w,hw⟩ := Nat.find_spec hex
  exact ⟨w,fun l => hw ▸ Nat.find_min' hex (show ∃ w, f w = f l from ⟨l,rfl⟩)⟩

def revStep : Move → Move
  | .exchange => .exchange
  | .negate => .negate
  | .minus => .plus
  | .plus => .minus
  | .up => .down
  | .down => .up

lemma stepInverse (p : Frame) (m : Move) : (p.step m).step (revStep m) = p := by
  cases p
  cases m <;> simp only [step,revStep] <;> try rfl
  all_goals congr 1 <;> ring

lemma actAppend (p : Frame) (w l : List Move) : p.act (w ++ l) = (p.act w).act l := by
  induction w generalizing p <;> simp_all [act]

lemma actInverse (p : Frame) (w : List Move) : (p.act w).act (w.reverse.map revStep) = p := by
  induction w generalizing p with
  | nil => rfl
  | cons j w ih =>
    rw [List.reverse_cons,List.map_append,act,actAppend,ih]
    exact stepInverse p j

lemma actNZ {p : Frame} (hp : p.NZ) (w : List Move) : (p.act w).NZ := by
  have hz (v : Frame) (m : Move) (hv : v.NZ) : (v.step m).NZ := by
    cases m <;> simp only [NZ,step] at * <;> omega
  induction w generalizing p with
  | nil => exact hp
  | cons j w ih => exact ih (hz p j hp)

lemma actDot (p u : Frame) (w : List Move) :
    (p.act w).minusDot (u.act w) = p.minusDot u := by
  induction w generalizing p u with
  | nil => rfl
  | cons j w ih =>
    rw [act,act,ih]
    cases j <;> simp only [minusDot,step] <;> ring


def revChange : Change → Change
  | .negS => .negS
  | .negT => .negT
  | .minus => .plus
  | .plus => .minus
  | .shear j => .shear (-j)
  | .drift j => .drift (-j)

lemma changeInverse (p : Frame) (m : Change) :
    (p.change m).change (revChange m) = p := by
  cases p
  cases m <;> simp only [change,revChange] <;> congr 1 <;> ring

lemma walkAppend (p : Frame) (w l : List Change) :
    p.walk (w ++ l) = (p.walk w).walk l := by
  induction w generalizing p <;> simp_all [walk]

lemma walkInverse (p : Frame) (w : List Change) :
    (p.walk w).walk (w.reverse.map revChange) = p := by
  induction w generalizing p with
  | nil => rfl
  | cons j w ih =>
    rw [List.reverse_cons,List.map_append,walk,walkAppend,ih]
    exact changeInverse p j

lemma notNZ (p : Frame) : ¬p.NZ ↔ p = ⟨0,0,0,0⟩ := by
  cases p; simp [NZ]

lemma walkNZ {p : Frame} (hp : p.NZ) (w : List Change) : (p.walk w).NZ := by
  have hz (v : Frame) (m : Change) (hv : v.NZ) : (v.change m).NZ := by
    by_contra h
    have h₁ := changeInverse v m
    rw [(notNZ _).mp h] at h₁
    apply (notNZ _).mpr _ hv
    rw [← h₁]
    cases revChange m <;> simp [change]
  induction w generalizing p with
  | nil => exact hp
  | cons j w ih => exact ih (hz p j hp)

lemma walkDot (p u : Frame) (w : List Change) :
    (p.walk w).plusDot (u.walk w) = p.plusDot u := by
  induction w generalizing p u with
  | nil => rfl
  | cons j w ih =>
    rw [walk,walk,ih]
    cases j <;> simp only [plusDot,change] <;> ring

end FourSquareRefinement.Frame
