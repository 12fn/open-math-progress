import Root
namespace Oct
open Port
variable {m n a b c d : ℕ} {r s q : V}


theorem glue (hr : inside m n r)
    (i j : V → V)
    (ei : ∀ u v, Edge a b u v → Edge m n (i u) (i v))
    (ej : ∀ u v, Edge c d u v → Edge m n (j u) (j v))
    (join : ∀ t l : V → ℤ,
      (∀ u v, Edge a b u v → t u ≠ t v) →
      (∀ u v, Edge c d u v → l u ≠ l v) →
      ∃ h : V → ℤ, (∀ u v, Edge m n u v → h u ≠ h v) ∧
        (∀ v, inside a b v → h (i v) = 2*t v) ∧
        (∀ v, inside c d v → h (j v) = 2*l v + 1)) :
    a₀ a b s * a₀ c d q ≤ a₀ m n r := by
  classical
  let pull (i : V → V) (f : Field) : Field := fun u v => f (i u) (i v)
  have make (z : Orient a b s × Orient c d q) : ∃ g : Orient m n r,
      EquivOn a b z.1.val (pull i g.val) ∧ EquivOn c d z.2.val (pull j g.val) := by
    obtain ⟨t,ht⟩ := ranks z.1.property
    obtain ⟨l,hl⟩ := ranks z.2.property
    obtain ⟨h,hh,hi,hj⟩ := join t l
      (fun u v e => by rcases ht u v e with ⟨_,p⟩|⟨_,p⟩ <;> omega)
      (fun u v e => by rcases hl u v e with ⟨_,p⟩|⟨_,p⟩ <;> omega)
    let p : Field := fun u v => if h u < h v then 1 else 0
    have hp : Ranked m n p h := by
      intro u v e
      have := hh u v e
      unfold p
      split <;> omega
    obtain ⟨g,w,hw⟩ := realize hp hr
    refine ⟨g,⟨fun v => -w (i v),?_⟩,⟨fun v => -w (j v),?_⟩⟩
    · intro u v e
      have z' := hw _ _ (ei _ _ e)
      dsimp only [pull,p] at z' ⊢
      rw [hi u (endpoints e).1, hi v (endpoints e).2] at z'
      rcases ht u v e with ⟨x,y⟩|⟨x,y⟩ <;> split at z' <;> omega
    · intro u v e
      have z' := hw _ _ (ej _ _ e)
      dsimp only [pull,p] at z' ⊢
      rw [hj u (endpoints e).1, hj v (endpoints e).2] at z'
      rcases hl u v e with ⟨x,y⟩|⟨x,y⟩ <;> split at z' <;> omega
  choose G hG using make
  unfold a₀
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective G
  intro z z' he
  have e := hG z
  rw [he] at e
  exact Prod.ext (Subtype.ext (equiv_unique z.1.property z'.1.property e.1 (hG z').1))
    (Subtype.ext (equiv_unique z.2.property z'.2.property e.2 (hG z').2))

def shift (x y : ℕ) (v : V) : V := (x+v.1,y+v.2.1,v.2.2)
def back (x y : ℕ) (v : V) : V := (v.1-x,v.2.1-y,v.2.2)
theorem moved {x y : ℕ} (hi : x+a ≤ m) (hj : y+b ≤ n)
    (u v) (e : Edge a b u v) : Edge m n (shift x y u) (shift x y v) := by
  cases e <;> dsimp [shift] <;> constructor <;> omega

theorem stays {u v} (e : Edge m n u v) (i : inside a b u) (j : inside a b v) :
    Edge a b u v := by
  cases e <;> dsimp [inside] at i j <;> constructor <;> omega

theorem backEdge {x y : ℕ} {u v} (e : Edge m n u v) (hi : m ≤ x+a) (hj : n ≤ y+b)
    (i : x ≤ u.1) (j : y ≤ u.2.1) :
    Edge a b (back x y u) (back x y v) := by
  cases e with
  | @h k z p q =>
    dsimp [back] at *
    rw [show k+1-x = k-x+1 by omega]
    exact .h (by omega) (by omega)
  | @v k z p q =>
    dsimp [back] at *
    rw [show z+1-y = z-y+1 by omega]
    exact .v (by omega) (by omega)
  | _ => dsimp [back] at *; constructor <;> omega

theorem horiz (hr : inside (a+c) n r) :
    a₀ a n s * a₀ c n q ≤ a₀ (a+c) n r := by
  apply glue hr id (shift a 0)
    (fun _ _ e => stays e (by have := (endpoints e).1; dsimp [inside] at *; omega)
      (by have := (endpoints e).2; dsimp [inside] at *; omega))
    (moved (by omega) (by omega))
  intro t l ht hl
  refine ⟨fun v => if v.1 < a then 2*t v else 2*l (back a 0 v)+1,?_,?_,?_⟩
  · intro u v e
    obtain ⟨i,j⟩ := endpoints e
    unfold inside at i j
    dsimp only
    split <;> split
    · have := ht u v (stays e (by exact ⟨by assumption,i.2⟩) (by exact ⟨by assumption,j.2⟩))
      omega
    · omega
    · omega
    · have := hl _ _ (backEdge (x := a) (y := 0) e (by omega) (by omega) (by omega) (by omega))
      omega
  · exact fun v i => if_pos i.1
  · intro v _
    simp [back,shift]

theorem vert (hr : inside m (b+d) r) :
    a₀ m b s * a₀ m d q ≤ a₀ m (b+d) r := by
  apply glue hr id (shift 0 b)
    (fun _ _ e => stays e (by have := (endpoints e).1; dsimp [inside] at *; omega)
      (by have := (endpoints e).2; dsimp [inside] at *; omega))
    (moved (by omega) (by omega))
  intro t l ht hl
  refine ⟨fun v => if v.2.1 < b then 2*t v else 2*l (back 0 b v)+1,?_,?_,?_⟩
  · intro u v e
    obtain ⟨i,j⟩ := endpoints e
    unfold inside at i j
    dsimp only
    split <;> split
    · have := ht u v (stays e (by exact ⟨i.1,by assumption⟩) (by exact ⟨j.1,by assumption⟩))
      omega
    · omega
    · omega
    · have := hl _ _ (backEdge (x := 0) (y := b) e (by omega) (by omega) (by omega) (by omega))
      omega
  · exact fun v i => if_pos i.2
  · intro v _
    simp [back,shift]
end Oct
