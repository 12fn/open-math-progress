import Six
import SearchSix

open SimpleGraph Finset

def IsRadioLabelling (k m n : ℕ) (f : Fin n → Finset ℕ) : Prop :=
  (∀ v, (f v).card = m) ∧
  ∀ u v, ∀ a ∈ f u, ∀ b ∈ f v, (u ≠ v ∨ a ≠ b) →
    (k + 1 : ℤ) ≤ (pathGraph n).dist u v + |(a : ℤ) - b|

def HasSpan {n : ℕ} (f : Fin n → Finset ℕ) (s : ℕ) : Prop :=
  ∃ c : ℕ, ∀ v, ∀ a ∈ f v, c ≤ a ∧ a ≤ c + s

private theorem walkBound {n : ℕ} {u v : Fin n} (p : (pathGraph n).Walk u v) :
    ((u.val : ℤ) - v.val).natAbs ≤ p.length := by
  induction p with
  | nil => simp
  | cons e p ih =>
    rw [Walk.length_cons]
    have := pathGraph_adj.mp e
    omega

private theorem pathOrdered {n : ℕ} (u v : Fin n) (h : u.val ≤ v.val) :
    (pathGraph n).dist u v = v.val - u.val := by
  have walk (d : ℕ) (a : Fin n) (eq : a.val + d = v.val) :
      ∃ p : (pathGraph n).Walk a v, p.length = d := by
    induction d generalizing a with
    | zero =>
      have : a = v := Fin.ext (by omega)
      subst a
      exact ⟨.nil,rfl⟩
    | succ d ih =>
      let b : Fin n := ⟨a.val+1,by omega⟩
      obtain ⟨p,hp⟩ := ih b (by dsimp [b]; omega)
      exact ⟨.cons (pathGraph_adj.mpr (.inl rfl)) p, by rw [Walk.length_cons,hp]⟩
  obtain ⟨p,hp⟩ := walk (v.val-u.val) u (by omega)
  have le := dist_le p
  obtain ⟨q,hq⟩ := p.reachable.exists_walk_length_eq_dist
  have := walkBound q
  omega

theorem pathDistance {n : ℕ} (u v : Fin n) :
    (pathGraph n).dist u v = ((u.val : ℤ) - v.val).natAbs := by
  rcases le_total u.val v.val with h|h
  · rw [pathOrdered u v h]; omega
  · rw [SimpleGraph.dist_comm, pathOrdered v u h]; omega

/-- Shift the labels down by the left endpoint and pad the path with empty columns. -/
private theorem exclude {k m n M : ℕ}
    (impossible : ∀ C, Strip.Separated k C → (∀ i, ∀ x ∈ C i, x ≤ M) →
      (∀ i : ℕ, i < n → (C i).card = m) → False) :
    ¬ ∃ f, IsRadioLabelling k m n f ∧ HasSpan f M := by
  rintro ⟨f, ⟨cnt,sep⟩, c, span⟩
  let C := fun i : ℤ => if h : 0 ≤ i ∧ i < n then
    (f ⟨i.toNat, by omega⟩).image (· - c) else ∅
  have point (i : ℤ) (x : ℕ) (hx : x ∈ C i) :
      ∃ u : Fin n, (u.val : ℤ) = i ∧ ∃ a ∈ f u, a-c = x := by
    unfold C at hx
    split at hx
    · next h => exact ⟨⟨i.toNat,by omega⟩,by dsimp; omega,mem_image.mp hx⟩
    · simp at hx
  have v : Strip.Separated k C := by
    intro i j x hx y hy ne
    obtain ⟨u,rfl,a,ha,rfl⟩ := point i x hx
    obtain ⟨w,rfl,b,hb,rfl⟩ := point j y hy
    have h := sep u w a ha b hb (by
      by_contra! eq
      obtain ⟨rfl,rfl⟩ := eq
      simp at ne)
    rw [pathDistance, ← Int.natCast_natAbs] at h
    have sa := span u a ha
    have sb := span w b hb
    omega
  have ht : ∀ i, ∀ x ∈ C i, x ≤ M := by
    intro i x hx
    obtain ⟨u,_,a,ha,rfl⟩ := point i x hx
    have := span u a ha
    omega
  have count (i : ℕ) (hi : i < n) : (C i).card = m := by
    unfold C
    rw [dif_pos (by omega)]
    refine Eq.trans ?_ (cnt ⟨i,hi⟩)
    apply card_image_iff.mpr
    intro a ha b hb eq
    dsimp only at eq
    have sa := span _ a ha
    have sb := span _ b hb
    omega
  exact impossible C v ht count

theorem lower4 (m n : ℕ) (hm : 2 ≤ m) (hn : 104 * m + 223 ≤ n) :
    ¬ ∃ f, IsRadioLabelling 4 m n f ∧ HasSpan f (13*m-2) := by
  apply exclude
  intro C v ht count
  have := Strip.packing hm v ht count
  omega

theorem lower6 (m n : ℕ) (hm : 2 ≤ m) (hn : 600 * m + 2268 ≤ n) :
    ¬ ∃ f, IsRadioLabelling 6 m n f ∧ HasSpan f (25*m-2) := by
  apply exclude
  intro C v ht count
  have := Six.packing6 hm v ht count
  omega

open RadioPath in
private theorem noSmallFirst (a : ℕ) (ha : a < 12) : search 6 24 24 [a] = false := by
  match a, ha with
  | 0, _ => exact s6_0
  | 1, _ => exact s6_1
  | 2, _ => exact s6_2
  | 3, _ => exact s6_3
  | 4, _ => exact s6_4
  | 5, _ => exact s6_5
  | 6, _ => exact s6_6
  | 7, _ => exact s6_7
  | 8, _ => exact s6_8
  | 9, _ => exact s6_9
  | 10, _ => exact s6_10
  | 11, _ => exact s6_11
  | n + 12, h => omega

/-- Reflect the interval if necessary so the first label lies in its lower half. -/
private theorem noSingle6 (n : ℕ) (hn : 25 ≤ n) (f : ℕ → ℕ) (a : ℕ)
    (span : ∀ i, i < n → a ≤ f i ∧ f i ≤ a + 23) : ¬ RadioPath.IsRadio 6 n f := by
  intro hf
  let g := fun i => if f 0 ≤ a+11 then f i - a else a+23-f i
  have small : g 0 < 12 := by
    have := span 0 (by omega)
    unfold g
    split <;> omega
  have ran : ∀ i, i < n → g i < 24 := by
    intro i hi
    have := span i hi
    unfold g
    split <;> omega
  have radio : RadioPath.IsRadio 6 n g := by
    intro i j ij hj
    have hi := span i (by omega)
    have hj' := span j hj
    have := hf i j ij hj
    unfold g
    split <;> omega
  have walk := RadioPath.search_of radio ran 24 1 [g 0] hn (by
    intro j x hx
    cases j with
    | zero => simp at hx; simp [hx]
    | succ j => simp at hx)
  rw [noSmallFirst _ small] at walk
  contradiction

private theorem singletonLower {k n M : ℕ}
    (no : ∀ (G : ℕ → ℕ) (a : ℕ), (∀ i, i < n → a ≤ G i ∧ G i ≤ a+M) → ¬ RadioPath.IsRadio k n G) (f : Fin n → Finset ℕ)
    (hf : IsRadioLabelling k 1 n f) (hs : HasSpan f M) : False := by
  obtain ⟨c,span⟩ := hs
  choose g hg using fun v => card_eq_one.mp (hf.1 v)
  have mem (v) : g v ∈ f v := by simp [hg]
  let G (i : ℕ) := if h : i < n then g ⟨i,h⟩ else 0
  apply no G c
  · intro i hi
    simpa [G,hi] using span ⟨i,hi⟩ _ (mem _)
  intro i j ij hj
  have hi : i < n := by omega
  have h := hf.2 ⟨i,hi⟩ ⟨j,hj⟩ _ (mem _) _ (mem _) (.inl (by simp [ne_of_lt ij]))
  rw [pathOrdered _ _ (by dsimp; omega), ← Int.natCast_natAbs] at h
  simp only [G, dif_pos hi, dif_pos hj]
  dsimp only at h
  omega

/-- One translate of the residue 5i modulo 13 in each block of thirteen. -/
def labels4 (m n : ℕ) (v : Fin n) : Finset ℕ :=
  (range m).image fun j => 13*j + (5*v.val)%13

private theorem residue4 (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    5 ≤ a.natAbs + (5*a + 13*b).natAbs := by
  by_contra bad
  have : a = -4 ∨ a = -3 ∨ a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases this with h|h|h|h|h|h|h|h|h <;> omega

theorem upper4 (m n : ℕ) :
    IsRadioLabelling 4 m n (labels4 m n) ∧ HasSpan (labels4 m n) (13*m-1) := by
  refine ⟨⟨?_,?_⟩,0,?_⟩
  · intro v
    unfold labels4
    rw [card_image_of_injective, card_range]
    intro i j e
    dsimp at e
    omega
  · intro u v x hx y hy ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rw [pathDistance, ← Int.natCast_natAbs]
    let b : ℤ := (i : ℤ) - j - ↑(5*u.val/13) + ↑(5*v.val/13)
    have eq : (↑(13*i + (5*u.val)%13) : ℤ) - ↑(13*j + (5*v.val)%13) =
        5*((u.val : ℤ)-v.val) + 13*b := by unfold b; omega
    rw [eq]
    have := residue4 ((u.val : ℤ)-v.val) b (by omega)
    omega
  · intro v x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := mem_range.mp hi
    omega

theorem togni4 (m n : ℕ) (hm : 1 ≤ m) (hn : 104*m + 223 ≤ n) :
    IsLeast {s | ∃ f, IsRadioLabelling 4 m n f ∧ HasSpan f s} (13*m-1) := by
  refine ⟨⟨labels4 m n, upper4 m n⟩, ?_⟩
  rintro s ⟨f,hf,c,hc⟩
  by_contra! bad
  have hs : HasSpan f (13*m-2) := by
    refine ⟨c, fun v a ha => ?_⟩
    have := hc v a ha
    omega
  rcases eq_or_lt_of_le hm with h|h
  · subst m
    exact singletonLower (RadioPath.no_labeling_span RadioPath.search4 n (by omega)) f hf hs
  · exact lower4 m n h hn ⟨f,hf,hs⟩

/-- One translate of the residue 7i modulo 25 in each block of twenty-five. -/
def labels6 (m n : ℕ) (v : Fin n) : Finset ℕ :=
  (range m).image fun j => 25*j + (7*v.val)%25

private theorem residue6 (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    7 ≤ a.natAbs + (7*a + 25*b).natAbs := by
  by_contra bad
  have : a = -6 ∨ a = -5 ∨ a = -4 ∨ a = -3 ∨ a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by omega
  rcases this with h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega

theorem upper6 (m n : ℕ) :
    IsRadioLabelling 6 m n (labels6 m n) ∧ HasSpan (labels6 m n) (25*m-1) := by
  refine ⟨⟨?_,?_⟩,0,?_⟩
  · intro v
    unfold labels6
    rw [card_image_of_injective, card_range]
    intro i j e
    dsimp at e
    omega
  · intro u v x hx y hy ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rw [pathDistance, ← Int.natCast_natAbs]
    let b : ℤ := (i : ℤ) - j - ↑(7*u.val/25) + ↑(7*v.val/25)
    have eq : (↑(25*i + (7*u.val)%25) : ℤ) - ↑(25*j + (7*v.val)%25) =
        7*((u.val : ℤ)-v.val) + 25*b := by unfold b; omega
    rw [eq]
    have := residue6 ((u.val : ℤ)-v.val) b (by omega)
    omega
  · intro v x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := mem_range.mp hi
    omega

theorem togni6 (m n : ℕ) (hm : 1 ≤ m) (hn : 600*m + 2268 ≤ n) :
    IsLeast {s | ∃ f, IsRadioLabelling 6 m n f ∧ HasSpan f s} (25*m-1) := by
  refine ⟨⟨labels6 m n, upper6 m n⟩, ?_⟩
  rintro s ⟨f,hf,c,hc⟩
  by_contra! bad
  have hs : HasSpan f (25*m-2) := by
    refine ⟨c, fun v a ha => ?_⟩
    have := hc v a ha
    omega
  rcases eq_or_lt_of_le hm with h|h
  · subst m
    exact singletonLower (noSingle6 n (by omega)) f hf hs
  · exact lower6 m n h hn ⟨f,hf,hs⟩

#print axioms lower4
#print axioms upper4
#print axioms togni4
#print axioms lower6
#print axioms upper6
#print axioms togni6
