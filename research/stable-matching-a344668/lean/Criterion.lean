import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Order

namespace Marriage

abbrev Side (n : Nat) := Fin n → Equiv.Perm (Fin n)
variable {n : Nat} (M W : Side n)

/-- Positions in each list run from best to worst. -/
def Stable (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, M i j < M i (p i) → ¬ W j i < W j (p.symm j)

/-- A pointer at the diagonal matching, with the left side choosing. -/
def Points (i j : Fin n) : Prop :=
  W j i < W j j ∧ ∀ k, W k i < W k k → M i j ≤ M i k

/-- A nonempty family of disjoint pointer cycles, with unused indices fixed. -/
def HasCycles : Prop :=
  ∃ p : Equiv.Perm (Fin n), p ≠ 1 ∧ ∀ i, p i ≠ i → Points M W i (p i)

theorem swap {p : Equiv.Perm (Fin n)} (h : Stable M W p) : Stable W M p.symm :=
  fun j i hj hi => h i j hi hj

theorem functional {i j k : Fin n} (a : Points M W i j) (b : Points M W i k) :
    j = k :=
  (M i).injective (le_antisymm (a.2 k b.1) (b.2 j a.1))

/-- A finite nonempty set with a successor inside contains a cycle family. -/
theorem extract (S : Finset (Fin n)) (ne : S.Nonempty)
    (h : ∀ i ∈ S, ∃ j ∈ S, Points M W i j) : HasCycles M W := by
  classical
  have ex : ∀ i, ∃ j, i ∈ S → j ∈ S ∧ Points M W i j := by
    intro i
    by_cases a : i ∈ S
    · obtain ⟨j,b,c⟩ := h i a
      exact ⟨j,fun _ => ⟨b,c⟩⟩
    · exact ⟨i,fun b => (a b).elim⟩
  choose f hf using ex
  let candidates := S.powerset.filter (fun T => T.Nonempty ∧ T.image f ⊆ T)
  have start : S ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl S), ne,
      Finset.image_subset_iff.mpr (fun i hi => (hf i hi).1)⟩
  obtain ⟨T, ht, small⟩ := candidates.exists_min_image Finset.card ⟨S,start⟩
  obtain ⟨sub, nonempty, closed⟩ := Finset.mem_filter.mp ht
  have ts := Finset.mem_powerset.mp sub
  have okay : T.image f ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (closed.trans ts),
      nonempty.image f, Finset.image_mono f closed⟩
  have eq := Finset.eq_of_subset_of_card_le closed (small _ okay)
  let g := fun i => if i ∈ T then f i else i
  have surj : Function.Surjective g := by
    intro i
    by_cases a : i ∈ T
    · obtain ⟨j,b,c⟩ := Finset.mem_image.mp (show i ∈ T.image f by rwa [eq])
      exact ⟨j,by simp [g,b,c]⟩
    · exact ⟨i,by simp [g,a]⟩
  let p := Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr surj,surj⟩
  refine ⟨p,?_,?_⟩
  · obtain ⟨i,a⟩ := nonempty
    intro he
    have b : f i = i := calc
      f i = p i := (if_pos a : g i = f i).symm
      _ = i := by rw [he]; rfl
    have c := (hf i (ts a)).2.1
    rw [b] at c
    exact lt_irrefl _ c
  · intro i
    change g i ≠ i → Points M W i (g i)
    by_cases a : i ∈ T
    · rw [show g i = f i from if_pos a]
      exact fun _ => (hf i (ts a)).2
    · simp [g,a]

/-- Rotate the diagonal assignment along the chosen cycles. -/
theorem rotate (h : Stable M W 1) {p : Equiv.Perm (Fin n)}
    (edges : ∀ i, p i ≠ i → Points M W i (p i)) : Stable M W p := by
  intro i j hm hw
  have willing : W j i < W j j := by
    by_cases e : p.symm j = j
    · rwa [e] at hw
    · have a := (edges (p.symm j) (by rw [p.apply_symm_apply]; exact Ne.symm e)).1
      rw [p.apply_symm_apply] at a
      exact lt_trans hw a
  by_cases e : p i = i
  · rw [e] at hm
    exact h i j hm willing
  · exact (not_lt_of_ge ((edges i e).2 j willing)) hm

/-- In another stable matching, the worse-off men have pointers staying in
their own set. This avoids any appeal to the lattice of stable matchings. -/
theorem worse (h : Stable M W 1) (p : Equiv.Perm (Fin n)) (hp : Stable M W p)
    (i : Fin n) (hi : M i i < M i (p i)) : HasCycles M W := by
  let L := Finset.univ.filter (fun x => M x x < M x (p x))
  let J := Finset.univ.filter (fun x => W x (p.symm x) < W x x)
  have ml (x) : x ∈ L ↔ M x x < M x (p x) := by simp [L]
  have mj (x) : x ∈ J ↔ W x (p.symm x) < W x x := by simp [J]
  have lj : L ⊆ J := by
    intro x hx
    have a := (ml x).mp hx
    refine (mj x).mpr (lt_of_le_of_ne (le_of_not_gt (hp x x a)) ?_)
    intro e
    have b := (p.symm_apply_eq.mp ((W x).injective e))
    exact a.ne (congrArg (M x) b)
  have jl : J ⊆ L.image p := by
    intro x hx
    have a := (mj x).mp hx
    refine Finset.mem_image.mpr ⟨p.symm x,(ml _).mpr ?_,p.apply_symm_apply _⟩
    rw [p.apply_symm_apply]
    apply lt_of_le_of_ne
    · exact le_of_not_gt (fun b => h (p.symm x) x b a)
    · intro e
      exact a.ne (congrArg (W x) ((M _).injective e))
  have eq := Finset.eq_of_subset_of_card_le lj
    ((Finset.card_le_card jl).trans Finset.card_image_le)
  have eq' := Finset.eq_of_subset_of_card_le jl
    (Finset.card_image_le.trans (Finset.card_le_card lj))
  apply extract M W L ⟨i,(ml _).mpr hi⟩
  intro x hx
  have a : W (p x) x < W (p x) (p x) := by
    have b := (mj (p x)).mp (by rw [eq']; exact Finset.mem_image_of_mem p hx)
    rwa [p.symm_apply_apply] at b
  let A := Finset.univ.filter (fun y => W y x < W y y)
  have ma (y) : y ∈ A ↔ W y x < W y y := by simp [A]
  obtain ⟨y,b,best⟩ := A.exists_min_image (M x) ⟨p x,(ma _).mpr a⟩
  have c := (ma _).mp b
  refine ⟨y,?_,c,fun k hk => best k ((ma _).mpr hk)⟩
  rw [eq, mj]
  rcases (best (p x) ((ma _).mpr a)).eq_or_lt with e|d
  · rwa [p.symm_apply_eq.mpr ((M x).injective e)]
  · exact lt_of_le_of_lt (le_of_not_gt (hp x y d)) c

/-- Exact uniqueness criterion with a distinguished diagonal matching. -/
theorem criterion :
    (Stable M W 1 ∧ ∀ p, Stable M W p → p = 1) ↔
    (Stable M W 1 ∧ ¬ HasCycles M W ∧ ¬ HasCycles W M) := by
  constructor
  · rintro ⟨h,u⟩
    refine ⟨h,?_,?_⟩
    · rintro ⟨p,hp,e⟩
      exact hp (u p (rotate M W h e))
    · rintro ⟨p,hp,e⟩
      have a := u _ (swap W M (rotate W M (swap M W h) e))
      exact hp (congrArg Equiv.symm a)
  · rintro ⟨h,a,b⟩
    refine ⟨h,fun p hp => Equiv.Perm.ext fun i => ?_⟩
    change p i = i
    by_contra e
    rcases lt_or_gt_of_ne ((M i).injective.ne e) with l|g
    · have c : W (p i) (p i) < W (p i) i :=
        lt_of_le_of_ne (le_of_not_gt (h i (p i) l)) ((W _).injective.ne e)
      apply b (worse W M (swap M W h) p.symm (swap M W hp) (p i) ?_)
      rwa [p.symm_apply_apply]
    · exact a (worse M W h p hp i g)

#print axioms Marriage.criterion
end Marriage
