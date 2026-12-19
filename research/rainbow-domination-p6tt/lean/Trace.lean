import Model
open scoped Fin.CommRing
namespace Rainbow
abbrev Row := Fin 6
abbrev State (k : ℕ) := Row → D k
variable {k t w : ℕ}
def rot (s : State k) : State k := fun r => s (r+1)
def Valid (s b v : State k) := ∀ r, Cell (s r) (b r) (v r) (v (r+1))
def bill (b v : State k) := ∑ r, cost (b r) (v (r+1))
def Edge (s b : State k) (w : ℕ) := ∃ v, Valid s b v ∧ bill b v = w
def Walk : ℕ → State k → State k → ℕ → Prop
  | 0, x, y, w => x = y ∧ w = 0
  | n+1, x, y, w => ∃ b c d, Edge x b c ∧ Walk n b y d ∧ w = c+d
def Trace (k t w : ℕ) := ∃ x : State k, Walk t x (rot x) w

theorem walk_split {m n : ℕ} {x y : State k} :
    Walk (m+n) x y w ↔ ∃ b c d, Walk m x b c ∧ Walk n b y d ∧ w = c+d := by
  induction m generalizing x w with
  | zero => simp [Walk]
  | succ m ih =>
    rw [Nat.succ_add, Walk]
    constructor
    · rintro ⟨a,u,v,h,g,rfl⟩
      obtain ⟨b,c,d,f,l,rfl⟩ := ih.mp g
      exact ⟨b,u+c,d,by rw [Walk]; exact ⟨a,u,c,h,f,rfl⟩,l,by omega⟩
    · rintro ⟨b,c,d,f,l,rfl⟩
      rw [Walk] at f
      obtain ⟨a,u,v,h,g,rfl⟩ := f
      exact ⟨a,u,v+d,h,ih.mpr ⟨b,v,d,g,l,rfl⟩,by omega⟩

theorem seq_walk {x y : State k} : Walk t x y w ↔
    ∃ s v : ℕ → State k, s 0 = x ∧ s t = y ∧
    (∀ j < t, Valid (s j) (s (j+1)) (v j)) ∧
    (∑ j ∈ Finset.range t, bill (s (j+1)) (v j)) = w := by
  induction t generalizing x w with
  | zero =>
    rw [Walk]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨fun _ => x,fun _ => x,by simp⟩
    · rintro ⟨s,v,rfl,e,_,rfl⟩
      exact ⟨e,by simp⟩
  | succ n ih =>
    rw [Walk]
    constructor
    · rintro ⟨b,c,d,⟨u,h,rfl⟩,g,rfl⟩
      obtain ⟨s,v,rfl,e,l,rfl⟩ := ih.mp g
      refine ⟨fun j => Nat.casesOn j x s, fun j => Nat.casesOn j u v, rfl,e,?_,?_⟩
      · rintro (_|j) hj
        · exact h
        · exact l j (by omega)
      · rw [Finset.sum_range_succ', add_comm]; rfl
    · rintro ⟨s,v,rfl,e,l,rfl⟩
      refine ⟨s 1,_,_,⟨v 0,l 0 (by omega),rfl⟩,ih.mpr
        ⟨fun j => s (j+1),fun j => v (j+1),rfl,e,fun j hj => l _ (by omega),rfl⟩,?_⟩
      rw [Finset.sum_range_succ', add_comm]

variable [NeZero t]
def ix (t : ℕ) [NeZero t] (j : ℕ) (r : Row) : Fin (6*t) := ↑(j+r.val*t)

theorem ixv (j : ℕ) (r : Row) : ix t j (r+1) = ix t j r + (t : Fin (6*t)) := by
  unfold ix
  rw [Fin.val_add_one]
  split
  · subst r
    change (↑(j+0*t) : Fin (6*t)) = ↑(j+5*t) + ↑t
    rw [← Nat.cast_add, show j+5*t+t = j+0*t+6*t by omega, Nat.cast_add _ (6*t),
      (Fin.natCast_eq_zero.mpr (dvd_refl (6*t))), add_zero]
  · rw [Nat.add_mul, one_mul, ← add_assoc, Nat.cast_add]

theorem ixh (j : ℕ) (r : Row) : ix t (j+1) r = ix t j r + 1 := by
  simp [ix, add_right_comm j 1]

noncomputable def blocks (t : ℕ) [NeZero t] : (Fin t × Row) ≃ Fin (6*t) :=
  Equiv.ofBijective (fun p => ix t p.1.val p.2) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,by simp [Row, Nat.mul_comm]⟩
    rintro ⟨i,r⟩ ⟨j,s⟩ h
    have bound (a : Fin t) (b : Row) : a.val + b.val*t < 6*t := by
      have := Nat.mul_le_mul_right t (show b.val ≤ 5 by omega)
      omega
    have g := congrArg Fin.val h
    change (↑(i.val+r.val*t) : Fin (6*t)).val = (↑(j.val+s.val*t) : Fin (6*t)).val at g
    rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (bound i r),
      Nat.mod_eq_of_lt (bound j s)] at g
    have m := congrArg (· % t) g
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at m
    have l : r.val*t = s.val*t := by omega
    exact Prod.ext (Fin.ext m) (Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (NeZero.ne t)) l)))

theorem grid_trace : Grid k (6*t) t w ↔ Trace k t w := by
  have sum (f : Fin (6*t) → ℕ) :
      ∑ i, f i = ∑ j ∈ Finset.range t, ∑ r, f (ix t j r) := by
    rw [← Fintype.sum_equiv (blocks t) (fun p => f (ix t p.1.val p.2)) f (fun _ => rfl),
      Fintype.sum_prod_type]
    exact Fin.sum_univ_eq_sum_range (fun j => ∑ r, f (ix t j r)) t
  have close (r : Row) : ix t t r = ix t 0 (r+1) := by
    rw [ixv]; simp [ix,add_comm]
  constructor
  · rintro ⟨u,v,h,rfl⟩
    refine ⟨fun r => u (ix t 0 r), seq_walk.mpr ⟨fun j r => u (ix t j r),
      fun j r => v (ix t j r),rfl,funext (fun r => congrArg u (close r)),?_,?_⟩⟩
    · intro j _ r
      simp only [ixh, ixv]; exact h _
    · rw [sum]; simp only [bill,ixh,ixv]
  · rintro ⟨x,h⟩
    obtain ⟨s,z,rfl,e,l,rfl⟩ := seq_walk.mp h
    let lift (f : ℕ → State k) (i : Fin (6*t)) := f ((blocks t).symm i).1.val ((blocks t).symm i).2
    have get (f : ℕ → State k) (j : ℕ) (hj : j < t) (r : Row) :
        lift f (ix t j r) = f j r := by
      change lift f (blocks t (⟨j,hj⟩,r)) = _
      simp [lift]
    have next (j : ℕ) (hj : j < t) (r : Row) : lift s (ix t j r + 1) = s (j+1) r := by
      rw [← ixh]
      by_cases a : j+1 = t
      · rw [a, close, e, get s 0 (Nat.pos_of_ne_zero (NeZero.ne t))]; rfl
      exact get _ _ (by omega) _
    refine ⟨lift s,lift z,?_,?_⟩
    · intro i
      obtain ⟨⟨j,r⟩,rfl⟩ := (blocks t).surjective i
      change Cell (lift s (ix t j r)) (lift s (ix t j r+1)) (lift z (ix t j r))
        (lift z (ix t j r+↑t))
      rw [get s _ j.isLt, next _ j.isLt, get z _ j.isLt, ← ixv, get z _ j.isLt]
      exact l _ j.isLt r
    · rw [sum]
      apply Finset.sum_congr rfl
      intro j hj
      have a := Finset.mem_range.mp hj
      simp only [bill, next j a, ← ixv, get z j a]
theorem lemma1 (hk : k = 2 ∨ k = 3) : Achieves k (P (6*t) t) w ↔ Trace k t w :=
  (model hk w).trans grid_trace
end Rainbow
