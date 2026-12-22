import Lazy
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace Companion
open Classical Function Finset
noncomputable section
variable {n : ℕ}
abbrev P (n : ℕ) := Page n Bool
abbrev C (n : ℕ) := Cache n Bool

def tag (c : C n) (s : Slot n) : P n := (c s).getD (0,false)

def avoids (c : C n) (p : P n) : Prop :=
  p.2 ≠ (tag c (.inl p.1)).2 ∧ ∀ j, p.1 ≠ (tag c (.inr j)).1

theorem fresh (c : C n) : ∃ p, avoids c p := by
  let f := fun j : Fin n => (tag c (.inr j)).1
  have ns : ¬ Surjective f := by
    intro h
    have := Fintype.card_le_of_surjective f h
    simp [Ty] at this
  obtain ⟨i,hi⟩ := not_forall.mp ns
  exact ⟨(i,!(tag c (.inl i)).2),by simp,fun j e => hi ⟨j,e.symm⟩⟩

theorem absent {c : C n} {p : P n} (l : legal c) (a : avoids c p) : ¬has c p := by
  rintro ⟨s,h⟩
  cases s with
  | inl i =>
    have e := l _ _ h i rfl
    apply a.1; rw [e]; simp [tag,h]
  | inr j => exact a.2 j (by simp [tag,h])

-- The extra argument none names the type absent from the shared cache.
abbrev OrderT (n : ℕ) := Option (Fin n) ≃ Ty n
def ideal (e : OrderT n) (b : Ty n → Bool) : C n
  | .inl i => some (i,b i)
  | .inr j => some (e (some j), !(b (e (some j))))

theorem ideal_legal (e : OrderT n) (b : Ty n → Bool) : legal (ideal e b) := by
  rintro (i|j) p h
  · simp [ideal] at h; subst p; simp [fits]
  · simp [fits]

def tracks (s : Slot n) (x : P n) (e : OrderT n) (b : Ty n → Bool) : Prop :=
  match s with
  | .inl i => e none = i ∧ b i = !x.2
  | .inr _ => e none = x.1

def witness (xs : List (P n)) (s : Slot n) (x : P n) (k : ℕ) : Prop :=
  ∃ (e : OrderT n) (b : Ty n → Bool), tracks s x e b ∧ Paid xs (ideal e b) k

theorem init_witness (s : Slot n) (x : P n) : witness [] s x (2*n+1) := by
  let e : OrderT n := Fintype.equivOfCardEq (by simp [Ty])
  let atType := fun i : Ty n => e.trans (Equiv.swap (e none) i)
  cases s with
  | inl i => exact ⟨atType i, fun _ => !x.2, by simp [tracks,atType], initial _⟩
  | inr j => exact ⟨atType x.1, fun _ => false, by simp [tracks,atType], initial _⟩

variable {c : C n} {p : P n} {s t : Slot n} {xs : List (P n)} {k : ℕ}

theorem served {e : OrderT n} {b : Ty n → Bool}
    (a : avoids c p) (tr : tracks s (tag c s) e b) : has (ideal e b) p := by
  by_cases h : p.2 = b p.1
  · exact ⟨.inl p.1, by simp [ideal,← h]⟩
  obtain ⟨j,hj⟩ := e.surjective p.1
  cases j with
  | some j => exact ⟨.inr j, by simp [ideal,hj,← Bool.eq_not_of_ne h]⟩
  | none =>
    cases s with
    | inl i =>
      obtain ⟨hi,hb⟩ := tr
      have eq := hj.symm.trans hi
      apply (h _).elim
      rw [eq,hb]; apply Bool.eq_not_of_ne
      have := a.1; rwa [eq] at this
    | inr j => exact (a.2 j (hj.symm.trans tr)).elim

def tick (s t : Slot n) : ℕ := if s = t then 1 else 0

theorem advance_witness (a : avoids c p) (f : fits t p)
    (w : witness xs s (tag c s) k) :
    witness (p::xs) s (tag (put c t p) s) (k + tick s t) := by
  obtain ⟨e,b,tr,v⟩ := w
  have pay := lazy_service v (ideal_legal e b) (served a tr)
  by_cases eq : s = t
  · subst t
    simp only [tick, if_true, tag, here, Option.getD_some]
    cases s with
    | inl i =>
      have hi := f i rfl
      refine ⟨e,update b i (!p.2),⟨tr.1,update_self ..⟩,change_one pay (.inl i) ?_⟩
      rintro (u|j) h
      · have ne : u ≠ i := fun z => h (congrArg Sum.inl z)
        simp [ideal, update_of_ne ne]
      · have ne : e (some j) ≠ i := fun z =>
          Option.some_ne_none _ (e.injective (z.trans tr.1.symm))
        simp [ideal, update_of_ne ne]
    | inr j =>
      obtain ⟨u,hu⟩ := e.surjective p.1
      cases u with
      | none => exact (a.2 j (hu.symm.trans tr)).elim
      | some u =>
        refine ⟨(Equiv.swap none (some u)).trans e,b,?_,change_one pay (.inr u) ?_⟩
        · simp [tracks, hu]
        · rintro (i|l) h
          · rfl
          · have ne : some l ≠ some u := fun z => h (congrArg Sum.inr (Option.some.inj z))
            simp [ideal, Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none _) ne]
  · have tagEq : tag (put c t p) s = tag c s := by rw [tag,away _ _ eq]; rfl
    rw [tagEq]; simp only [tick, if_neg eq, Nat.add_zero]
    exact ⟨e,b,tr,pay⟩

theorem ticks (t : Slot n) : ∑ s, tick s t = 1 := by
  rw [sum_eq_single t]
  · simp [tick]
  · intro s _ h; simp [tick,h]
  · simp

variable {M : Type} (a : Policy n Bool M)

theorem ensemble (T : ℕ) :
    ∃ (xs : List (P n)) (w : Slot n → ℕ),
      xs.length = T ∧ (play a xs).cost = T ∧ (∑ s, w s) = T ∧
      ∀ s, witness xs s (tag (play a xs).c s) (2*n+1+w s) := by
  induction T with
  | zero => exact ⟨[],fun _ => 0,rfl,rfl,by simp,fun s => init_witness _ _⟩
  | succ T ih =>
    obtain ⟨ys,w,len,cost,total,allw⟩ := ih
    obtain ⟨q,av⟩ := fresh (play a ys).c
    have miss := absent (play_run a ys).legal' av
    let y := a.load (play a ys).mem (play a ys).c q
    refine ⟨q::ys,fun i => w i + tick i y.1.val,by simp [len],?_,?_,?_⟩
    · simp [play,miss,cost]
    · rw [sum_add_distrib,total,ticks]
    · intro i
      rw [play]
      simp only [miss, if_false, ← Nat.add_assoc]
      exact advance_witness av y.1.property (allw i)

theorem lower (T : ℕ) :
    ∃ (ys : List (P n)) (o : C n) (d : ℕ),
      ys.length = T ∧ (play a ys).cost = T ∧ Run ys o d ∧
      (2*n+1)*d ≤ T + (2*n+1)*(2*n+1) := by
  obtain ⟨ys,w,len,cost,total,allw⟩ := ensemble a T
  have small : ∃ i, (2*n+1)*w i ≤ T := by
    by_contra! big
    have lt := sum_lt_sum_of_nonempty (univ_nonempty (α := Slot n))
      (f := fun _ => T) (g := fun i => (2*n+1)*w i) (fun i _ => big i)
    rw [sum_const, card_univ, slots, ← mul_sum, total] at lt
    simp at lt
  obtain ⟨i,hi⟩ := small
  obtain ⟨_,_,_,o,d,r,b⟩ := allw i
  refine ⟨ys,o,d,len,cost,r,?_⟩
  have le := Nat.mul_le_mul_left (2*n+1) (show d ≤ 2*n+1+w i by omega)
  rw [Nat.mul_add] at le
  omega

#print axioms play_run
#print axioms lower
end
end Companion
