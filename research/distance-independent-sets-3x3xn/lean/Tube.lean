import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/- The finite-state recurrence for the 3 × 3 section at distance r+1. -/
namespace Tube
open Classical
noncomputable section

abbrev Site := Fin 3 × Fin 3
abbrev Layer := Finset Site
abbrev Word (n : ℕ) := Fin n → Layer
def diff (a b : ℕ) := a-b+(b-a)
def d (x y : Site) := diff x.1 y.1 + diff x.2 y.2
variable {n r : ℕ}

def D (i j : Fin n) (x y : Site) := diff i j + d x y
lemma dsym (x y : Site) : d x y = d y x := by unfold d diff; omega
lemma sym (i j : Fin n) (x y : Site) : D i j x y = D j i y x := by
  unfold D; rw [dsym x y]; unfold diff; omega

def Sep (r : ℕ) (w : Word n) : Prop :=
  ∀ i j x y, x ∈ w i → y ∈ w j → D i j x y ≤ r+1 → i = j ∧ x = y

def Maximal (r : ℕ) (w : Word n) : Prop :=
  Sep r w ∧ ∀ v : Word n, Sep r v → (∀ i, w i ⊆ v i) → ∀ i, v i ⊆ w i

def Dom (r : ℕ) (w : Word n) : Prop :=
  ∀ i x, ∃ j y, y ∈ w j ∧ D i j x y ≤ r+1

theorem maximal_iff (w : Word n) : Maximal r w ↔ Sep r w ∧ Dom r w := by
  constructor
  · rintro ⟨hs,hm⟩
    refine ⟨hs, ?_⟩
    intro i x
    by_contra h
    let v : Word n := fun j => if i = j then insert x (w j) else w j
    have mem (j : Fin n) (y : Site) : y ∈ v j ↔ (i=j ∧ x=y) ∨ y ∈ w j := by
      by_cases e : i=j <;> simp [v,e,eq_comm]
    have hv : Sep r v := by
      intro j k y z hj hk near
      rcases (mem j y).mp hj with ⟨rfl,rfl⟩|hj <;>
        rcases (mem k z).mp hk with ⟨rfl,rfl⟩|hk
      · exact ⟨rfl,rfl⟩
      · exact (h ⟨_,_,hk,near⟩).elim
      · rw [sym] at near
        exact (h ⟨_,_,hj,near⟩).elim
      · exact hs _ _ _ _ hj hk near
    have hx := hm v hv (fun j y hy => (mem j y).mpr (.inr hy)) i
      ((mem i x).mpr (.inl ⟨rfl,rfl⟩))
    exact h ⟨i,x,hx,by simp [D,d,diff]⟩
  · rintro ⟨hs,hd⟩
    refine ⟨hs, ?_⟩
    intro v hv sub i x hx
    obtain ⟨j,y,hy,near⟩ := hd i x
    obtain ⟨rfl,rfl⟩ := hv i j x y hx (sub j hy) near
    exact hy

def cons (A : Layer) (w : Word n) : Word (n+1) := Fin.cons A w
@[simp] lemma head (A : Layer) (w : Word n) : cons A w 0 = A := Fin.cons_zero _ _
@[simp] lemma tail (A : Layer) (w : Word n) (i : Fin n) :
    cons A w i.succ = w i := Fin.cons_succ _ _ _
@[simp] lemma Dss (i j : Fin n) (x y : Site) : D i.succ j.succ x y = D i j x y := by
  simp [D,diff]
@[simp] lemma Dzs (j : Fin n) (x y : Site) : D 0 j.succ x y = j.val + d x y + 1 := by
  simp [D,diff]; omega
@[simp] lemma Dzz (x y : Site) : D (0 : Fin (n+1)) 0 x y = d x y := by simp [D,diff]

def Reach (w : Word n) (x : Site) (k : ℕ) : Prop :=
  ∃ j y, y ∈ w j ∧ j.val + d x y ≤ k
def Hit (A : Layer) (x : Site) (k : ℕ) : Prop := ∃ y ∈ A, d x y ≤ k
def Legal (r : ℕ) (A : Layer) : Prop :=
  ∀ x y, x ∈ A → y ∈ A → d x y ≤ r+1 → x=y

lemma sep_step (A : Layer) (w : Word n) :
    Sep r (cons A w) ↔ Legal r A ∧ Sep r w ∧ ∀ x ∈ A, ¬ Reach w x r := by
  constructor
  · intro h
    refine ⟨fun x y hx hy e => (h 0 0 x y (by simpa) (by simpa) (by simpa)).2, ?_, ?_⟩
    · intro i j x y hx hy e
      simpa using h i.succ j.succ x y (by simpa) (by simpa) (by simpa)
    · rintro x hx ⟨j,y,hy,e⟩
      have := (h 0 j.succ x y (by simpa) (by simpa) (by simpa)).1
      have := congrArg Fin.val this; simp at this
  · rintro ⟨ha,hw,hx⟩
    intro i j x y
    cases i using Fin.cases <;> cases j using Fin.cases <;> intro a b e
    · exact ⟨rfl,ha _ _ (by simpa) (by simpa) (by simpa using e)⟩
    · exact (hx x (by simpa) ⟨_,y,by simpa,by simpa using e⟩).elim
    · rw [sym] at e
      exact (hx y (by simpa) ⟨_,x,by simpa,by simpa using e⟩).elim
    · rename_i i j
      simpa using hw i j x y (by simpa) (by simpa) (by simpa using e)

abbrev Profile (r : ℕ) := Fin (r+1) → Site → Prop
abbrev State (r : ℕ) := Profile r × Profile r
def shift (F : Profile r) : Profile r :=
  fun k x => ∃ j, F j x ∧ j.val = k.val+1
def Past (F : Profile r) (i : ℕ) (x : Site) : Prop :=
  ∃ k y, F k y ∧ i + d y x ≤ k.val
def New (F : Profile r) (A : Layer) : Profile r :=
  fun k x => shift F k x ∨ (k.val=r ∧ x ∈ A)
def Clear (F : Profile r) (w : Word n) : Prop :=
  ∀ i x, x ∈ w i → ¬ Past F i x
def Covered (F : Profile r) (w : Word n) : Prop :=
  ∀ (i : Fin n) x, Past F i x ∨ ∃ j y, y ∈ w j ∧ D i j x y ≤ r+1

lemma decIndex (j : Fin (r+1)) (h : 0 < j.val) :
    ∃ k : Fin (r+1), j.val = k.val+1 := by
  exact ⟨⟨j.val-1, by omega⟩,by simp; omega⟩

lemma past_step (F : Profile r) (A : Layer) (i : ℕ) (x : Site) :
    Past (New F A) i x ↔ Past F (i+1) x ∨ ∃ y ∈ A, i + d y x ≤ r := by
  constructor
  · rintro ⟨k,y,(⟨j,hj,e⟩|⟨e,hy⟩),h⟩
    · exact .inl ⟨j,y,hj,by omega⟩
    · exact .inr ⟨y,hy,by omega⟩
  · rintro (⟨j,y,hj,h⟩|⟨y,hy,h⟩)
    · obtain ⟨k,e⟩ := decIndex j (by omega)
      exact ⟨k,y,.inl ⟨j,hj,e⟩,by omega⟩
    · exact ⟨⟨r,by omega⟩,y,.inr ⟨rfl,hy⟩,h⟩

lemma clear_step (F : Profile r) (A : Layer) (w : Word n) :
    Clear (New F A) w ↔ Clear (shift F) w ∧ ∀ x ∈ A, ¬ Reach w x r := by
  constructor
  · intro h
    constructor
    · rintro i x hx ⟨k,y,hk,e⟩
      exact h i x hx ⟨k,y,.inl hk,e⟩
    · rintro x hx ⟨i,y,hy,e⟩
      exact h i y hy ⟨⟨r,by omega⟩,x,.inr ⟨rfl,hx⟩,e⟩
  · rintro ⟨h,g⟩ i x hx ⟨k,y,(hk|⟨e,hy⟩),b⟩
    · exact h i x hx ⟨k,y,hk,b⟩
    · exact g y hy ⟨i,x,hx,by omega⟩

lemma clear_cons (F : Profile r) (A : Layer) (w : Word n) :
    Clear F (cons A w) ↔ (∀ x ∈ A, ¬ Past F 0 x) ∧ Clear (shift F) w := by
  unfold Clear
  rw [Fin.forall_fin_succ]
  simp only [head,tail,Fin.val_zero,Fin.val_succ]
  apply and_congr_right
  intro _
  constructor
  · rintro h i x hx ⟨k,y,⟨j,hj,e⟩,b⟩
    exact h i x hx ⟨j,y,hj,by omega⟩
  · rintro h i x hx ⟨j,y,hj,b⟩
    obtain ⟨k,e⟩ := decIndex j (by omega)
    exact h i x hx ⟨k,y,⟨j,hj,e⟩,by omega⟩

def Fresh (F : Profile r) (A : Layer) (x : Site) :=
  ¬ Past F 0 x ∧ ¬ Hit A x (r+1)

lemma covered_cons (F : Profile r) (A : Layer) (w : Word n) :
    Covered F (cons A w) ↔ (∀ x, Fresh F A x → Reach w x r) ∧ Covered (New F A) w := by
  unfold Covered
  rw [Fin.forall_fin_succ]
  apply and_congr
  · simp only [Fin.exists_fin_succ,head,tail,Dzz,Dzs,Fin.val_zero,Nat.add_le_add_iff_right]
    unfold Fresh Hit Reach
    apply forall_congr'; intro x
    by_cases h : Past F 0 x
    · simp [h]
    by_cases g : ∃ y ∈ A, d x y ≤ r+1 <;> simp [h,g]
  · apply forall_congr'; intro i
    apply forall_congr'; intro x
    have sz (y : Site) : D i.succ 0 x y = i.val + d y x + 1 := by rw [sym,Dzs]
    simp only [Fin.exists_fin_succ,head,tail,Dss,sz,Fin.val_succ,past_step,
      Nat.add_le_add_iff_right,or_assoc]

def Due (U : Profile r) (w : Word n) :=
  ∀ k x, U k x → Reach w x k.val
def Keep (U : Profile r) (A : Layer) : Profile r :=
  fun k x => U k x ∧ ¬ Hit A x k.val
def NextDue (F U : Profile r) (A : Layer) : Profile r :=
  fun k x => shift (Keep U A) k x ∨ (k.val=r ∧ Fresh F A x)
def Unexpired (U : Profile r) (A : Layer) :=
  ∀ k x, Keep U A k x → 0 < k.val

lemma due_cons (U : Profile r) (A : Layer) (w : Word n) :
    Due U (cons A w) ↔ Unexpired U A ∧ Due (shift (Keep U A)) w := by
  unfold Due Reach
  simp only [Fin.exists_fin_succ,head,tail,Fin.val_zero,zero_add,Fin.val_succ]
  constructor
  · intro h
    constructor
    · rintro j x ⟨u,hx⟩
      obtain ⟨i,y,_,e⟩ := (h j x u).resolve_left hx
      omega
    · rintro k x ⟨j,⟨u,hx⟩,b⟩
      obtain ⟨i,y,hy,e⟩ := (h j x u).resolve_left hx
      exact ⟨i,y,hy,by omega⟩
  · rintro ⟨g,h⟩ j x u
    by_cases a : Hit A x j.val
    · exact .inl a
    obtain ⟨k,e⟩ := decIndex j (g j x ⟨u,a⟩)
    obtain ⟨i,y,hy,b⟩ := h k x ⟨j,⟨u,a⟩,e⟩
    exact .inr ⟨i,y,hy,by omega⟩

lemma due_step (F U : Profile r) (A : Layer) (w : Word n) :
    Due (NextDue F U A) w ↔ Due (shift (Keep U A)) w ∧
      ∀ x, Fresh F A x → Reach w x r := by
  constructor
  · exact fun h => ⟨fun k x u => h k x (.inl u),
      fun x hx => h ⟨r,by omega⟩ x (.inr ⟨rfl,hx⟩)⟩
  · rintro ⟨h,g⟩ k x (u|⟨e,hx⟩)
    · exact h k x u
    · rw [e]; exact g x hx

def Accept (s : State r) (w : Word n) :=
  Sep r w ∧ Clear s.1 w ∧ Covered s.1 w ∧ Due s.2 w
def Allow (s : State r) (A : Layer) :=
  Legal r A ∧ (∀ x ∈ A, ¬ Past s.1 0 x) ∧ Unexpired s.2 A
def step (s : State r) (A : Layer) : State r :=
  (New s.1 A, NextDue s.1 s.2 A)

theorem split (s : State r) (A : Layer) (w : Word n) :
    Accept s (cons A w) ↔ Allow s A ∧ Accept (step s A) w := by
  simp only [Accept, Allow, step, sep_step, clear_cons, covered_cons, due_cons,
    clear_step, due_step, and_assoc, and_left_comm, and_comm]

def finish (s : State r) := ∀ k x, ¬ s.2 k x
lemma empty (s : State r) (w : Word 0) : Accept s w ↔ finish s := by
  simp [Accept,Sep,Clear,Covered,Due,Reach,finish]

def start (r : ℕ) : State r := (fun _ _ => False, fun _ _ => False)
lemma initial (w : Word n) : Accept (start r) w ↔ Maximal r w := by
  rw [maximal_iff]
  simp [Accept,start,Clear,Covered,Past,Due,Dom]

def dp (s : State r) : ℕ → ℕ
  | 0 => if finish s then 1 else 0
  | m+1 => ∑ A : Layer, if Allow s A then dp (step s A) m else 0

def indicator (s : State r) (w : Word n) : ℕ := if Accept s w then 1 else 0
theorem count (s : State r) (m : ℕ) :
    dp s m = ∑ w : Word m, indicator s w := by
  induction m generalizing s with
  | zero => rw [Fintype.sum_unique]; simp only [dp,indicator,empty]
  | succ m ih =>
    let e := Fin.consEquiv (n:=m) (fun _ => Layer)
    rw [← Fintype.sum_equiv e (fun z => indicator s (cons z.1 z.2)) (indicator s)
          (fun _ => rfl), Fintype.sum_prod_type, dp]
    apply Finset.sum_congr rfl
    intro A _
    by_cases h : Allow s A
    · rw [if_pos h,ih]; simp only [indicator,split,h,true_and]
    · simp [h,indicator,split]

def bases (r n : ℕ) := (Finset.univ.filter (fun w : Word n => Maximal r w)).card

theorem formula (r n : ℕ) : bases r n = dp (start r) n := by
  rw [count]
  simp only [indicator,initial,bases,← Finset.sum_filter]
  simp

#print axioms formula
end
end Tube
