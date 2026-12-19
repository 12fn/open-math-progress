import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

-- Use the entire integer lattice. The coordinate none is time, some i is spatial coordinate i.
noncomputable section
open Function
namespace GCA
set_option linter.unusedSectionVars false
abbrev L (ι : Type) := Option ι → ℤ
variable {ι A B C : Type} {p : ℕ}
def Digit (p : ℕ) (d : L ι) : Prop := ∀ i, 0 ≤ d i ∧ d i < (p : ℤ)
def step (p : ℕ) (d x : L ι) : L ι := fun i => p * x i + d i
-- A finite partition that distinguishes outputs and is stable under appending a digit.
def Auto (p : ℕ) (f : L ι → A) : Prop :=
  ∃ (B : Type) (_ : Finite B) (s : L ι → B),
    (∀ x y, s x = s y → f x = f y) ∧
    ∀ d, Digit p d → ∀ x y, s x = s y → s (step p d x) = s (step p d y)

variable {f : L ι → A} {g : L ι → B}
lemma const_auto (p : ℕ) (a : A) : Auto (ι := ι) p (fun _ => a) :=
  ⟨Unit, inferInstance, fun _ => (), by simp⟩
lemma Auto.map (hf : Auto p f) (k : A → B) : Auto p (fun x => k (f x)) := by
  obtain ⟨S, sfin, s, h, h'⟩ := hf
  exact ⟨S, sfin, s, fun x y e => congrArg k (h x y e), h'⟩
lemma Auto.pair (hf : Auto p f) (hg : Auto p g) (k : A → B → C) :
    Auto p (fun x => k (f x) (g x)) := by
  obtain ⟨S, sfin, s, h, h'⟩ := hf
  obtain ⟨T, tfin, t, j, j'⟩ := hg
  refine ⟨S × T, inferInstance, fun x => (s x, t x), ?_, ?_⟩
  · intro x y e
    dsimp only
    rw [h x y (congrArg Prod.fst e), j x y (congrArg Prod.snd e)]
  · exact fun d hd x y e => Prod.ext (h' d hd x y (congrArg Prod.fst e))
      (j' d hd x y (congrArg Prod.snd e))
lemma Auto.congr (hf : Auto p f) {g : L ι → A} (e : ∀ x, f x = g x) : Auto p g :=
  funext e ▸ hf
lemma Auto.reflect (hf : Auto p f) (k : B → A) (hi : Injective k)
    (e : ∀ x, k (g x) = f x) : Auto p g := by
  obtain ⟨S, sf, s, h, h'⟩ := hf
  exact ⟨S, sf, s, fun x y eq => hi (by rw [e, e, h x y eq]), h'⟩
lemma auto_pi {J : Type} [Finite J] (u : J → L ι → A) (h : ∀ j, Auto p (u j)) :
    Auto p (fun x j => u j x) := by
  unfold Auto at h
  choose T tf t ht using h
  have : ∀ j, Finite (T j) := tf
  exact ⟨∀ j, T j, inferInstance, fun x j => t j x,
    fun x y e => funext fun j => (ht j).1 x y (congrFun e j),
    fun d hd x y e => funext fun j => (ht j).2 d hd x y (congrFun e j)⟩

def Bound (r : ℕ) (v : L ι) := ∀ i, -(r : ℤ) ≤ v i ∧ v i ≤ r
abbrev Box (ι : Type) (r : ℕ) := {v : L ι // Bound r v}
variable [Finite ι]
instance boxFinite (r : ℕ) : Finite (Box ι r) :=
  Finite.of_injective (fun v i => (⟨v.val i, v.property i⟩ : Set.Icc (-(r:ℤ)) (r:ℤ)))
    (fun _ _ h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i)))

lemma bounded {J : Type} [Finite J] (v : J → L ι) : ∃ r : ℕ, ∀ j, Bound r (v j) := by
  obtain ⟨r, hr⟩ := (Set.finite_range (fun ji : J × Option ι => (v ji.1 ji.2).natAbs)).bddAbove
  refine ⟨r, fun j i => ?_⟩
  have h : (v j i).natAbs ≤ r := hr ⟨(j,i), rfl⟩
  omega

def buf (s : L ι → B) (r : ℕ) (x : L ι) (i : Box ι r) := s (x + i.val)
lemma unbuf {s : L ι → B} {r : ℕ} {x y : L ι} (e : buf s r x = buf s r y) : s x = s y := by
  simpa [buf] using congrFun e ⟨0, by intro i; simp⟩

def Stable (p : ℕ) (s : L ι → B) : Prop :=
  ∀ d, Digit p d → ∀ x y, s x = s y → s (step p d x) = s (step p d y)

-- The same bounded neighbourhood works after division with a signed carry.
lemma carry {s : L ι → B} {r : ℕ} {x y v : L ι} (hp : 2 ≤ p)
    (hs : Stable p s) (e : buf s r x = buf s r y)
    (hv : ∀ i, -((p:ℤ)-1)*r ≤ v i ∧ v i ≤ ((p:ℤ)-1)*r) :
    buf s r (step p v x) = buf s r (step p v y) := by
  funext ⟨a,ha⟩
  let d : L ι := fun i => (v i + a i) % (p:ℤ)
  let c : L ι := fun i => (v i + a i) / (p:ℤ)
  have hp' : 0 < (p:ℤ) := by omega
  have hd : Digit p d := fun i => ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hp'⟩
  have hc : Bound r c := by
    intro i
    dsimp [c]
    have := hv i
    have := ha i
    constructor
    · apply (Int.le_ediv_iff_mul_le hp').mpr
      linarith
    · apply Int.lt_add_one_iff.mp
      apply (Int.ediv_lt_iff_lt_mul hp').mpr
      linarith
  have aux (z : L ι) : step p v z + a = step p d (z + c) := by
    ext i
    simp only [step, d, c, Pi.add_apply, mul_add]
    linarith [Int.mul_ediv_add_emod (v i + a i) p]
  dsimp [buf]
  rw [aux, aux]
  exact hs d hd _ _ (congrFun e ⟨c,hc⟩)

lemma Auto.shift (hp : 2 ≤ p) (hf : Auto p f) (v : L ι) :
    Auto p (fun x => f (x + v)) := by
  obtain ⟨S, sf, s, ho, hs⟩ := hf
  obtain ⟨r, hr⟩ := bounded (fun _ : Unit => v)
  refine ⟨Box ι (r+1) → S, inferInstance, buf s (r+1), ?_, ?_⟩
  · intro x y e
    exact ho _ _ (congrFun e ⟨v, by intro i; have : -(r:ℤ) ≤ v i ∧ v i ≤ r := hr () i; omega⟩)
  · intro d hd x y e
    apply carry hp hs e
    intro i
    specialize hd i
    push_cast
    constructor <;> nlinarith

open Classical
lemma auto_point (hp : 2 ≤ p) (v : L ι) :
    Auto p (fun x => decide (x = v)) := by
  have hz : Auto p (fun x : L ι => decide (x = 0)) := by
    refine ⟨Bool, inferInstance, fun x => decide (x = 0), fun _ _ e => e, ?_⟩
    have aux (d : L ι) (hd : Digit p d) (x : L ι) : step p d x = 0 ↔ x = 0 ∧ d = 0 := by
      constructor
      · intro he
        have hh (i : Option ι) : x i = 0 ∧ d i = 0 := by
          have hh : (p:ℤ) * x i + d i = 0 := congrFun he i
          specialize hd i
          rcases lt_trichotomy (x i) 0 with h|h|h
          · have h' : x i ≤ -1 := by omega
            nlinarith
          · exact ⟨h, by rw [h, mul_zero, zero_add] at hh; exact hh⟩
          · nlinarith
        exact ⟨funext fun i => (hh i).1, funext fun i => (hh i).2⟩
      · rintro ⟨rfl,rfl⟩; ext; simp [step]
    intro d hd x y he
    simp only [decide_eq_decide] at he ⊢
    rw [aux d hd, aux d hd, he]
  apply (hz.shift hp (-v)).congr
  intro x
  simp [← sub_eq_add_neg, sub_eq_zero]


lemma auto_finsupp (hp : 2 ≤ p) (f : L ι → A) (a : A) (hf : {x | f x ≠ a}.Finite) :
    Auto p f := by
  let D := {x | f x ≠ a}
  have := hf.to_subtype
  have hh := auto_pi (p := p) (fun j : D => fun x => decide (x = j.val))
    (fun j => auto_point hp j.val)
  obtain ⟨S,sf,s,ho,hs⟩ := hh
  refine ⟨S,sf,s,?_,hs⟩
  intro x y h
  have he (j : D) : x = j.val ↔ y = j.val := by
    simpa only [decide_eq_decide] using congrFun (ho x y h) j
  by_cases hx : f x = a
  · by_cases hy : f y = a
    · exact hx.trans hy.symm
    · exact congrArg f ((he ⟨y,hy⟩).mpr rfl)
  · exact congrArg f ((he ⟨x,hx⟩).mp rfl).symm

def Past (a : A) (g : L ι → A) := ∀ x, x none < 0 → g x = a
def sec (p : ℕ) (d : L ι) (g : L ι → A) := fun x => g (step p d x)
def Local (E : (L ι → A) → L ι → A) : Prop :=
  ∃ b : ℕ, ∀ f x y, (∀ v, Bound b v → f (x+v) = f (y+v)) → E f x = E f y

lemma local_id : Local (ι := ι) (A := A) id :=
  ⟨0, fun _ _ _ h => by simpa using h 0 (by intro; simp)⟩
lemma Local.combine {U V : (L ι → A) → L ι → A}
    (h : Local U) (k : Local V) (op : A → A → A) :
    Local (fun g x => op (U g x) (V g x)) := by
  obtain ⟨b,h⟩ := h
  obtain ⟨c,k⟩ := k
  refine ⟨b+c, fun f x y e => congrArg₂ op (h f x y ?_) (k f x y ?_)⟩
  all_goals intro v hv; apply e; intro i; specialize hv i; omega

lemma Local.shift {E : (L ι → A) → L ι → A} (h : Local E) (v : L ι) :
    Local (fun f x => E f (x+v)) := by
  obtain ⟨b,h⟩ := h
  obtain ⟨c,hc⟩ := bounded (fun _ : Unit => v)
  refine ⟨b+c, fun f x y e => h f _ _ ?_⟩
  intro w hw
  rw [add_assoc, add_assoc]
  apply e
  intro i
  have : -(c:ℤ) ≤ v i ∧ v i ≤ c := hc () i
  specialize hw i
  simp only [Pi.add_apply]
  omega

-- The possible sections are determined by their D-images. Bound those images
-- by a single finite partition and prove closure under all digit sections.
lemma solve [Finite A] (hp : 2 ≤ p) (a : A) (D E : (L ι → A) → L ι → A)
    (hD : ∀ g h, Past a g → Past a h → D g = D h → g = h)
    (hE : Local E) (hint : ∀ d g, D (sec p d g) = sec p d (E (D g)))
    (hf : Past a f) (ha : Auto p (D f)) : Auto p f := by
  obtain ⟨S,sf,s,ho,hs⟩ := ha
  obtain ⟨b,hb⟩ := hE
  let r := b+1
  let u := buf s r
  let K : Set (L ι → A) := {g | Past a g ∧ ∀ x y, u x = u y → D g x = D g y}
  have fk : f ∈ K := ⟨hf, fun x y e => ho x y (unbuf e)⟩
  have fin : K.Finite := by
    let W := Set.range (fun z : (Box ι r → S) → A => z ∘ u)
    refine Set.Finite.of_injOn (f := D) (t := W) ?_
      (fun g hg h hh eq => hD _ _ hg.1 hh.1 eq) (Set.finite_range _)
    intro g hg
    refine ⟨fun t => if e : ∃ x, u x = t then D g e.choose else a, ?_⟩
    ext x
    have ex : ∃ y, u y = u x := ⟨x,rfl⟩
    simp only [comp_apply, dif_pos ex]
    exact hg.2 _ _ ex.choose_spec
  have closed (g : K) (d : L ι) (hd : Digit p d) : sec p d g.val ∈ K := by
    constructor
    · intro x hx
      apply g.property.1
      change (p:ℤ) * x none + d none < 0
      have := hd none
      have : x none ≤ -1 := by omega
      nlinarith
    · intro x y e
      rw [hint]
      apply hb
      intro v hv
      apply g.property.2
      have aux (z : L ι) : step p d z + v = step p (d+v) z := by
        ext; simp [step, add_assoc]
      rw [aux, aux]
      apply carry hp hs e
      intro i
      specialize hd i
      specialize hv i
      simp only [Pi.add_apply, r, Nat.cast_add, Nat.cast_one]
      constructor <;> nlinarith
  have := fin.to_subtype
  exact ⟨K → A, inferInstance, fun x g => g.val x, fun _ _ e => congrFun e ⟨f,fk⟩,
    fun d hd _ _ e => funext fun g => congrFun e ⟨_,closed g d hd⟩⟩


lemma past_eq {a : A} {f g : L ι → A} (hf : Past a f) (hg : Past a g)
    (h : ∀ x, (∀ v : L ι, v none < 0 → f (x+v) = g (x+v)) → f x = g x) : f = g := by
  suffices ∀ (n : ℕ) (x : L ι), x none < n → f x = g x from
    funext fun x => this ((x none).toNat+1) x (by omega)
  intro n
  induction n with
  | zero => exact fun x hx => (hf x (by omega)).trans (hg x (by omega)).symm
  | succ n ih =>
    intro x hx
    exact h x fun v hv => ih _ (by simp only [Pi.add_apply]; omega)

section
variable [Group A]
def along (v : L ι) : ℕ → (L ι → A) → L ι → A
  | 0, _, _ => 1
  | n+1, f, x => f x * along v n f (x+v)
lemma along_local (v : L ι) (n : ℕ) : Local (along v n (A:=A)) := by
  induction n with
  | zero => exact ⟨0,fun _ _ _ _ => rfl⟩
  | succ n ih => exact local_id.combine (ih.shift v) (· * ·)
def diff (v : L ι) (g : L ι → A) (x : L ι) := g x * (g (x+v))⁻¹
lemma along_diff (v : L ι) (n : ℕ) (g : L ι → A) (x : L ι) :
    along v n (diff v g) x = g x * (g (x + n • v))⁻¹ := by
  induction n generalizing x with
  | zero => simp [along]
  | succ n ih => simp only [along, ih, diff, succ_nsmul', add_assoc, mul_assoc, inv_mul_cancel_left]

-- Taking p steps along a ray telescopes, even in a noncommutative group.
lemma det_solve [Finite A] (hp : 2 ≤ p) {v : L ι} (hv : v none < 0) (hf : Past 1 f)
    (ha : Auto p (diff v f)) : Auto p f := by
  refine solve hp 1 (diff v) (along v p) ?_ (along_local _ _) ?_ hf ha
  · intro g h hg hh e
    apply past_eq hg hh
    intro x ih
    have := congrFun e x
    simp only [diff, ih v hv, mul_left_inj] at this
    exact this
  · intro d g
    ext x
    simp only [sec, diff, along_diff]
    have : step p d (x+v) = step p d x + p • v := by
      ext i
      simp [step, mul_add, add_right_comm, nsmul_eq_mul]
    rw [this]
end

end GCA
