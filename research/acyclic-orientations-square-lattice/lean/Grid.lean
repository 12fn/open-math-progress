import Mathlib

/-! The width and height m,n count faces. Arrow arrays are zero off their domains. -/
namespace Grid
abbrev Array2 := ℕ → ℕ → ℤ
def Step (a i j : ℤ) : Prop := (a = 1 ∧ i < j) ∨ (a = 0 ∧ j < i)

inductive Reach (m n s t : ℕ) (h v : Array2) : ℕ → ℕ → Prop
  | root : Reach m n s t h v s t
  | east {x y} : x < m → y ≤ n → h x y = 1 → Reach m n s t h v x y →
      Reach m n s t h v (x+1) y
  | west {x y} : x < m → y ≤ n → h x y = 0 → Reach m n s t h v (x+1) y →
      Reach m n s t h v x y
  | north {x y} : x ≤ m → y < n → v x y = 1 → Reach m n s t h v x y →
      Reach m n s t h v x (y+1)
  | south {x y} : x ≤ m → y < n → v x y = 0 → Reach m n s t h v x (y+1) →
      Reach m n s t h v x y

@[ext] structure AO (m n s t : ℕ) where
  h : Array2
  v : Array2
  inside : s ≤ m ∧ t ≤ n
  zeroH : ∀ x y, ¬ (x < m ∧ y ≤ n) → h x y = 0
  zeroV : ∀ x y, ¬ (x ≤ m ∧ y < n) → v x y = 0
  acyclic : ∃ r : Array2,
    (∀ x y, x < m → y ≤ n → Step (h x y) (r x y) (r (x+1) y)) ∧
    (∀ x y, x ≤ m → y < n → Step (v x y) (r x y) (r x (y+1)))
  rooted : ∀ x y, x ≤ m → y ≤ n → Reach m n s t h v x y

variable {m n s t : ℕ}
def curl (a : AO m n s t) (x y : ℕ) :=
  a.h x y + a.v (x+1) y - a.h x (y+1) - a.v x y

def Grad (a b : AO m n s t) (p : Array2) :=
  (∀ x y, x < m → y ≤ n → p (x+1) y - p x y = a.h x y - b.h x y) ∧
  (∀ x y, x ≤ m → y < n → p x (y+1) - p x y = a.v x y - b.v x y)

theorem potential (a b : AO m n s t)
    (e : ∀ x y, x < m → y < n → curl a x y = curl b x y) :
    ∃ p, Grad a b p := by
  let p : Array2 := fun x y =>
    (∑ i ∈ Finset.range x, (a.h i 0 - b.h i 0)) +
    ∑ j ∈ Finset.range y, (a.v x j - b.v x j)
  have vert (x y : ℕ) : p x (y+1) - p x y = a.v x y - b.v x y := by
    simp only [p, Finset.sum_range_succ]
    ring
  refine ⟨p, ?_, fun x y _ _ => vert x y⟩
  intro x y hx hy
  induction y with
  | zero => simp [p, Finset.sum_range_succ]; ring
  | succ y ih =>
    have u := e x y hx hy
    unfold curl at u
    have := ih (by omega)
    have := vert x y
    have := vert (x+1) y
    omega

theorem minimum (a b : AO m n s t) (p : Array2) (g : Grad a b p)
    {x y : ℕ} (w : Reach m n s t a.h a.v x y) : p s t ≤ p x y := by
  obtain ⟨_, bh, bv⟩ := b.acyclic
  induction w with
  | root => exact le_rfl
  | east hx hy val _ ih | west hx hy val _ ih =>
    have u := bh _ _ hx hy
    have := g.1 _ _ hx hy
    unfold Step at u
    omega
  | north hx hy val _ ih | south hx hy val _ ih =>
    have u := bv _ _ hx hy
    have := g.2 _ _ hx hy
    unfold Step at u
    omega

theorem determine (a b : AO m n s t)
    (e : ∀ x y, x < m → y < n → curl a x y = curl b x y) : a = b := by
  obtain ⟨p, g⟩ := potential a b e
  have rev : Grad b a (fun x y => -p x y) := by
    constructor
    · intro x y hx hy
      have := g.1 x y hx hy
      dsimp
      omega
    · intro x y hx hy
      have := g.2 x y hx hy
      dsimp
      omega
  have flat (x y) (hx : x ≤ m) (hy : y ≤ n) : p x y = p s t := by
    have := minimum a b p g (a.rooted x y hx hy)
    have h := minimum b a _ rev (b.rooted x y hx hy)
    omega
  apply AO.ext
  · funext x y
    by_cases d : x < m ∧ y ≤ n
    · have := g.1 x y d.1 d.2
      rw [flat _ _ d.1 d.2, flat _ _ d.1.le d.2] at this
      omega
    · rw [a.zeroH x y d, b.zeroH x y d]
  · funext x y
    by_cases d : x ≤ m ∧ y < n
    · have := g.2 x y d.1 d.2
      rw [flat _ _ d.1 d.2, flat _ _ d.1 d.2.le] at this
      omega
    · rw [a.zeroV x y d, b.zeroV x y d]

def Span (w a i j : ℤ) := 0 ≤ a ∧ a ≤ w ∧ (a = w → i < j) ∧ (a = 0 → j < i)

theorem Step.one {a i j} (h : Step a i j) : Span 1 a i j := by
  unfold Step at h
  unfold Span
  omega

theorem Step.two {a b i j k} (h : Step a i j) (g : Step b j k) :
    Span 2 (a+b) i k := by
  unfold Step at h g
  unfold Span
  omega

theorem rim {w a b c d i j k l}
    (A : Span w a i j) (B : Span w b j k) (C : Span w c l k) (D : Span w d i l) :
    -(2*w) < a + b - c - d ∧ a + b - c - d < 2*w := by
  unfold Span at *
  omega

theorem face (a : AO m n s t) (x y) (hx : x < m) (hy : y < n) :
    -2 < curl a x y ∧ curl a x y < 2 := by
  obtain ⟨_, h, v⟩ := a.acyclic
  exact rim (h x y hx hy.le).one (v _ y hx hy).one
    (h x _ hx hy).one (v x y hx.le hy).one

theorem four (a : AO m n s t) (x y) (hx : x+1 < m) (hy : y+1 < n) :
    let z := curl a x y + curl a (x+1) y + curl a x (y+1) + curl a (x+1) (y+1);
    -4 < z ∧ z < 4 := by
  obtain ⟨_, h, v⟩ := a.acyclic
  have hx' : x < m := by omega
  have hy' : y < n := by omega
  have u := rim
    ((h x y hx' hy'.le).two (h _ y hx hy'.le))
    ((v _ y hx hy').two (v _ _ hx hy))
    ((h x _ hx' hy).two (h _ _ hx hy))
    ((v x y hx'.le hy').two (v x _ hx'.le hy))
  dsimp [curl]
  simp only [← Nat.succ_eq_add_one] at u ⊢
  omega

def digit (a : AO m n s t) (x y : ℕ) : Fin 3 :=
  if e : x < m ∧ y < n then
    ⟨(curl a x y + 1).toNat, by have := face a x y e.1 e.2; omega⟩
  else 1

theorem digit_eq (a : AO m n s t) (x y) (hx : x < m) (hy : y < n) :
    ((digit a x y).val : ℤ) = curl a x y + 1 := by
  rw [digit, dif_pos ⟨hx,hy⟩]
  have := face a x y hx hy
  simp only
  omega

abbrev Quad := Fin 3 × Fin 3 × Fin 3 × Fin 3
def ok (q : Quad) := q ≠ (0,0,0,0) ∧ q ≠ (2,2,2,2)
instance (q : Quad) : Decidable (ok q) := by unfold ok; infer_instance
abbrev Block := {q : Quad // ok q}

theorem count_block : Fintype.card Block = 79 := by decide +kernel

def pack (a : AO m n s t) (x y : ℕ) : Block :=
  ⟨(digit a x y, digit a (x+1) y, digit a x (y+1), digit a (x+1) (y+1)), by
    by_cases d : x+1 < m ∧ y+1 < n
    · have u := four a x y d.1 d.2
      have f := digit_eq a x y (by omega) (by omega)
      have g := digit_eq a (x+1) y d.1 (by omega)
      have h := digit_eq a x (y+1) (by omega) d.2
      have j := digit_eq a (x+1) (y+1) d.1 d.2
      simp only [ok, ne_eq, Prod.mk.injEq]
      constructor <;> rintro ⟨hf,hg,hh,hj⟩ <;>
        rw [hf] at f <;> rw [hg] at g <;> rw [hh] at h <;> rw [hj] at j <;>
        norm_num at f g h j <;> omega
    · have z : digit a (x+1) (y+1) = 1 := dif_neg d
      simp [ok, z]⟩

def encode (a : AO m n s t) (i : Fin ((m+1)/2) × Fin ((n+1)/2)) :=
  pack a (2*i.1.val) (2*i.2.val)

theorem injective_code : Function.Injective (encode (m:=m) (n:=n) (s:=s) (t:=t)) := by
  intro a b eq
  apply determine
  intro x y hx hy
  have h := congrArg Subtype.val
    (congrFun eq (⟨x/2,by omega⟩, ⟨y/2,by omega⟩))
  simp only [encode, pack, Prod.mk.injEq] at h
  have d : digit a x y = digit b x y := by
    have X : x = 2*(x/2) ∨ x = 2*(x/2)+1 := by omega
    have Y : y = 2*(y/2) ∨ y = 2*(y/2)+1 := by omega
    rcases X with f|f <;> rcases Y with g|g <;> rw [f,g]
    · exact h.1
    · exact h.2.2.1
    · exact h.2.1
    · exact h.2.2.2
  have u := digit_eq a x y hx hy
  rw [d, digit_eq b x y hx hy] at u
  omega

instance (m n s t : ℕ) : Finite (AO m n s t) :=
  Finite.of_injective _ injective_code

noncomputable def a0 (m n s t : ℕ) := Nat.card (AO m n s t)

theorem packing (m n s t : ℕ) :
    a0 m n s t ≤ 79 ^ (((m+1)/2) * ((n+1)/2)) := by
  have u := Nat.card_le_card_of_injective _
    (injective_code (m:=m) (n:=n) (s:=s) (t:=t))
  rw [Nat.card_eq_fintype_card (α:= _ → Block), Fintype.card_fun, count_block,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at u
  exact u

theorem integer_bound (m n s t : ℕ) :
    a0 m n s t ^ 4 ≤ 79 ^ ((m+1)*(n+1)) := by
  apply le_trans (Nat.pow_le_pow_left (packing m n s t) 4)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have u := Nat.mul_le_mul (show 2*((m+1)/2) ≤ m+1 by omega)
    (show 2*((n+1)/2) ≤ n+1 by omega)
  convert u using 1
  ring

noncomputable def rate (m n s t : ℕ) : ℝ :=
  (a0 m n s t : ℝ) ^ (1 / (((m+1)*(n+1) : ℕ) : ℝ) : ℝ)

noncomputable def cap := (79 : ℝ) ^ (1/4 : ℝ)

theorem rate_bound (m n s t : ℕ) : rate m n s t ≤ cap := by
  let N : ℕ := (m+1)*(n+1)
  have hn : (0:ℝ) < N := by unfold N; positivity
  have p : (a0 m n s t : ℝ)^4 ≤ (79 : ℝ)^N := by exact_mod_cast integer_bound m n s t
  have q := Real.rpow_le_rpow (by positivity) p (show 0 ≤ (1/4:ℝ) / N by positivity)
  rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (a0 m n s t : ℝ)),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 79),
    show (↑(4:ℕ):ℝ) * (1/4 / N) = 1 / N by norm_num; ring,
    show (N:ℝ) * (1/4 / N) = 1/4 by field_simp] at q
  exact q

theorem strict : cap < 3 := by
  have h := Real.rpow_lt_rpow (by norm_num : (0:ℝ) ≤ 79)
    (by norm_num : (79:ℝ) < 3^(4:ℕ)) (by norm_num : (0:ℝ) < 1/4)
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 3),
      show (↑(4:ℕ):ℝ)*(1/4) = 1 by norm_num, Real.rpow_one] at h
  exact h

open Filter Topology

theorem iterated_bound (L : ℕ → ℝ) (α₀ : ℝ)
    (strip : ∀ m, Tendsto (fun n => rate m n 0 0) atTop (𝓝 (L m)))
    (lattice : Tendsto L atTop (𝓝 α₀)) :
    α₀ ≤ cap ∧ cap < 3 := by
  refine ⟨le_of_tendsto lattice (Eventually.of_forall fun m => ?_), strict⟩
  exact le_of_tendsto (strip m) (Eventually.of_forall fun n => rate_bound m n 0 0)

#print axioms Grid.integer_bound
#print axioms Grid.iterated_bound
end Grid
