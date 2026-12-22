import Block
noncomputable section
open Finset
namespace Centre
variable {b k v : ℕ}
abbrev Layout (b k v : ℕ) := Fin b → Fin k → Fin v
abbrev Weights (b k : ℕ) := Fin b → Fin k → ℝ

def Balanced (x : Weights b k) := ∀ p, ∑ i, x p i = 0

def mass (d : Fin k → Fin v) (x : Fin k → ℝ) (t : Fin v) :=
  ∑ i, if d i = t then x i else 0

def contrast (D : Layout b k v) (x : Weights b k) (t : Fin v) :=
  ∑ p, mass (D p) (x p) t

def Saturated (D : Layout b k v) :=
  b*k + 1 = b+v ∧ ∀ x : Weights b k, Balanced x →
    (∀ t, contrast D x t = 0) → ∀ p i, x p i = 0

def Bound (D : Layout b k v) (ρ : ℕ → ℝ) (L : ℝ) :=
  ∀ x : Weights b k, Balanced x →
    ∑ p, Q ρ (x p) ≤ L * ∑ t, (contrast D x t)^2

def Star (D : Layout b k v) (c : Fin b → Fin k) (u : Fin v) :=
  (∀ p, D p (c p) = u) ∧ (∀ p i, i ≠ c p → ∀ q j, D q j = D p i → q = p ∧ j = i)

lemma dualMass (d : Fin k → Fin v) (x : Fin k → ℝ) (g : Fin v → ℝ) :
    ∑ t, mass d x t * g t = ∑ i, x i * g (d i) := by
  simp only [mass, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]; simp

lemma dualContrast (D : Layout b k v) (x : Weights b k) (g : Fin v → ℝ) :
    ∑ t, contrast D x t * g t = ∑ p, ∑ i, x p i * g (D p i) := by
  simp only [contrast, sum_mul]
  rw [sum_comm]; simp_rw [dualMass]

variable {D : Layout b k v} {c : Fin b → Fin k} {u : Fin v}

lemma privateVal (hs : Star D c u) (x : Weights b k) (p : Fin b) (i : Fin k)
    (hi : i ≠ c p) : contrast D x (D p i) = x p i := by
  unfold contrast mass
  rw [sum_eq_single_of_mem p (mem_univ _)]
  · rw [sum_eq_single_of_mem i (mem_univ _), if_pos rfl]
    intro j _ hj
    exact if_neg fun e => hj (hs.2 p i hi p j e).2
  · intro q _ hq
    exact sum_eq_zero fun j _ => if_neg fun e => hq (hs.2 p i hi q j e).1

lemma starSat (hs : Star D c u) (size : b*k+1 = b+v) : Saturated D := by
  refine ⟨size, ?_⟩
  intro x hx hz p i
  have t (j) (h : j ≠ c p) : x p j = 0 := (privateVal hs x p j h).symm.trans (hz _)
  by_cases e : i = c p
  · subst i
    have a := hx p
    rwa [sum_eq_single_of_mem (c p) (mem_univ _) (fun j _ h => t j h)] at a
  · exact t i e

lemma starNorm (hs : Star D c u) (x : Weights b k) :
    ∑ p, Free (c p) (x p) ≤ ∑ t, (contrast D x t)^2 := by
  let g := fun t => if t = u then (0 : ℝ) else contrast D x t
  calc
    _ = ∑ p, ∑ i, x p i * g (D p i) := by
      apply sum_congr rfl
      intro p _
      rw [sqFree]
      apply sum_congr rfl
      intro i _
      by_cases e : i = c p
      · simp [e, g, hs.1]
      · have h : D p i ≠ u := fun t =>
          e (hs.2 p i e p (c p) ((hs.1 p).trans t.symm)).2.symm
        simp [e,g,h,privateVal hs x p i e,sq]
    _ = ∑ t, contrast D x t * g t := (dualContrast D x g).symm
    _ ≤ _ := by
      apply sum_le_sum
      intro t _
      unfold g
      split
      · rw [mul_zero]; exact sq_nonneg _
      · exact (sq _).symm.le

def pair (p q : Fin b) (x y : Fin k → ℝ) : Weights b k :=
  fun a i => if a = p then x i else if a = q then -y i else 0

variable {p q : Fin b} {s t : Fin k}

lemma pairBal (p q : Fin b) {x y : Fin k → ℝ} (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) :
    Balanced (pair p q x y) := by
  intro a
  by_cases e : a = p <;> by_cases f : a = q <;> simp [pair,e,f,hx,hy,sum_neg_distrib]

lemma pairSum (hp : p ≠ q) (x y : Fin k → ℝ) (g : Fin b → (Fin k → ℝ) → ℝ)
    (hg : ∀ a, g a (fun _ => 0) = 0) :
    ∑ a, g a (pair p q x y a) = g p x + g q (fun i => -y i) := by
  have h (a : Fin b) : g a (pair p q x y a) =
      (if a = p then g p x else 0) + (if a = q then g q (fun i => -y i) else 0) := by
    unfold pair
    by_cases e : a = p
    · subst a; simp [hp]
    by_cases f : a = q
    · subst a; simp [e]
    simp [e,f,hg]
  simp_rw [h]
  rw [sum_add_distrib]; simp

lemma pairMass (hp : p ≠ q) (x y : Fin k → ℝ) (a : Fin v) :
    contrast D (pair p q x y) a = mass (D p) x a - mass (D q) y a := by
  unfold contrast
  rw [pairSum hp x y (fun j z => mass (D j) z a) (by simp [mass])]
  simp [mass, sub_eq_add_neg, ← sum_neg_distrib]
  apply sum_congr rfl; intro i _; split <;> simp

lemma pairQ (hp : p ≠ q) (x y : Fin k → ℝ) (ρ : ℕ → ℝ) :
    ∑ a, Q ρ (pair p q x y a) = Q ρ x + Q ρ y := by
  rw [pairSum hp x y (fun _ z => Q ρ z) (by simp [Q])]
  simp [Q]

def diff (i j : Fin k) (l : Fin k) : ℝ :=
  (if l = i then 1 else 0) - (if l = j then 1 else 0)

lemma diffSum (i j : Fin k) : ∑ l, diff i j l = 0 := by
  simp [diff, sum_sub_distrib]

lemma diffMass (d : Fin k → Fin v) (i j : Fin k) (a : Fin v) :
    mass d (diff i j) a = (if d i = a then 1 else 0) - (if d j = a then 1 else 0) := by
  have h := dualMass d (diff i j) (fun t => if t = a then 1 else 0)
  simp only [diff, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at h
  simpa [mul_ite] using h

lemma disjoint (hd : Saturated D) (hp : p ≠ q)
    {i j : Fin k} (e : D p i = D q j) (f : D p s = D q t) : i = s := by
  have h := hd.2 _ (pairBal p q (diffSum i s) (diffSum j t)) (by
    intro a; rw [pairMass hp, diffMass, diffMass, e, f, sub_self]) p i
  by_contra ne
  simp [pair,diff,ne] at h

lemma binary (hd : Saturated D) (hp : p ≠ q) : Function.Injective (D p) := by
  intro i j e
  have h := hd.2 _ (pairBal p q (diffSum i j) (diffSum i i)) (by
    intro a; rw [pairMass hp, diffMass, diffMass, e, sub_self, sub_self, sub_zero]) p i
  by_contra ne
  simp [pair,diff,ne] at h

lemma linked (hd : Saturated D) (hb : 2 ≤ b) :
    ∃ (p q : Fin b) (s t : Fin k), p ≠ q ∧ D p s = D q t := by
  by_contra h
  have inj : Function.Injective (fun a : Fin b × Fin k => D a.1 a.2) := by
    rintro ⟨p,i⟩ ⟨q,j⟩ e
    change D p i = D q j at e
    by_cases a : p = q
    · subst q
      have aux : ∃ r : Fin b, p ≠ r := by
        by_cases g : p.val = 0
        · exact ⟨⟨1,by omega⟩, fun t => by have := congrArg Fin.val t; simp [g] at this⟩
        · exact ⟨⟨0,by omega⟩, fun t => g (congrArg Fin.val t)⟩
      obtain ⟨r,hr⟩ := aux
      rw [binary hd hr e]
    exact False.elim (h ⟨p,q,i,j,a,e⟩)
  have u := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_prod, Fintype.card_fin] at u
  have := hd.1
  omega

lemma normMass (d : Fin k → Fin v) (hd : Function.Injective d) (x : Fin k → ℝ) :
    ∑ a, mass d x a ^ 2 = ∑ i, x i ^ 2 := by
  simp only [sq]
  rw [dualMass]
  have e (i : Fin k) : mass d x (d i) = x i := by simp [mass, hd.eq_iff]
  simp_rw [e]

lemma crossMass (hd : Saturated D) (hp : p ≠ q) (e : D p s = D q t)
    (x y : Fin k → ℝ) :
    ∑ a, mass (D p) x a * mass (D q) y a = x s * y t := by
  rw [dualMass, sum_eq_single_of_mem s (mem_univ _)]
  · simp [mass,e,(binary hd hp.symm).eq_iff]
  · intro i _ hi
    have z : mass (D q) y (D p i) = 0 :=
      sum_eq_zero fun j _ => if_neg fun f => hi (disjoint hd hp f.symm e)
    rw [z,mul_zero]

lemma pairNorm (hd : Saturated D) (hp : p ≠ q) (e : D p s = D q t)
    (x y : Fin k → ℝ) (a : x s = y t) :
    ∑ l, (contrast D (pair p q x y) l)^2 = Free s x + Free t y := by
  simp_rw [pairMass hp, sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [normMass _ (binary hd hp), normMass _ (binary hd hp.symm), crossMass hd hp e]
  unfold Free; rw [a]; ring

end Centre
