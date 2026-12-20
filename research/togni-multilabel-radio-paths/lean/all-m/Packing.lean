import Certificate
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open Finset

namespace Strip

/-- Reflection exchanges the two boundary strips. -/
theorem reflected {C : ℤ → Finset ℕ} {M k : ℕ} (v : Separated k C)
    (ht : ∀ i, ∀ x ∈ C i, x ≤ M) :
    Separated k (fun i => (C i).image (M - ·)) := by
  intro i j x hx y hy ne
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  have sep := v i j a ha b hb (by omega)
  have haM := ht i a ha
  have hbM := ht j b hb
  omega

abbrev Cell := ℤ × ℤ

def ball : Finset Cell :=
  {(-2,0), (-1,-1), (-1,0), (-1,1), (0,-2), (0,-1), (0,0),
    (0,1), (0,2), (1,-1), (1,0), (1,1), (2,0)}

theorem radius : ∀ d ∈ ball, d.1.natAbs + d.2.natAbs ≤ 2 := by
  simp only [ball, mem_insert, mem_singleton]
  rintro d (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide

/-- Count the cells below the cut, with either choice of vertical orientation. -/
theorem edgeCount (y : ℕ) :
    (ball.filter fun d => (y : ℤ) + d.2 < 8).card = weight y ∧
    (ball.filter fun d => (y : ℤ) - d.2 < 8).card = weight y := by
  by_cases h : y < 10
  · have small : ∀ i : Fin 10,
        (ball.filter fun d => (i.val : ℤ) + d.2 < 8).card = weight i.val ∧
        (ball.filter fun d => (i.val : ℤ) - d.2 < 8).card = weight i.val := by decide +kernel
    exact small ⟨y,h⟩
  have z : weight y = 0 := by
    simp [weight, show ¬y < 6 by omega, show y ≠ 6 by omega, show y ≠ 7 by omega,
      show y ≠ 8 by omega, show y ≠ 9 by omega]
  rw [z, card_eq_zero, card_eq_zero]
  constructor <;> apply filter_eq_empty_iff.mpr <;> intro d hd <;> have := radius d hd <;> omega


section
variable (B : Finset Cell) (r cut : ℕ) (w : ℕ → ℕ)
  (rad : ∀ d ∈ B, d.1.natAbs + d.2.natAbs ≤ r)
  (edges : ∀ y : ℕ, (B.filter fun d => (y : ℤ) + d.2 < cut).card = w y ∧
    (B.filter fun d => (y : ℤ) - d.2 < cut).card = w y)

def interior (M y : ℕ) : Finset Cell :=
  B.filter fun d => cut ≤ (y : ℤ) + d.2 ∧ (y : ℤ) + d.2 ≤ (M : ℤ) - cut

include edges in
theorem splitBall {M y : ℕ} (hM : 2*cut ≤ M+1) (hy : y ≤ M) :
    (interior B cut M y).card + w y + w (M-y) = B.card := by
  rw [← (edges y).1, ← (edges (M-y)).2]
  unfold interior
  simp only [card_eq_sum_ones, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  split_ifs <;> omega

/-- Each middle cell is indexed by its centre and its displacement. -/
abbrev Centre := (_ : ℕ) × ℕ
abbrev Entry := (_ : Centre) × Cell

def locate (e : Entry) : Cell :=
  (e.1.1 + e.2.1, e.1.2 + e.2.2)

include rad in
theorem middle {C : ℤ → Finset ℕ} (v : Separated (2*r) C) (n M : ℕ) :
    (∑ i ∈ range n, ∑ y ∈ C i, (interior B cut M y).card) ≤ (n+2*r)*(M+1-2*cut) := by
  let S : Finset Centre := (range n).sigma fun i => C i
  let D : Finset Entry := S.sigma fun p => interior B cut M p.2
  let box := Icc (-(r : ℤ)) (n+r-1) ×ˢ Icc (cut : ℤ) (M-cut)
  have info (e : Entry) (he : e ∈ D) :
      e.1.1 < n ∧ e.1.2 ∈ C e.1.1 ∧ e.2.1.natAbs + e.2.2.natAbs ≤ r ∧
      cut ≤ (e.1.2 : ℤ) + e.2.2 ∧ (e.1.2 : ℤ) + e.2.2 ≤ (M : ℤ)-cut := by
    simp only [D, S, mem_sigma, mem_range, interior, mem_filter] at he
    exact ⟨he.1.1, he.1.2, rad _ he.2.1, he.2.2⟩
  have bound : D.card ≤ box.card := by
    apply card_le_card_of_injOn locate
    · intro e he
      have := info e he
      simp only [box, SetLike.mem_coe, mem_product, mem_Icc, locate]
      omega
    · rintro ⟨⟨i,y⟩,a,b⟩ he ⟨⟨j,z⟩,c,d⟩ hf eq
      have E := info _ he
      have F := info _ hf
      simp only [locate, Prod.mk.injEq] at eq
      dsimp at E F
      have same : i = j ∧ y = z := by
        by_contra h
        have := v i j y E.2.1 z F.2.1 (by omega)
        omega
      obtain ⟨rfl,rfl⟩ := same
      obtain ⟨rfl,rfl⟩ : a = c ∧ b = d := by omega
      rfl
  have size : box.card = (n+2*r)*(M+1-2*cut) := by
    simp only [box, card_product, Int.card_Icc]
    congr 1 <;> omega
  rw [size, show D.card = ∑ i ∈ range n, ∑ y ∈ C i, (interior B cut M y).card by
    simp only [D, S, card_eq_sum_ones, sum_sigma]] at bound
  exact bound

include rad edges in
/-- Packing bound with two copies of the boundary estimate. M is the last row. -/
theorem volume {C : ℤ → Finset ℕ} {m n M q L : ℕ}
    (boundaryBound : ∀ A, Separated (2*r) A → q * (∑ i ∈ range n, (A i).sum w) ≤ L)
    (large : 2*cut ≤ M+1) (v : Separated (2*r) C) (ht : ∀ i, ∀ x ∈ C i, x ≤ M)
    (count : ∀ i : ℕ, i < n → (C i).card = m) :
    q * (n * (m * B.card)) ≤ q * ((n+2*r)*(M+1-2*cut)) + L + L := by
  have bot := boundaryBound C v
  have top := boundaryBound _ (reflected v ht)
  have mid := middle B r cut rad v n M
  have flip (i : ℕ) : ((C i).image (M - ·)).sum w =
      ∑ y ∈ C i, w (M-y) := by
    apply sum_image
    intro y hy z hz e
    have hy' := ht i y hy
    have hz' := ht i z hz
    dsimp only at e
    omega
  change q * (∑ i ∈ range n, ((C i).image (M - ·)).sum w) ≤ _ at top
  simp_rw [flip] at top
  have total : (∑ i ∈ range n, ∑ y ∈ C i, (interior B cut M y).card) +
      (∑ i ∈ range n, (C i).sum w) + (∑ i ∈ range n, ∑ y ∈ C i, w (M-y))
        = n * (m * B.card) := by
    simp only [← sum_add_distrib]
    calc
      _ = ∑ _i ∈ range n, m * B.card := by
        apply sum_congr rfl
        intro i hi
        calc
          _ = ∑ _y ∈ C i, B.card := sum_congr rfl fun y hy => splitBall B cut w edges large (ht i y hy)
          _ = _ := by simp [count i (mem_range.mp hi)]
      _ = _ := by simp
  rw [← total, Nat.mul_add, Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left q mid) bot) top

end

theorem packing {C : ℤ → Finset ℕ} {m n : ℕ} (hm : 2 ≤ m)
    (v : Valid C) (ht : ∀ i, ∀ x ∈ C i, x ≤ 13*m-2)
    (count : ∀ i : ℕ, i < n → (C i).card = m) :
    n ≤ 104*m + 222 := by
  let M := 13*m-2
  have large : 15 ≤ M := by unfold M; omega
  have vol := volume ball 2 8 weight radius edgeCount
    (q := 4) (L := 33*n+127) (fun A h => boundary A h n) (by omega) v ht count
  rw [show ball.card = 13 by decide, show 13*m-2+1-2*8 = M-15 by unfold M; omega] at vol
  have id : (n+4)*(M-15) + (n+4)*17 = (n+4)*(13*m) := by
    rw [← Nat.left_distrib, show M-15+17 = 13*m by unfold M; omega]
  linarith only [vol, id]

end Strip
