import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
namespace Indicated
def v (q : ℕ) := q*q+q+1

structure Plane (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (q : ℕ) where
  star : A → Finset B
  line : B → Finset A
  inc : ∀ a b, b ∈ star a ↔ a ∈ line b
  points : Fintype.card A = v q
  lines : Fintype.card B = v q
  through : ∀ a, (star a).card = q+1
  onLine : ∀ b, (line b).card = q+1
  join : ∀ a a', a ≠ a' → (star a ∩ star a').card = 1
  meet : ∀ b b', b ≠ b' → (line b ∩ line b').card = 1

namespace Plane
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable {q : ℕ} (D : Plane A B q)

def dual : Plane B A q :=
  ⟨D.line, D.star, fun a b => (D.inc b a).symm, D.lines, D.points, D.onLine, D.through,
    D.meet, D.join⟩

def deg (S : Finset A) (b : B) := (S ∩ D.line b).card
def avoid (S : Finset A) := univ.filter fun b => D.deg S b = 0

lemma mem_avoid {S : Finset A} {l : B} :
    l ∈ D.avoid S ↔ ∀ a ∈ S, l ∉ D.star a := by
  simp [avoid, deg, Finset.ext_iff, D.inc]

lemma swap (S : Finset A) (Y : Finset B) (f : B → ℕ) :
    ∑ l ∈ Y, D.deg S l * f l = ∑ a ∈ S, ∑ l ∈ Y ∩ D.star a, f l := by
  have h (l : B) : D.deg S l * f l = ∑ a ∈ S, if l ∈ D.star a then f l else 0 := by
    rw [← sum_filter]
    have e : S.filter (fun a => l ∈ D.star a) = S ∩ D.line l := by
      ext
      simp [D.inc]
    simp [e, deg]
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← sum_filter]
  congr 1

lemma local_count (S : Finset A) (a : A) :
    ∑ l ∈ D.star a, D.deg S l = S.card + if a ∈ S then q else 0 := by
  have h := D.swap S (D.star a) (fun _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul, Nat.cast_id] at h
  rw [h]
  have he (b : A) : (D.star a ∩ D.star b).card = 1 + if a = b then q else 0 := by
    split
    · subst b
      simp [D.through, add_comm]
    · rw [D.join _ _ (by assumption)]
  simp_rw [he]
  rw [sum_add_distrib, sum_ite_eq]
  simp

lemma first (S : Finset A) : ∑ l, D.deg S l = S.card * (q+1) := by
  simpa [D.through] using D.swap S univ (fun _ => 1)

lemma second (S : Finset A) : ∑ l, D.deg S l * D.deg S l = S.card * (S.card+q) := by
  rw [D.swap]
  simp only [univ_inter, D.local_count]
  rw [sum_congr (s₂ := S) (g := fun _ => S.card + q) rfl (by intro x hx; simp [hx])]
  simp

lemma bound_ineq (S : Finset A) (l : B) :
    3 * D.deg S l + (if D.deg S l = 0 then 2 else 0) ≤ D.deg S l * D.deg S l + 2 := by
  generalize D.deg S l = n
  split
  · subst n; decide
  · by_cases h : n = 1
    · subst n; decide
    · have h2 : 2 ≤ n := by omega
      nlinarith

lemma union_bound (S : Finset A) :
    3 * (S.card * (q+1)) + (D.avoid S).card * 2 ≤ S.card * (S.card+q) + v q * 2 := by
  have h := sum_le_sum (s := univ) (fun l _ => D.bound_ineq S l)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, D.first, D.second, ← sum_filter] at h
  simpa [avoid, D.lines] using h

lemma arc {S : Finset A} (sz : S.card = q+1)
    (eq : v q + 1 ≤ 2 * ((D.avoid S).card + S.card)) (l : B) : D.deg S l ≤ 2 := by
  have h : ∀ b ∈ (univ : Finset B),
      3 * D.deg S b + (if D.deg S b = 0 then 2 else 0) ≤ D.deg S b * D.deg S b + 2 :=
    fun b _ => D.bound_ineq S b
  have e := D.union_bound S
  have he : (∑ b, (3 * D.deg S b + (if D.deg S b = 0 then 2 else 0))) =
      ∑ b, (D.deg S b * D.deg S b + 2) := by
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, D.first, D.second, ← sum_filter]
    simp only [sum_const, nsmul_eq_mul, card_univ, D.lines]
    change 3 * _ + (D.avoid S).card * 2 = _
    unfold v at *
    nlinarith
  have ht := (sum_eq_sum_iff_of_le h).mp he l (mem_univ _)
  split at ht <;> nlinarith

def tans (S : Finset A) := univ.filter fun l => D.deg S l = 1

lemma tan_count {S : Finset A} (arc : ∀ l, D.deg S l ≤ 2) :
    (D.tans S).card + S.card * (S.card + q) = 2 * (S.card * (q+1)) := by
  have e (l : B) : (if D.deg S l = 1 then 1 else 0) + D.deg S l * D.deg S l =
      2 * D.deg S l := by
    have := arc l
    generalize D.deg S l = n at *
    have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases this with h|h|h <;> subst n <;> decide
  have h := sum_congr (s₁ := univ) rfl (fun l _ => e l)
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, D.second, D.first] at h
  simpa [tans] using h

lemma tan_at {S : Finset A} (arc : ∀ l, D.deg S l ≤ 2) (a : A) :
    S.card + (if a ∈ S then q else 0) + D.dual.deg (D.tans S) a +
      2 * (D.avoid S ∩ D.star a).card = 2 * (q+1) := by
  have e (l : B) : D.deg S l + (if D.deg S l = 1 then 1 else 0) +
      (if D.deg S l = 0 then 2 else 0) = 2 := by
    have := arc l
    generalize D.deg S l = n at *
    have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases this with h|h|h <;> subst n <;> decide
  have h := sum_congr (s₁ := D.star a) rfl (fun l _ => e l)
  rw [sum_add_distrib, sum_add_distrib, D.local_count, ← sum_filter, ← sum_filter] at h
  have eq (k : ℕ) : (D.star a).filter (fun l => D.deg S l = k) =
      (univ.filter (fun l => D.deg S l = k)) ∩ D.star a := by
    ext
    simp [and_comm]
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, D.through, eq] at h
  change _ + (D.tans S ∩ D.star a).card + (D.avoid S ∩ D.star a).card * 2 = _ at h
  change _ + (D.tans S ∩ D.star a).card + _ = _
  linarith

lemma no_next (hq : 4 ≤ q) {S : Finset A} (sz : S.card = q+1)
    (arc : ∀ l, D.deg S l ≤ 2) (a : A) (ha : a ∉ S)
    (one : (D.avoid S ∩ D.star a).card = 1) : False := by
  let T := D.tans S
  let d := D.dual.deg T
  have ht : T.card = q+1 := by
    have h := D.tan_count arc
    dsimp [T]
    nlinarith
  have h1 : ∑ b, d b = (q+1)*(q+1) := by unfold d; rw [D.dual.first, ht]
  have h2 : ∑ b, d b * d b = (q+1)*(q+1+q) := by
    change ∑ b, D.dual.deg T b * D.dual.deg T b = _
    rw [D.dual.second, ht]
  have hon (b : A) (h : b ∈ S) : d b = 1 := by
    have hc := D.tan_at arc b
    have hz : D.avoid S ∩ D.star b = ∅ := by
      ext l
      simp only [mem_inter, mem_avoid, notMem_empty, iff_false]
      exact fun ⟨hm,hl⟩ => hm b h hl
    rw [if_pos h, hz, card_empty] at hc
    change D.dual.deg (D.tans S) b = 1
    omega
  let E := univ \ S
  have he : E.card = q*q := by
    dsimp [E]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, D.points, sz]
    unfold v
    omega
  have h1e : ∑ b ∈ E, d b = q * (q+1) := by
    have hh := sum_sdiff (f := d) (subset_univ S)
    rw [sum_congr (s₁ := S) rfl hon, h1] at hh
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, sz] at hh
    unfold E
    nlinarith
  have h2e : ∑ b ∈ E, d b * d b = 2 * (q*(q+1)) := by
    have hh := sum_sdiff (f := fun b => d b * d b) (subset_univ S)
    rw [sum_congr (s₁ := S) (g := fun _ => 1) rfl (by intro b hb; simp [hon b hb]), h2] at hh
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, sz] at hh
    unfold E
    nlinarith
  have par (b : A) (hb : b ∈ E) : d b + 2 * (D.avoid S ∩ D.star b).card = q+1 := by
    have hc := D.tan_at arc b
    rw [if_neg (mem_sdiff.mp hb).2] at hc
    change D.dual.deg (D.tans S) b + _ = _
    omega
  have ae : a ∈ E := mem_sdiff.mpr ⟨mem_univ _, ha⟩
  have da := par a ae
  rw [one] at da
  by_cases odd : q % 2 = 1
  · have le : ∀ b ∈ E, 2*d b ≤ d b * d b := by
      intro b hb
      have hp := par b hb
      have : d b = 0 ∨ 2 ≤ d b := by omega
      rcases this with h|h <;> nlinarith
    have hh := (sum_eq_sum_iff_of_le le).mp (by rw [← mul_sum,h1e,h2e]) a ae
    nlinarith
  · have le : ∀ b ∈ E, d b * d b + (q+1) ≤ (q+2)*d b := by
      intro b hb
      have hp := par b hb
      have lo : 1 ≤ d b := by omega
      have hi : d b ≤ q+1 := by omega
      nlinarith
    have hh := (sum_eq_sum_iff_of_le le).mp (by
      rw [sum_add_distrib, ← mul_sum, h1e, h2e, sum_const, he]
      simp only [nsmul_eq_mul, Nat.cast_id]
      ring) a ae
    nlinarith

end Plane
end Indicated
