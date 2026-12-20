import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

namespace GraphSums

abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Bits (n : ℕ) := Fin n → Bool
variable {n : ℕ}

/-- Amplitudes before the common normalization. -/
def phase (x : Bits n) : List (Edge n) → ℤ
  | [] => 1
  | (i,j) :: es => if x i && x j then -(phase x es) else phase x es

/-- One independent complex 2-vector per site in each weighted product. -/
def HasSum (es : List (Edge n)) (r : ℕ) : Prop :=
  ∀ a : ℂ, ∃ c : Fin r → ℂ, ∃ v : Fin r → Fin n → Bool → ℂ,
    ∀ x : Bits n, a * (phase x es : ℂ) = ∑ t, c t * ∏ i, v t i (x i)

inductive Term (n : ℕ) where
  | wt (w : ℤ)
  | pin (i : Fin n) (b : Bool) (rest : Term n)
  | neg (i : Fin n) (rest : Term n)

open Term

def value (x : Bits n) : Term n → ℤ
  | wt w => w
  | pin i b t => if x i == b then value x t else 0
  | neg i t => if x i then -(value x t) else value x t

def total (x : Bits n) : List (Term n) → ℤ
  | [] => 0
  | t :: ts => value x t + total x ts

def coordinate (i : Fin n) (f : Bool → ℂ)
    (v : Fin n → Bool → ℂ) (j : Fin n) (b : Bool) : ℂ :=
  (if j = i then f b else 1) * v j b

lemma prod_coord (i : Fin n) (f : Bool → ℂ) (v : Fin n → Bool → ℂ) (x : Bits n) :
    (∏ j, coordinate i f v j (x j)) = f (x i) * ∏ j, v j (x j) := by
  unfold coordinate
  rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq' i (fun j => f (x j))]

theorem product_term (t : Term n) : ∃ w : ℂ, ∃ v : Fin n → Bool → ℂ,
    ∀ x : Bits n, (value x t : ℂ) = w * ∏ i, v i (x i) := by
  induction t with
  | wt w => exact ⟨w, fun _ _ => 1, by simp [value]⟩
  | pin i b t ih =>
    obtain ⟨w,v,h⟩ := ih
    refine ⟨w, coordinate i (fun d => if d == b then 1 else 0) v, fun x => ?_⟩
    rw [prod_coord, value]
    by_cases p : x i = b <;> simp [p,h]
  | neg i t ih =>
    obtain ⟨w,v,h⟩ := ih
    refine ⟨w, coordinate i (fun d => if d then -1 else 1) v, fun x => ?_⟩
    rw [prod_coord, value]
    cases p : x i <;> simp [h]

theorem sum_formula (ts : List (Term n)) (x : Bits n) :
    (total x ts : ℂ) = ∑ i, (value x (ts.get i) : ℂ) := by
  rw [← List.sum_ofFn]
  change _ = (List.ofFn ((fun t => (value x t : ℂ)) ∘ ts.get)).sum
  rw [← List.map_ofFn (f := ts.get) (g := fun t => (value x t : ℂ)),
    List.ofFn_get]
  induction ts with
  | nil => simp [total]
  | cons _ _ ih => simp [total, ih]

def decode (u : ℕ) : Bits n := fun i => u.testBit i.val

theorem covers (x : Bits n) : ∃ u < 2^n, decode u = x := by
  induction n with
  | zero => exact ⟨0, by decide, funext (fun i => Fin.elim0 i)⟩
  | succ m ih =>
    obtain ⟨u,hu,hx⟩ := ih (fun i => x i.succ)
    refine ⟨Nat.bit (x 0) u, ?_, ?_⟩
    · rw [Nat.bit_val, pow_succ]
      cases (x 0) <;> simp <;> omega
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Nat.testBit_bit_zero _ _
      · exact (Nat.testBit_bit_succ j.val _ _).trans (congrFun hx j)

def check (es : List (Edge n)) (ts : List (Term n)) : Bool :=
  (List.range (2^n)).all fun u => phase (decode u) es == total (decode u) ts

theorem sound {es : List (Edge n)} {ts : List (Term n)}
    (h : check es ts = true) : HasSum es ts.length := by
  intro a
  choose c v hv using fun i => product_term (ts.get i)
  refine ⟨fun i => a * c i, v, fun x => ?_⟩
  obtain ⟨u,hu,rfl⟩ := covers x
  have he : phase (decode u) es = total (decode u) ts :=
    eq_of_beq (List.all_eq_true.mp h u (List.mem_range.mpr hu))
  rw [he, sum_formula, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [hv, mul_assoc])

end GraphSums
