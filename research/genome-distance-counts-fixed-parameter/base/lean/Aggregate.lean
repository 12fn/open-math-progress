/-!
Marked aggregation. Each recursive call chooses the whole cycle
containing the first still unused black edge. The list sum is the
specification. The smaller state in 'dynamic' needs only indices.
-/
namespace Signed.Chromosomes
open Finset

-- With m+1 unused black edges, place j further edges on this cycle.
def choices (m j : ℕ) : ℤ :=
  (2:ℤ)^j * (m.choose j : ℤ) * (j.factorial : ℤ)

variable (mark : ℕ → ℕ) (accept : ℕ → ℤ)

def byCycles : ℕ → ℕ → (List ℕ → ℤ) → ℤ
  | 0, r, F => accept r * F []
  | m+1, r, F => ∑ j : Fin (m+1), choices m j *
      byCycles (m-j.val) (r + mark (j.val+1)) (fun p => F ((j.val+1)::p))
termination_by n _ _ => n
decreasing_by omega

def dynamic (w : ℕ → ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, r, a, b, c => accept r * w a b c
  | m+1, r, a, b, c => ∑ j : Fin (m+1), choices m j *
      (dynamic w (m-j.val) (r + mark (j.val+1)) (a+(j.val+1)) b c +
       dynamic w (m-j.val) (r + mark (j.val+1)) a (b+(j.val+1)) c -
       2 * dynamic w (m-j.val) (r + mark (j.val+1)) a b (c+(j.val+1)))
termination_by n _ _ _ _ => n
decreasing_by all_goals omega

lemma transport (n r : ℕ) (F G : List ℕ → ℤ) (s : ℤ)
    (eq : ∀ p : List ℕ, p.sum = n → F p = s * G p) :
    byCycles mark accept n r F = s * byCycles mark accept n r G := by
  induction n using Nat.strong_induction_on generalizing r F G with
  | h n ih =>
    cases n with
    | zero =>
      rw [byCycles, byCycles, eq [] rfl]
      ring
    | succ m =>
      rw [byCycles, byCycles, mul_sum]
      apply sum_congr rfl
      intro j _
      rw [ih (m-j.val) (by omega) _ _ (fun p => G ((j.val+1)::p)) (by
        intro p hp
        apply eq
        simp only [List.sum_cons]
        omega)]
      ring

lemma byCycles_linear (n r : ℕ) (F G H : List ℕ → ℤ) :
    byCycles mark accept n r (fun p => F p + G p - 2 * H p) =
      byCycles mark accept n r F + byCycles mark accept n r G -
      2 * byCycles mark accept n r H := by
  induction n using Nat.strong_induction_on generalizing r F G H with
  | h n ih =>
    cases n with
    | zero => simp only [byCycles]; ring
    | succ m =>
      rw [byCycles, byCycles, byCycles, byCycles, mul_sum,
          ← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      rw [ih (m-j.val) (by omega) _ (fun p => F ((j.val+1)::p))
            (fun p => G ((j.val+1)::p)) (fun p => H ((j.val+1)::p))]
      ring

theorem dynamic_eq (w : ℕ → ℕ → ℕ → ℤ) (n r a b c : ℕ) :
    dynamic mark accept w n r a b c =
    byCycles mark accept n r (fun p => expand w p a b c) := by
  induction n using Nat.strong_induction_on generalizing r a b c with
  | h n ih =>
    cases n with
    | zero => rw [dynamic, byCycles, expand]
    | succ m =>
      rw [dynamic, byCycles]
      apply sum_congr rfl
      intro j _
      have h := ih (m-j.val) (by omega)
      rw [h, h, h]
      simp only [expand]
      rw [byCycles_linear mark accept _ _
        (fun p => expand w p (a+(j.val+1)) b c)
        (fun p => expand w p a (b+(j.val+1)) c)
        (fun p => expand w p a b (c+(j.val+1)))]

/-- The same three hypotheses as in the paper, with double counting expressed
as a single aggregate equality. N = m+1 and the desired count is count. -/
theorem joint_count (D : ℤ → List ℕ → ℤ)
    (init : ∀ (h : ℤ) (p : List ℕ), p.sum = 1 →
      (if h = 1 then base p else 0) = 2 * D h p)
    (contraction : ∀ (h : ℤ) (p : List ℕ), 1 < p.sum →
      step (D h) p + closeOne (D (h-1)) p = p.sum * D h p)
    (m : ℕ) (h count : ℤ)
    (double_count : byCycles mark accept (m+1) 0 (D h) =
      2^m * (m.factorial : ℤ) * count) :
    dynamic mark accept (weights m h) (m+1) 0 0 0 0 =
      2^(m+1) * ((m+1).factorial : ℤ) * (m.factorial : ℤ) * count := by
  rw [dynamic_eq, transport mark accept _ _ _ (D h) (2 * (m+1).factorial)
        (count_by_chromosomes D init contraction m h), double_count, pow_succ]
  ring

#print axioms dynamic_eq
#print axioms joint_count
end Signed.Chromosomes
