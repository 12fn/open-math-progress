import WindowUpper5
namespace FourSquareRefinement.Window
open Finset Moment Boxes
variable {F : Type*} [Field F] {p K U V L M N q : ℕ} {i : F} {z w u v : ℤ × ℤ}
variable [Fintype F] [DecidableEq F] [Fact p.Prime] [CharP F p]
variable (A : Supply U) {S : Finset Pair}

open scoped Classical in
noncomputable def outliers (p K : ℕ) [Fact p.Prime] :=
  (Boxes.box 0 K).filter fun z => ¬IsSquare (zn z:ZMod p)

lemma sum_at (hc : Fintype.card F=p^2) (hp : p%4=3)
    (hi : i^2= -1) (hk : 2*K<p) (d : Pair) (hs : ∀ z∈S, z+d∈Boxes.box 0 K) :
    (S.card:ℝ)-2*(outliers p K).card ≤ ∑ z∈S, χ (pt i (z+d)) := by
  classical
  let T := S.filter fun z => ¬IsSquare (zn (z+d):ZMod p)
  have ht : T.card≤(outliers p K).card := by
    apply card_le_card_of_injOn (fun z => z+d)
    · intro z hz
      obtain ⟨hz,h⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hs z hz,h⟩
    exact (add_left_injective d).injOn
  have hh : (∑ z∈S, (1-(if ¬IsSquare (zn (z+d):ZMod p) then (2:ℝ) else 0))) ≤
      ∑ z∈S, χ (pt i (z+d)) := by
    apply sum_le_sum
    intro z hz
    split
    · linarith [(_root_.abs_le.mp (Moment.abs_le (pt i (z+d)))).1]
    next h =>
      rw [square_of_norm hc hp hi (box_nonzero hp hi hk (hs z hz)) (not_not.mp h)]
      simp
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hh
  change (S.card:ℝ)*1-T.card*2≤_ at hh
  linarith only [hh, show (T.card:ℝ)≤(outliers p K).card by exact_mod_cast ht]

lemma triple_bound (S : Finset Pair) (P : Finset ℕ) (T : Finset Pair)
    (f : Pair → ℕ → Pair → ℝ) (c : ℝ)
    (hf : ∀ q∈P, ∀ v∈T, c≤∑ z∈S, f z q v) :
    c*P.card*T.card ≤ ∑ e∈S ×ˢ P, ∑ v∈T, f e.1 e.2 v := by
  rw [sum_product,sum_comm]
  have he : ∑ _q∈P, ∑ _v∈T, c = c*P.card*T.card := by
    simp only [sum_const,nsmul_eq_mul];ring
  rw [← he]
  apply sum_le_sum
  intro q hq
  rw [sum_comm (s:=S)]
  exact sum_le_sum (hf q hq)

lemma sum_lower (hc : Fintype.card F=p^2) (hp : p%4=3)
    (hi : i^2= -1) (hk : 2*K<p)
    (hs : ∀ z∈S, ∀ d, bounded (2*U*V) d → z+d∈Boxes.box 0 K) :
    (S.card-2*((outliers p K).card:ℝ))*A.primes.card*V^2 ≤
      ∑ e∈S ×ˢ A.primes, block A i V e := by
  rw [← Nat.cast_pow,← box_card]
  exact triple_bound S A.primes (Boxes.box 0 V) (fun z q v => χ (pt i (z+prod (A.elt q) v)))
    ((S.card:ℝ)-2*(outliers p K).card) (fun q hq v hv =>
      sum_at hc hp hi hk (prod (A.elt q) v) (fun z hz =>
        hs z hz _ (prod_bound (A.bound q hq) (box_bound hv))))

end FourSquareRefinement.Window
