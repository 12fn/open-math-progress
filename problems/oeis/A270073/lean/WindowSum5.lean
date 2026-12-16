import WindowDrop5
namespace FourSquareRefinement.Window
open Finset Moment Boxes
variable {F : Type*} [Field F] {p K U V L M N q : ℕ} {i : F} {z w u v : ℤ × ℤ}
variable [Fintype F] [DecidableEq F] [Fact p.Prime] [CharP F p]
variable (A : Supply U) {S : Finset Pair}

noncomputable def fieldBox (i : F) (V : ℕ) := (Boxes.box 0 V).image (pt i)
noncomputable def block (i : F) (V : ℕ) (e : Pair × ℕ) :=
  ∑ v∈Boxes.box 0 V, χ (pt i (e.1+prod (A.elt e.2) v))

lemma box_card (V : ℕ) : (Boxes.box 0 V).card=V^2 := by
  simp [Boxes.box,Int.card_Ioc,sq]

omit [Fintype F] [DecidableEq F] in
lemma shift_inj (hp : p%4=3) (hi : i^2= -1) (hv : 2*V<p) :
    Set.InjOn (pt i) (Boxes.box 0 V) :=
  fun _ hz _ hw => bounded_inj hp hi hv (box_bound hz) (box_bound hw)

lemma field_card (hp : p%4=3) (hi : i^2= -1) (hv : 2*V<p) :
    (fieldBox i V).card=V^2 := by
  rw [fieldBox,card_image_of_injOn (shift_inj hp hi hv),box_card]

lemma block_bound (i : F) (e : Pair × ℕ) : block A i V e≤(V:ℝ)^2 := by
  unfold block
  calc
    _ ≤ ∑ _v∈Boxes.box 0 V, (1:ℝ) :=
      sum_le_sum (fun _ _ => (le_abs_self _).trans (Moment.abs_le _))
    _ = _ := by simp [box_card]

lemma from_block (hp : p%4=3) (hi : i^2= -1) (hv : 2*V<p) (hu : 2*U<p)
    {e : Pair × ℕ} (he : e∈S ×ˢ A.primes) :
    block A i V e ≤ |win (fieldBox i V) (ratio A i e)| := by
  have hn := elt_ne A hp hi hu (mem_product.mp he).2
  have hh : block A i V e=χ (pt i (A.elt e.2))*win (fieldBox i V) (ratio A i e) := by
    rw [block,win,fieldBox,sum_image (shift_inj hp hi hv),mul_sum]
    apply sum_congr rfl
    intro v _
    rw [pt_add,pt_prod hi,← chi_mul,mul_add,ratio,mul_div_cancel₀ _ hn]
  rw [hh]
  exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_of_le_one_left (abs_nonneg _) (Moment.abs_le _))

end FourSquareRefinement.Window
