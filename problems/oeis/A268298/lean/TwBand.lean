import TwRows
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

def twBand (Q c M : ℕ) : Finset ℕ :=
  M.divisors.filter (fun f => Q≤c*f ∧ f≤4*c*Q)

def twSpan {k n : ℕ} (r : TmRow k n) (c : ℕ) :=
  Finset.univ.filter (fun j => r.Q≤c*r.x j)

lemma tw_upper {x y t Q c : ℕ} (hq : 0<Q) (hp : t<(Q+1)*(Q+1))
    (he : t=x*y) (hx : Q≤c*x) : y≤4*c*Q := by
  have h1 : t≤4*Q^2 := by nlinarith
  apply (Nat.mul_le_mul_left_iff hq).mp
  calc
    Q*y ≤ c*x*y := Nat.mul_le_mul_right _ hx
    _ = c*t := by rw [he,mul_assoc]
    _ ≤ c*(4*Q^2) := Nat.mul_le_mul_left _ h1
    _ = Q*(4*c*Q) := by ring

lemma tw_span_card {k n : ℕ} (r : TmRow k n) (c : ℕ) :
    (twSpan r c).card ≤ (twBand r.Q c r.M).card := by
  let f := fun j => (r.e j).val.1
  apply Finset.card_le_card_of_injOn f
  · intro j hj
    have hh := (mem_filter.mp hj).2
    have hu := tw_upper (tm_row_pos r) (Nat.lt_succ_sqrt _) (tm_row_factor r j) hh
    have hf := tm_row_props r j
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨_,hf.2.2.symm⟩,(Nat.zero_lt_of_lt r.large).ne'⟩,
      hh.trans (Nat.mul_le_mul_left _ (min_le_right _ _)),(le_max_right _ _).trans hu⟩
  intro i _ j _ he
  apply r.e.injective
  apply Subtype.ext
  apply Prod.ext he
  have hi := tm_row_props r i
  have hj := tm_row_props r j
  change (r.e i).val.1=(r.e j).val.1 at he
  rw [he] at hi
  exact Nat.mul_left_cancel (Nat.zero_lt_of_lt hj.2.1) (hi.2.2.trans hj.2.2.symm)

lemma tw_low {k n d : ℕ} (r : TmRow k n)
    (hd : 3^(k+1)=d ∨ d.Prime ∧ d∣r.M) : ∃ j, r.x j≤d := by
  rcases hd with rfl|⟨hp,g,hg⟩
  · obtain ⟨j,hj⟩ := th_row_index (g:=1) r r.large (mul_one _)
    exact ⟨j,by rw [hj,mul_one];exact min_le_left _ _⟩
  obtain ⟨j,hj⟩ := th_row_index r hp.one_lt hg.symm
  exact ⟨j,by rw [hj];exact min_le_right _ _⟩
