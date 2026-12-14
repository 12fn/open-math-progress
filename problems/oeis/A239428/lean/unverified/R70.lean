import R69
namespace A239428.Near
open A239428.Grid A239428.Ramp OMA.S_oeis_a239428
open Finset
open scoped Classical

theorem lower {X : Finset ℕ} {N w : ℕ} (hx : ∀ x ∈ X, x ≤ 4*N)
    (hw : 0 < w) (hw' : w ≤ N) (b : ℕ) :
    b * X.card * w ≤ 5*N*b^2 + 2*(close X w).card*w := by
  have hf : Set.MapsTo (fun x => x/w) ↑X ↑(range (4*N/w+1)) := fun x h =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hx x h)))
  have he : X.card = ∑ i ∈ range (4*N/w+1), (group X w i).card :=
    card_eq_sum_card_fiberwise hf
  have ht (t : ℕ) : (b+1)*t ≤ b^2+t^2 := by
    rcases le_total b t with h|h
    · rcases eq_or_lt_of_le h with h|h
      · subst t; nlinarith
      · nlinarith
    · nlinarith
  have hu := sum_le_sum (s := range (4*N/w+1))
    (fun i _ => ht (group X w i).card)
  rw [← mul_sum,← he,sum_add_distrib,sum_const,smul_eq_mul,card_range,
    ← grouped_square hx] at hu
  have hv := together_bound X hw
  have hm : (4*N/w+1)*w ≤ 5*N := by rw [add_mul];have := Nat.div_mul_le_self (4*N) w;omega
  linarith only [Nat.mul_le_mul_right w hu,Nat.mul_le_mul_right w hv,
    Nat.mul_le_mul_right (b^2) hm]

noncomputable def labels (N h : ℕ) (L R : Finset ℕ) (c : Color) :=
  (L ×ˢ R).biUnion (cloud N h ∅ c)

def fits (N : ℕ) (L R : Finset ℕ) := ∀ i ∈ L ×ˢ R, N < i.1+i.2 ∧ i.1+i.2 ≤ 2*N

theorem witness {N h z : ℕ} {L R : Finset ℕ} {c : Color}
    (hf : fits N L R) (hz : z ∈ labels N h L R c) :
    z ≤ 4*N ∧ ∃ l ∈ L, ∃ r ∈ R, ∃ x y, z+l=2*N+x ∧ z+y=2*N+r ∧
      (intervalCount x).Prime ∧ endsAt y ∧ deep h y := by
  obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨ht,hx,hy,_,hd,_⟩ := rows_info (mem_filter.mp hx).1
  have he := (hf i hi).2
  unfold label
  exact ⟨by omega,i.1,(mem_product.mp hi).1,i.2,(mem_product.mp hi).2,
    x,i.1+i.2-x,by omega,by omega,hx.1,hy,hd⟩
end A239428.Near
