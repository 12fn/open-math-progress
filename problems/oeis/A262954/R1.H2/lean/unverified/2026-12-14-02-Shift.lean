import Row
namespace A262954.BoxSum
open Finset DivSum Local Arc
open scoped Classical
noncomputable section
variable {n x d v H L X Y T R U a b : ℕ} {c B : ℝ} {f g : ℕ → ℝ}


def shift (r : ℕ → ℕ) (c : ℝ) (x d : ℕ) := coef (r x) d - if d=1 then c else 0

variable {r : ℕ → ℕ}
theorem shift_left (ht : 0<T) (x : ℕ) :
    block (shift r c x) 0 T = block (coef (r x)) 0 T - c := by
  unfold block shift
  rw [sum_sub_distrib,sum_ite_eq',if_pos (mem_Ioc.mpr ⟨by decide,ht⟩)]

theorem shift_right (ht : 0<T) (hl : 2*T^2 ≤ r x) :
    block (fun d => W T (r x) d * shift r c x d) 0 (5*T) =
      block (fun d => W T (r x) d * coef (r x) d) 0 (5*T) - T*c := by
  unfold block shift
  simp_rw [mul_sub,mul_ite,mul_zero]
  rw [sum_sub_distrib,sum_ite_eq',if_pos (mem_Ioc.mpr ⟨by decide,by omega⟩),
    W_low (by decide) (by nlinarith)]

theorem shift_row (ht : 0<T) (hl : 2*T^2 ≤ r x) (hu : r x ≤ 5*T^2) (hm : r x%8=1) :
    (∑ t ∈ Ico T (2*T),block (shift r c x) 0 t) +
    block (fun d => W T (r x) d * shift r c x d) 0 (5*T) =
      T*((sigma 2 (r x):ℝ)-2*c) := by
  rw [sum_congr rfl (fun t h => shift_left (r:=r) (c:=c)
    (ht.trans_le (mem_Ico.mp h).1) x),sum_sub_distrib,sum_const,Nat.card_Ico,
    show 2*T-T=T by omega,nsmul_eq_mul,shift_right ht hl]
  linarith only [combined hm ht hu]

theorem rect_eq (A : ℕ → ℕ → ℝ) (l X : ℕ) :
    rect A l X = ∑ x ∈ range l, block (A x) 0 X := by
  unfold rect block partialD
  rw [sum_comm]

theorem shift_rect (ht : 0<T) (L : ℕ) :
    rect (shift r c) L T = (∑ x ∈ range L, block (coef (r x)) 0 T) - L*c := by
  rw [rect_eq]
  simp_rw [shift_left ht]
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]

theorem transfer (ha : Antitone r) (hl : ∀ x < H, 2*T^2 ≤ r x)
    (hu : ∀ x < H, r x ≤ 5*T^2) (hm : ∀ x < H, r x%8=1)
    (ht : 0<T) (hn : 0 ≤ B)
    (hb : ∀ l ≤ H, ∀ i, T ≤ i → i ≤ 5*T → |rect (shift r c) l i| ≤ B) :
    |(∑ x ∈ range H, (sigma 2 (r x):ℝ))-2*H*c| ≤ 8*B := by
  have he : (∑ t ∈ Ico T (2*T),rect (shift r c) H t) + weighted (shift r c) r H T =
      T*((∑ x ∈ range H, (sigma 2 (r x):ℝ))-2*H*c) := by
    simp_rw [rect_eq]
    rw [sum_comm,weighted,← sum_add_distrib,sum_congr rfl (fun x hx =>
      shift_row (c:=c) ht (hl x (mem_range.mp hx)) (hu x (mem_range.mp hx))
      (hm x (mem_range.mp hx))),← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    ring
  have hs : |∑ t ∈ Ico T (2*T),rect (shift r c) H t| ≤ T*B := by
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (fun t h => hb H le_rfl t (mem_Ico.mp h).1
      (by have := (mem_Ico.mp h).2; omega))).trans
    rw [sum_const,Nat.card_Ico,show 2*T-T=T by omega,nsmul_eq_mul]
  have hi := (abs_add_le ..).trans (add_le_add hs (weighted_le ha hl hu ht hn hb))
  rw [he,abs_mul,Nat.abs_cast] at hi
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<T by positivity)
  exact hi.trans_eq (by ring)

end
end A262954.BoxSum
