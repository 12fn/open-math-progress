import R2p
open OMA.S_oeis_a262954
namespace A262954

namespace Mesh
open Finset Wave Local Smooth Arc
open scoped ComplexConjugate
noncomputable section

def linear (H q a : ℕ) (w : ℕ → ℝ) :=
  ∑ x ∈ range H, (w x:ℂ)*psi q (a*(8*x^4))

def amp (H n : ℕ) (v : Node) :=
  (kernelL v.1 : ℂ)*linear H v.1 v.2 (fun x => series (cap v.1 x n))

theorem amp_zero (H : ℕ) (v : Node) : amp H 0 v = 0 := by
  simp [amp,linear,cap,cut,series]

theorem incr_amp (H i j q a : ℕ) :
    incr (amp H) i j (q,a) = (kernelL q:ℂ) * linear H q a (jump q i j) := by
  simp only [incr,amp,linear,← mul_sub,← sum_sub_distrib,jump,Complex.ofReal_sub,sub_mul]

theorem ram_real {q : ℕ} (hq : 0 < q) (u v : ℕ) :
    ((ram q u v).re:ℂ) = ram q u v := by
  rw [ram_formula hq]
  simp only [Complex.re_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp

theorem packet_re {T : Finset ℕ} (ht : ∀ d ∈ T, 0 < d) (H n : ℕ) :
    packet T (amp H n) (8*n+1) = (Arc.part H n T:ℂ) := by
  rw [packet,sum_nodes,Arc.part,Complex.ofReal_sum]
  apply sum_congr rfl
  intro q hq
  simp only [amp,linear,mul_sum,sum_mul,Complex.ofReal_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Arc.segment,Arc.trace,Complex.ofReal_mul,Complex.ofReal_mul,ram_real (ht _ hq),ram,mul_sum,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  have he : tone q (8*n+1) a = conj (psi q (a*(8*n+1))) := by
    rw [tone,psi,e_neg,Nat.cast_mul,mul_comm (a:ℝ)]
  rw [he,chord,cap]
  ring

theorem linear_gram (H : ℕ) {q : ℕ} (hq : 0 < q) (w : ℕ → ℝ) :
    ∑ a ∈ range q, ‖linear H q a w‖^2 =
    ∑ x ∈ range H, ∑ y ∈ range H,
      if 8*x^4 ≡ 8*y^4 [MOD q] then (q:ℝ)* (w x * w y) else 0 := by
  have h (a : ℕ) :
      ‖linear H q a w‖ = ‖∑ x ∈ range H, (w x:ℂ)*tone q a (8*x^4)‖ := by
    rw [← RCLike.norm_conj (linear H q a w),linear,map_sum]
    congr 1
    apply sum_congr rfl
    intro x _
    rw [map_mul,Complex.conj_ofReal,tone,e_neg,psi,Nat.cast_mul]
  simp_rw [h]
  apply Complex.ofReal_injective
  have he := gram hq (range H) (fun x => 8*x^4) (fun x => (w x:ℂ))
  rw [Complex.ofReal_sum,he]
  simp only [Complex.conj_ofReal,Complex.ofReal_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  split <;> simp [mul_comm]


def meet (H q : ℕ) : ℝ :=
  ∑ x ∈ range H, ∑ y ∈ range H, if 8*x^4 ≡ 8*y^4 [MOD q] then 1 else 0

theorem meet_pos (H q : ℕ) : 0 ≤ meet H q :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

theorem linear_cost {N i b q : ℕ} (hn : N ≤ 2^b) (hi : i < b)
    (hq : 0 < q) (H : ℕ) :
    (∑ a ∈ red q, ∑ j ∈ range N, ‖linear H q a (jump q i j)‖^2) ≤
      (q:ℝ)* (4*((b:ℝ)+3))*meet H q := by
  rw [sum_comm]
  apply le_trans (b := ∑ j ∈ range N, ∑ a ∈ range q, ‖linear H q a (jump q i j)‖^2)
  · apply sum_le_sum
    intro j _
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)
  simp_rw [linear_gram H hq]
  rw [sum_comm,meet,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro y _
  by_cases he : 8*x^4 ≡ 8*y^4 [MOD q]
  · simp only [if_pos he,← mul_sum,mul_one]
    exact mul_le_mul_of_nonneg_left (jump_product hn hi q x y) (by positivity)
  · simp [he]

theorem amp_cost {N i b q : ℕ} (hn : N ≤ 2^b) (hi : i < b)
    (hq : 0 < q) (H : ℕ) :
    (∑ a ∈ red q, ∑ j ∈ range N, ‖incr (amp H) i j (q,a)‖^2) ≤
      4*((b:ℝ)+3)*(meet H q / q) := by
  simp_rw [incr_amp,_root_.norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,← mul_sum]
  apply le_trans (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (kernel_abs hq) 2)
    (linear_cost hn hi hq H)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  apply le_of_eq
  field_simp


theorem packet_cost {N i b D : ℕ} {T : Finset ℕ} (hn : N ≤ 2^b) (hi : i < b)
    (ht : T ⊆ Icc 1 D) (H : ℕ) :
    (∑ v ∈ nodes T, ∑ j ∈ range N, ‖incr (amp H) i j v‖^2) ≤
      4*((b:ℝ)+3)*∑ q ∈ T, meet H q / q := by
  have he : ∀ f : Node → ℝ, ∑ v ∈ nodes T, f v =
      ∑ q ∈ T, ∑ a ∈ red q, f (q,a) := by
    intro f
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum]
    exact sum_nodes T (fun v => (f v:ℂ))
  rw [he,mul_sum]
  exact sum_le_sum fun _ h => amp_cost hn hi (mem_Icc.mp (ht h)).1 H

theorem tail_square {N b D U : ℕ} {T : Finset ℕ} (hn : N ≤ 2^b)
    (ht : T ⊆ Icc 1 D) (hu : 0 < U) (hD : D^2 ≤ U) (hs : 8*N ≤ U) (H : ℕ) :
    ∑ n ∈ range N, (Arc.part H n T)^2 ≤
      (b:ℝ)^2 * (64*U*(4*((b:ℝ)+3)*∑ q ∈ T, meet H q / q)) := by
  have h := maximal ht hu hD hs hn (amp_zero H)
    (fun i hi => packet_cost hn hi ht H)
  simp only [packet_re (fun d h => (mem_Icc.mp (ht (show d ∈ T from h))).1),
    Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  exact h

end
end Mesh
end A262954
