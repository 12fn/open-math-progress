import R2n
open OMA.S_oeis_a262954
namespace A262954

namespace Mesh
open Finset Wave Local Smooth
open scoped ComplexConjugate
noncomputable section

def snap (i n : ℕ) := (n/2^i)*2^i

def incr (A : ℕ → Node → ℂ) (i j : ℕ) (v : Node) :=
  A ((2*j+1)*2^i) v - A ((2*j)*2^i) v

def step (T : Finset ℕ) (A : ℕ → Node → ℂ) (i n : ℕ) :=
  packet T (A (snap i n)) (8*n+1) - packet T (A (snap (i+1) n)) (8*n+1)

theorem step_sum (T : Finset ℕ) {A : ℕ → Node → ℂ} (ha : ∀ v, A 0 v=0)
    {n b : ℕ} (hn : n < 2^b) :
    ∑ i ∈ range b, step T A i n = packet T (A n) (8*n+1) := by
  rw [show (∑ i ∈ range b, step T A i n) =
        packet T (A (snap 0 n)) (8*n+1) - packet T (A (snap b n)) (8*n+1)
      from sum_range_sub' (fun i => packet T (A (snap i n)) (8*n+1)) b]
  simp [snap,Nat.div_eq_of_lt hn,packet,ha]

theorem step_one (T : Finset ℕ) (A : ℕ → Node → ℂ) (i n : ℕ) :
    step T A i n = 0 ∨
    step T A i n = packet T (incr A i (n/2^(i+1))) (8*n+1) := by
  have hr : n/2^(i+1) = n/2^i/2 := by rw [pow_succ,Nat.div_div_eq_div_mul]
  have he : snap (i+1) n = 2*(n/2^(i+1))*2^i := by
    rw [snap,pow_succ]
    ring
  have hd : n/2^i = 2*(n/2^(i+1)) ∨ n/2^i = 2*(n/2^(i+1))+1 := by omega
  rcases hd with h|h
  · left
    rw [step,he,snap,h,sub_self]
  · right
    rw [step,he,snap,h,packet,packet,packet,← sum_sub_distrib]
    apply sum_congr rfl
    intro v _
    rw [incr,sub_mul]

theorem sample_energy {T : Finset ℕ} {D U N : ℕ} (ht : T ⊆ Icc 1 D)
    (hu : 0 < U) (hD : D^2 ≤ U) (hn : 8*N ≤ U) (z : Node → ℂ) :
    ∑ n ∈ range N, ‖packet T z (8*n+1)‖^2 ≤
      64*(U:ℝ)*∑ v ∈ nodes T, ‖z v‖^2 := by
  let f (n : ℕ) := 8*n+1
  have hi : Set.InjOn f ↑(range N) := by
    intro a _ b _ he
    unfold f at he
    omega
  have hs : (range N).image f ⊆ range U := by
    intro t ht
    obtain ⟨n,h,rfl⟩ := mem_image.mp ht
    have := mem_range.mp h
    rw [mem_range]; unfold f
    omega
  apply le_trans _ (mesh_bound ht hu hD z)
  exact (sum_image hi (f := fun t => ‖packet T z t‖^2)).symm.le.trans
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))


theorem step_energy {T : Finset ℕ} {D U N : ℕ} (ht : T ⊆ Icc 1 D)
    (hu : 0 < U) (hD : D^2 ≤ U) (hn : 8*N ≤ U) (A : ℕ → Node → ℂ) (i : ℕ) :
    ∑ n ∈ range N, ‖step T A i n‖^2 ≤
      64*(U:ℝ)*∑ v ∈ nodes T, ∑ j ∈ range N, ‖incr A i j v‖^2 := by
  apply le_trans (b := ∑ n ∈ range N, ∑ j ∈ range N, ‖packet T (incr A i j) (8*n+1)‖^2)
  · apply sum_le_sum
    intro n h
    rcases step_one T A i n with he|he
    · rw [he,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      exact sum_nonneg fun _ _ => sq_nonneg _
    · rw [he]
      exact single_le_sum (f := fun j => ‖packet T (incr A i j) (8*n+1)‖^2)
        (fun _ _ => sq_nonneg _) (mem_range.mpr (lt_of_le_of_lt (Nat.div_le_self ..) (mem_range.mp h)))
  rw [sum_comm, sum_comm (s:=nodes T),mul_sum]
  exact sum_le_sum fun j _ => sample_energy ht hu hD hn (incr A i j)

theorem maximal {T : Finset ℕ} {D U N b : ℕ} (ht : T ⊆ Icc 1 D)
    (hu : 0 < U) (hD : D^2 ≤ U) (hn : 8*N ≤ U) (hb : N ≤ 2^b)
    {A : ℕ → Node → ℂ} (ha : ∀ v, A 0 v=0) {B : ℝ}
    (he : ∀ i < b, ∑ v ∈ nodes T, ∑ j ∈ range N, ‖incr A i j v‖^2 ≤ B) :
    ∑ n ∈ range N, ‖packet T (A n) (8*n+1)‖^2 ≤
      (b:ℝ)^2 * (64*U*B) := by
  apply le_trans (b := ∑ n ∈ range N, (b:ℝ)*∑ i ∈ range b, ‖step T A i n‖^2)
  · refine sum_le_sum fun n h => ?_
    rw [← step_sum T ha ((mem_range.mp h).trans_le hb),← card_range b]
    simpa using norm_cauchy (range b) (fun i => step T A i n)
  rw [← mul_sum,sum_comm,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (b := ∑ _i ∈ range b, 64*(U:ℝ)*B)
  · exact sum_le_sum fun i h => (step_energy ht hu hD hn A i).trans
      (mul_le_mul_of_nonneg_left (he i (mem_range.mp h)) (by positivity))
  · rw [sum_const,card_range,nsmul_eq_mul]

end
end Mesh
end A262954
