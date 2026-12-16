import Terms
import Carry
namespace A262954.Pack
open Finset
variable {D a b L U X Y Z H T n K : ℕ}

theorem shifted_sum (D a b Z H : ℕ) :
    series 10 (fun i => (i+a)^2-D) Z (Nat.log 2 Z+1) +
    series 10 (fun i => 8*(i+b)^2-D) H (Nat.log 2 H+1) =
    ∑ u : Choice Z H, (2^10)^shifted D a b u := by
  have hq : Monotone (fun i : ℕ => (i+a)^2-D) := by intro i j hij;dsimp;gcongr
  have hp : Monotone (fun i : ℕ => 8*(i+b)^2-D) := by intro i j hij;dsimp;gcongr
  rw [series_eq hq,series_eq hp,Fintype.sum_sum_type]
  exact congrArg₂ (·+·) (Fin.sum_univ_eq_sum_range (fun i => (2^10)^((i+a)^2-D)) _).symm
    (Fin.sum_univ_eq_sum_range (fun i => (2^10)^(8*(i+b)^2-D)) _).symm

theorem cut_sum (D a b X Y Z H : ℕ) : cut D a b X Y Z H =
    ∑ p : Box X Y Z H, (2^10)^place D a b p := by
  have ht : Monotone tri := by intro i j hij; unfold tri;gcongr
  have hx : Monotone fourth := by intro i j hij; unfold fourth;gcongr
  rw [cut,series_eq hx,series_eq ht,shifted_sum,
      ← Fin.sum_univ_eq_sum_range (fun i => (2^10)^fourth i),
      ← Fin.sum_univ_eq_sum_range (fun i => (2^10)^tri i)]
  rw [sum_mul,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [sum_mul,mul_sum,Fintype.sum_prod_type]
  simp only [place,pow_add,mul_assoc,mul_sum]

theorem counted (D a b U X Y Z H : ℕ) : ∃ K, U ≤ K ∧
    cut D a b X Y Z H = encode 10 K (fun i => (group D a b X Y Z H i).card) ∧
    ∑ i ∈ range K, (group D a b X Y Z H i).card = X*Y*(Z+H) := by
  let S := (univ : Finset (Box X Y Z H))
  let K := S.sup (place D a b) + 1 + U
  have hl : ∀ p ∈ S, place D a b p ∈ range K := by
    intro p hp
    have hh := le_sup (f := place D a b) hp
    rw [mem_range]
    unfold K; omega
  refine ⟨K,by unfold K;omega,?_,?_⟩
  · rw [cut_sum,encode,← sum_fiberwise_of_maps_to hl (fun p => (2^10)^place D a b p)]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_comm,← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
  · have he := sum_fiberwise_of_maps_to hl (fun _ => (1:ℕ))
    simpa [group,S,Box,Choice,mul_assoc] using he

end A262954.Pack
