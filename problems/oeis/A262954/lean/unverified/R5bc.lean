import R5bb
open OMA.S_oeis_a262954
namespace A262954
namespace Covariance
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V s P₀ : ℕ} {S T d e : Finset ℕ}
variable {x y z u v t c W A η : ℝ} {h : Bool} {f : ℕ → ℝ}
open Moments (seen signed rate_pos)
open Straight (w)
variable {C E : Finset (Finset ℕ)} {wt : Finset ℕ → ℝ}
open Progressions (select Fair unit_fair)
open RootMoment (points points_pos bias bias_eq zero_prog count_root)
open Shield (weight weight_nonneg weight_total weight_zero weighted_major)
variable {F : ℕ → ℕ → ℝ}

theorem coprime (hp : p ∈ primes N) (hd : d ⊆ primes N) (he : p ∉ d) :
    p.Coprime (modulus d) := Nat.Coprime.prod_right fun q hq =>
  (Nat.coprime_primes (mem_primes.mp hp).1 (mem_primes.mp (hd hq)).1).mpr
    (fun h => he (h.symm ▸ hq))

theorem coprime_eight (hp : p ∈ primes N) : p.Coprime 8 := by
  simpa using (prime_odd hp).pow_right 3

theorem modal (he : p ∉ d) : modulus (insert p d) = p*modulus d := prod_insert he

theorem Kernel.mean (hk : Kernel N F) (hd : d ⊆ primes N) (hu : 8*modulus d ≤ U) :
    (modulus d:ℝ)*avg U (fun n => w (F n) d) = size U := by
  induction d using Finset.induction_on with
  | empty =>
    have hh : 0 < U := by simp [modulus] at hu; omega
    simp only [modulus,w,prod_empty,Nat.cast_one,one_mul,avg_const hh]
    ring
  | @insert p d he ih =>
    obtain ⟨hp,hd⟩ := insert_subset_iff.mp hd
    have hc := Nat.coprime_mul_iff_right.mpr ⟨coprime_eight hp,coprime hp hd he⟩
    have hf := hk.per (insert_subset hp hd)
    have ha : 8*modulus (insert p d) = 8*modulus d*p := by rw [modal he]; ring
    rw [ha] at hu hf
    have hq := (mem_primes.mp hp).1.pos
    have hv := merge (by have := mod_pos hd; positivity) hq hu hf (hk.per hd)
      (hk.drop hd hp he dvd_rfl hc)
    rw [modal he,Nat.cast_mul,mul_comm (p:ℝ),mul_assoc,hv]
    exact ih hd ((Nat.le_mul_of_pos_right _ hq).trans hu)

theorem dev_first (hd : d ⊆ primes N) (hu : 8*modulus d ≤ U) (H : ℕ) :
    (modulus d:ℝ) * avg U (fun n => |dev H d n|) ≤ 2*(H:ℝ)*size U := by
  have hl (n : ℕ) : |dev H d n| ≤
      (∑ i ∈ range H, w (hit n i) d) - (-(H:ℝ))*w (rate n) d := by
    have hp : 0 ≤ ∑ i ∈ range H, w (hit n i) d :=
      sum_nonneg fun i _ => prod_nonneg fun p _ => hit_nn n i p
    have hq : 0 ≤ w (rate n) d := prod_nonneg fun p _ => rate_pos n p
    rw [dev,neg_mul,sub_neg_eq_add]
    simpa only [abs_of_nonneg hp,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hq)] using
      abs_sub (∑ i ∈ range H, w (hit n i) d) (H*w (rate n) d)
  apply (mul_le_mul_of_nonneg_left (avg_le hl U) (Nat.cast_nonneg (modulus d))).trans
  rw [avg_sub,avg_mul,avg_sum U (range H) (fun i n => w (hit n i) d),mul_sub,mul_sum,
    mul_left_comm (modulus d:ℝ) (-(H:ℝ)),(rate_kernel N).mean hd hu]
  have he (i : ℕ) : (modulus d:ℝ)*avg U (fun n => w (hit n i) d) = size U :=
    (hit_kernel N i).mean hd hu
  simp only [he,sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

end
end Covariance


end A262954
