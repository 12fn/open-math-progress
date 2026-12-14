import Local10
namespace A239428.Sift
open OMA.S_oeis_a239428 A239428.Residues
open Nat hiding log
open Finset Filter
open Real (log)
open scoped Classical

theorem inverse_square {L Y : ℕ} (hl : 1 ≤ L) (hy : L ≤ Y) :
    (∑ p ∈ primes L Y, 1/(p:ℝ)^2) ≤ (1:ℝ)/L := by
  have hs : primes L Y ⊆ Ico (L+1) (Y+1) := by
    rw [Ico_add_one_add_one_eq_Ioc]
    exact fun p h => mem_Ioc.mpr (prime_info.mp h).2
  let f := fun i : ℕ => -(1/((i:ℝ)-1))
  calc
    _ ≤ ∑ p ∈ Ico (L+1) (Y+1), 1/(p:ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ ≤ ∑ p ∈ Ico (L+1) (Y+1), (f (p+1)-f p) := by
      apply sum_le_sum
      intro p hp
      have h₁ : (1:ℝ) < p := by
        exact_mod_cast (show 1 < p by have := (mem_Ico.mp hp).1;omega)
      have h₂ : 0 < (p:ℝ)-1 := by linarith
      simp only [f,Nat.cast_add_one,add_sub_cancel_right]
      field_simp
      linarith
    _ ≤ _ := by
      rw [sum_Ico_sub f (by omega)]
      simp only [f,Nat.cast_add_one,add_sub_cancel_right]
      linarith only [show (0:ℝ) ≤ 1/Y by positivity]

noncomputable def loss (R : ℕ → Finset ℕ) (L Y n : ℕ) :=
  ∑ p ∈ primes L Y, if n%p ∈ collide R p then 4/(p:ℝ) else 0

theorem loss_nonneg (R : ℕ → Finset ℕ) (L Y n : ℕ) :
    0 ≤ loss R L Y n := by
  apply sum_nonneg
  intro p _
  split <;> positivity

theorem avg_loss {Y K L N : ℕ} {A : Finset ℕ} {R : ℕ → Finset ℕ}
    (hk : 8 ≤ K) (hl : K ≤ L) (hy : L ≤ Y) (hn : Y^80 ≤ N)
    (ha : A ⊆ range (3*N))
    (hs : ∀ q ∈ primes K Y, (support A q).card+2 ≤ q)
    (hr : ∀ p ∈ primes K Y, Avoid A R p) (x : ℕ) :
    (∑ y ∈ A, loss R L Y (x+y)) * (factor K*log Y^2) ≤ 512*(N:ℝ)/L := by
  unfold loss
  rw [sum_comm, sum_mul]
  calc
    _ ≤ ∑ p ∈ primes L Y, 512*(N:ℝ)*(1/(p:ℝ)^2) := by
      apply sum_le_sum
      intro p hp
      have hp' : p ∈ primes K Y := prime_info.mpr
        ⟨(prime_info.mp hp).1,hl.trans_lt (prime_info.mp hp).2.1,(prime_info.mp hp).2.2⟩
      have h := collision_count hk (hl.trans hy) hn hp' ha hs (hr p hp') x
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      refine le_trans (b := (128*(N:ℝ)/p)*(4/(p:ℝ))) ?_ ?_
      · rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right h (by positivity)
      · exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum,div_eq_mul_one_div (512*(N:ℝ))]
      exact mul_le_mul_of_nonneg_left (inverse_square (by omega) hy) (by positivity)

theorem at_least_half {Y K L N : ℕ} {A : Finset ℕ} {R : ℕ → Finset ℕ} {c : ℝ}
    (hk : 8 ≤ K) (hl : K ≤ L) (hy : L ≤ Y) (hn : Y^80 ≤ N)
    (ha : A ⊆ range (3*N))
    (hs : ∀ q ∈ primes K Y, (support A q).card+2 ≤ q)
    (hr : ∀ p ∈ primes K Y, Avoid A R p)
    (hc : c*N ≤ A.card*log Y^2) (hL : 2048 ≤ L * (c*factor K)) (x : ℕ) :
    A.card ≤ 2 * (A.filter (fun y => loss R L Y (x+y) ≤ 1/2)).card := by
  have h₀ : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have h₁ : 0 < log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hf := factor_pos K
  have hh := avg_loss hk hl hy hn ha hs hr x
  have hu : (∑ y ∈ A, loss R L Y (x+y)) ≤ A.card/4 := by
    apply le_of_mul_le_mul_right _ (show 0 < factor K * log Y ^ 2 by positivity)
    apply hh.trans
    rw [div_le_iff₀ h₀]
    linarith only [mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α := ℝ) N),
      mul_le_mul_of_nonneg_right hc (mul_nonneg h₀.le hf.le)]
  have hsum : ((A.card:ℝ) -
      (A.filter (fun y => loss R L Y (x+y) ≤ 1/2)).card) ≤ 2*∑ y ∈ A, loss R L Y (x+y) := by
    rw [← sum_boole,← show (∑ _x ∈ A, (1:ℝ)) = A.card by simp,
      ← sum_sub_distrib,mul_sum]
    apply sum_le_sum
    intro y _
    have := loss_nonneg R L Y (x+y)
    split <;> linarith
  exact_mod_cast (show (A.card:ℝ) ≤ 2 *
    (A.filter (fun y => loss R L Y (x+y) ≤ 1/2)).card by linarith)

theorem fiber_bound {Y K L N : ℕ} {A : Finset ℕ} {R : ℕ → Finset ℕ} {n : ℕ}
    (hk : 8 ≤ K) (hl : K ≤ L) (hy : L ≤ Y) (hn : Y^80 ≤ N)
    (ha : A ⊆ range (3*N)) (hr : ∀ p ∈ primes K Y, Avoid A R p)
    (hg : loss R L Y n ≤ 1/2) :
    (lefts A n).card * ((factor L)^2 * log Y ^ 4) ≤ 24*(N:ℝ) := by
  let P := (primes L Y).filter fun p => n%p ∉ collide R p
  have he : primes L Y \ P = (primes L Y).filter (fun p => n%p ∈ collide R p) := by
    ext p
    simp [P]
    tauto
  have hb : (∑ p ∈ primes L Y \ P, 4/(p:ℝ)) ≤ 1/2 := by
    rw [he,sum_filter]
    exact hg
  have ht : ∀ p ∈ P, (support (lefts A n) p).card + 4 ≤ p := by
    intro p hp
    obtain ⟨hp,hc⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂,h₃⟩ := prime_info.mp hp
    exact four_roots h₁.pos (hr p (prime_info.mpr ⟨h₁,by omega,h₃⟩)) hc
  have hh := sieve4 (hk.trans hl) hy (show P ⊆ primes L Y from filter_subset ..) hb
    (by omega : Y^80 ≤ 3*N) ((filter_subset _ _).trans ha) ht
  push_cast at hh
  unfold lefts
  linarith
end A239428.Sift
