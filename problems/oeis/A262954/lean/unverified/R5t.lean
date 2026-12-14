import R5s
open OMA.S_oeis_a262954
namespace A262954
namespace Linear
open Finset Sift SplitSieve
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N : ℕ} {A S T d e : Finset ℕ}
variable {x y z u v w t c W : ℝ} {h : Bool}
open RedLog (pool mem_pool factors rate)
open Moments (seen)

def binary (F : ℕ → Finset ℕ) (hF : ∀ p ∈ primes p, F p ⊆ range p ∧ (F p).card ≤ 2) :
    LocalWeights where
  f p j := if j ∈ F p then 1 else 0
  nn _ _ _ _ := by split <;> norm_num
  le _ _ _ _ := by split <;> norm_num
  total p hp := by
    rw [← sum_filter,show (range p).filter (fun j => j ∈ F p) = F p from
      filter_mem_eq_inter .. |>.trans (inter_eq_right.mpr (hF p hp).1),
      sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (hF p hp).2

theorem sparse_blocks (n : ℕ) : ∀ p ∈ primes p,
    blocked n p ⊆ range p ∧ (blocked n p).card ≤ 2 :=
  fun _ hp => ⟨filter_subset ..,bad_roots (mem_primes.mp hp).1 (mem_primes.mp hp).2.1 n⟩

def roots (n : ℕ) := binary (blocked n) (sparse_blocks n)

def volume (n N : ℕ) := density (roots n) N

theorem volume_eq (n N : ℕ) :
    volume n N = ∏ p ∈ primes N, (1-rate n p) := by
  unfold volume density
  refine prod_congr rfl fun p hp => ?_
  have he : mass (roots n) p = (blocked n p).card := by
    simp only [mass,roots,binary,← sum_filter,
      show (range p).filter (fun j => j ∈ blocked n p) = blocked n p from
        filter_mem_eq_inter .. |>.trans (inter_eq_right.mpr (sparse_blocks n p (self_prime hp)).1),
      sum_const,nsmul_eq_mul,mul_one]
  change 1-mass (roots n) p/p = _
  rw [he,rate]

theorem volume_pos (n N : ℕ) : 0 < volume n N := density_pos .. 

theorem volume_lower (n N : ℕ) : 1 ≤ volume n N * B N := by
  rw [← density_norm (roots n) N,volume,mul_assoc]
  exact mul_le_of_le_one_left (mul_pos (density_pos ..) (B_pos _)).le (norm_le ..)

theorem screen (hw : (2*H)^4 ≤ n) (hi : i ∈ range H) (N : ℕ) :
    value (roots n) N (point n i) = if i ∈ clean n N H then 1 else 0 := by
  have he (p : ℕ) (hp : p ∈ primes N) :
      point n i % p ∈ blocked n p ↔ p ∣ Sift.residual n i :=
    residue_divides (mem_primes.mp hp).1 (phase_spec hw (mem_range.mp hi)).1
  split
  next h =>
    exact prod_eq_one fun p hp => by simp [roots,binary,he p hp,(clean_spec.mp h).2 p hp]
  next h =>
    rw [clean_spec] at h
    have ha : ¬∀ p ∈ primes N, ¬p ∣ Sift.residual n i :=
      fun h' => h ⟨mem_range.mp hi,h'⟩
    push Not at ha
    obtain ⟨p,hp,hd⟩ := ha
    exact prod_eq_zero hp (by simp [roots,binary,he p hp,hd])

theorem clean_count (hw : (2*H)^4 ≤ n) (N : ℕ) :
    tally (roots n) N (phase n) 2 H = (clean n N H).card := by
  have he := sum_congr rfl (fun i hi => screen hw hi N)
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (show clean n N H ⊆ range H from
    filter_subset ..),sum_const,nsmul_eq_mul,mul_one] at he
  exact he

theorem clean_volume (g₀ : Ready Y N) (hw : (2*H)^4 ≤ n)
    (ht : Real.exp (2.09*Real.log N) ≤ H) :
    0.01 * H * volume n N ≤ (clean n N H).card := by
  rw [← clean_count hw]
  exact tally_lower _ g₀ ht (fun _ => prime_odd) (by simp) (phase n)


theorem exact_sum (hw : (2*H)^4 ≤ n) (hp : p ∈ primes p) (N : ℕ) :
    ∑ i ∈ clean n N H, seen n i p =
      ∑ j ∈ blocked n p, ∑ i ∈ range H with (phase n + 2*i)%p=j,
        value (roots n) N (phase n + 2*i) := by
  rw [sum_fiberwise_eq_sum_filter,sum_filter]
  have ht : clean n N H ⊆ range H := filter_subset ..
  rw [← inter_eq_right.mpr ht,← filter_mem_eq_inter,sum_filter]
  refine sum_congr rfl fun i hi => ?_
  have he : point n i % p ∈ blocked n p ↔ p ∣ Sift.residual n i :=
    residue_divides (mem_primes.mp hp).1 (phase_spec hw (mem_range.mp hi)).1
  change _ = if point n i % p ∈ blocked n p then value (roots n) N (point n i) else 0
  simp only [he,screen hw hi,seen]
  split_ifs <;> rfl

theorem hits_upper (g₀ : Ready Y N) (hw : (2*H)^4 ≤ n) (hp : p ∈ primes p)
    (hn : N < p) (ht : Real.exp (1.007*Real.log N) ≤ (H:ℝ)/p) :
    ∑ i ∈ clean n N H, seen n i p ≤ 3.7*H*volume n N*rate n p := by
  rw [exact_sum hw hp]
  apply (sum_le_sum fun j hj => progression (roots n) g₀ hp hn ht
    (mem_range.mp ((sparse_blocks n p hp).1 hj)) (phase n)).trans
  rw [sum_const,nsmul_eq_mul,volume,rate]
  exact le_of_eq (by ring)

theorem hits_ratio (g₀ : Ready Y N) (hw : (2*H)^4 ≤ n) (hp : p ∈ primes p)
    (hn : N < p) (ht : Real.exp (1.007*Real.log N) ≤ (H:ℝ)/p)
    (hh : Real.exp (2.09*Real.log N) ≤ H) :
    ∑ i ∈ clean n N H, seen n i p ≤ 370*(clean n N H).card*rate n p := by
  apply (hits_upper g₀ hw hp hn ht).trans
  apply mul_le_mul_of_nonneg_right _ (Moments.rate_pos ..)
  linarith only [clean_volume g₀ hw hh]

end
end Linear



end A262954
