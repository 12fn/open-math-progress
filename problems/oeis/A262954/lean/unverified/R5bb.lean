import R5ba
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

def Kernel (N : ℕ) (F : ℕ → ℕ → ℝ) := ∀ p ∈ primes N,
  periodic (8*p) (fun n => F n p) ∧ ∀ s, 8 ∣ s → p.Coprime s →
    ∀ a, ∑ j ∈ range p, F (a+s*j) p = 1

theorem phase_agree (he : a ≡ b [MOD 8]) : phase a = phase b := by
  unfold phase
  rw [show a%8 = b%8 from he]

theorem hit_kernel (N i : ℕ) : Kernel N (fun n => hit n i) := by
  intro p hp
  constructor
  · intro a b he
    have hx : point a i = point b i := by rw [point,point,phase_agree (he.of_dvd (dvd_mul_right ..))]
    have hq := ((he.of_dvd (dvd_mul_left p 8)).mul_left 8).add_right 1
    have ht : blocked a p = blocked b p := by
      ext j
      simp only [blocked,mem_filter]
      exact and_congr_right fun _ => ⟨fun h => h.trans hq,fun h => h.trans hq.symm⟩
    simp only [hit,hx,ht]
  intro s hs hc a
  have hx (j : ℕ) : point (a+s*j) i = point a i := by
    have hu : a+s*j ≡ a [MOD s] := by rw [Nat.ModEq,Nat.add_mul_mod_self_left]
    rw [point,point,phase_agree (hu.of_dvd hs)]
  have hr : point a i % p ∈ range p := mem_range.mpr
    (Nat.mod_lt _ (mem_primes.mp hp).1.pos)
  simp only [hit,hx,blocked,mem_filter,hr,true_and]
  exact count_root hp hc a _

theorem rate_kernel (N : ℕ) : Kernel N rate := by
  intro p hp
  constructor
  · intro a b he
    have ht := RootMoment.bias_congr (he.of_dvd (dvd_mul_left p 8))
    rw [bias_eq,bias_eq] at ht
    exact sub_left_injective ht
  intro s _ hc a
  have he := zero_prog hp hc a
  simp only [bias_eq,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sub_eq_zero] at he
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast (mem_primes.mp hp).1.pos
  exact he.trans (mul_div_cancel₀ _ hp₀.ne')

variable {F : ℕ → ℕ → ℝ}

theorem Kernel.per (hk : Kernel N F) (hd : d ⊆ primes N) :
    periodic (8*modulus d) (fun n => w (F n) d) := by
  intro a b he
  exact prod_congr rfl fun p hp => (hk p (hd hp)).1
    (he.of_dvd (Nat.mul_dvd_mul_left _ (dvd_prod_of_mem _ hp)))

theorem Kernel.drop (hk : Kernel N F) (hd : d ⊆ primes N) (hp : p ∈ primes N)
    (he : p ∉ d) (hs : 8*modulus d ∣ s) (hc : p.Coprime s) (a : ℕ) :
    ∑ j ∈ range p, w (F (a+s*j)) (insert p d) = w (F a) d := by
  have ht (j : ℕ) := ((hk.per hd).up hs).step a j
  simp only [show ∀ n, w (F n) (insert p d) = F n p * w (F n) d from
    fun n => prod_insert he,ht,← sum_mul,(hk p hp).2 s ((dvd_mul_right ..).trans hs) hc,one_mul]

theorem dev_per (hd : d ⊆ primes N) (H : ℕ) : periodic (8*modulus d) (dev H d) := by
  intro a b he
  rw [dev,dev]
  exact congrArg₂ (· - ·) (sum_congr rfl fun i _ => (hit_kernel N i).per hd he)
    (congrArg ((H:ℝ)*·) (rate_kernel N |>.per hd <| he))

theorem dev_drop (hd : d ⊆ primes N) (hp : p ∈ primes N) (he : p ∉ d)
    (hs : 8*modulus d ∣ s) (hc : p.Coprime s) (H a : ℕ) :
    ∑ j ∈ range p, dev H (insert p d) (a+s*j) = dev H d a := by
  simp only [dev,sum_sub_distrib,← mul_sum]
  rw [sum_comm,(rate_kernel N).drop hd hp he hs hc]
  exact congrArg (· - _) (sum_congr rfl fun i _ => (hit_kernel N i).drop hd hp he hs hc a)

end
end Covariance


end A262954
