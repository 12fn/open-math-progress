import R5az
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

def periodic (m : ℕ) (f : ℕ → ℝ) := ∀ ⦃a b⦄, a ≡ b [MOD m] → f a = f b

def avg (U : ℕ) (f : ℕ → ℝ) :=
  ∑ n ∈ range (points U), weight (points U) U.factorial n * f n

def size (U : ℕ) := (points U:ℝ)*U.factorial

theorem size_pos (hu : 0 < U) : 0 < size U := by
  have := points_pos hu; have := Nat.factorial_pos U
  unfold size
  positivity

theorem avg_const (hu : 0 < U) (x : ℝ) : avg U (fun _ => x) = size U*x := by
  have hh : U.factorial ≤ points U :=
    Nat.le_mul_of_pos_left _ (by positivity)
  rw [avg,← sum_mul,weight_total (points_pos hu) hh,size]

theorem avg_sub (U : ℕ) (f g : ℕ → ℝ) :
    avg U (fun n => f n - g n) = avg U f - avg U g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_mul (U : ℕ) (x : ℝ) (f : ℕ → ℝ) :
    avg U (fun n => x * f n) = x * avg U f := by
  simp only [avg,mul_sum,mul_left_comm x]

theorem avg_sum {ι : Type} (U : ℕ) (s : Finset ι) (f : ι → ℕ → ℝ) :
    avg U (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, avg U (f i) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

theorem avg_abs (U : ℕ) (f : ℕ → ℝ) : |avg U f| ≤ avg U (fun n => |f n|) := by
  apply (abs_sum_le_sum_abs ..).trans
  simp only [avg,abs_mul,abs_of_nonneg (weight_nonneg ..)]
  exact le_rfl

theorem avg_le {g : ℕ → ℝ} (h : ∀ n, f n ≤ g n) (U : ℕ) : avg U f ≤ avg U g :=
  sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (h n) (weight_nonneg ..)

theorem periodic.up (hf : periodic m f) (hd : m ∣ s) : periodic s f :=
  fun _ _ he => hf (he.of_dvd hd)

theorem periodic.step (hf : periodic m f) (a j : ℕ) : f (a+m*j) = f a :=
  hf (by rw [Nat.ModEq,Nat.add_mul_mod_self_left])

theorem periodic.mul {g : ℕ → ℝ} (hf : periodic m f) (hg : periodic m g) :
    periodic m (fun n => f n*g n) :=
  fun _ _ h => congrArg₂ (· * ·) (hf h) (hg h)

theorem avg_zero (hm : 0 < m) (hl : m ≤ U) (hf : periodic m f)
    (hz : ∑ i ∈ range m, f i = 0) : avg U f = 0 :=
  weight_zero hm ((Nat.dvd_factorial hm hl).trans (dvd_mul_left ..))
    (Nat.mul_le_mul_right U.factorial (by omega : m ≤ 16*U))
    (points_pos (hm.trans_le hl)) _ (fun _ _ h => hf h) hz

theorem merge {g : ℕ → ℝ} (hs : 0 < s) (hp : 0 < p) (hl : s*p ≤ U)
    (hf : periodic (s*p) f) (hg : periodic s g)
    (he : ∀ a, ∑ j ∈ range p, f (a+s*j) = g a) :
    (p:ℝ)*avg U f = avg U g := by
  rw [← avg_mul,← sub_eq_zero,← avg_sub]
  apply avg_zero (mul_pos hs hp) hl
  · exact fun i j h => by rw [hf h,(hg.up (dvd_mul_right s p)) h]
  rw [Moment.rect]
  apply sum_eq_zero
  intro a _
  simp only [hg.step,sum_sub_distrib,← mul_sum,he,sum_const,card_range,nsmul_eq_mul,sub_self]

end
end Covariance


end A262954
