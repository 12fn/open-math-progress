import R5ce
open OMA.S_oeis_a262954
namespace A262954
namespace LastPair
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate factors)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V s t L : ℕ} {S T d e : Finset ℕ}
variable {x y z u v : ℝ}
open Moments (seen)
open Rows5 (chain)
set_option exponentiation.threshold 4096

open Progressions (initial reach Can)
open Formula (Fence OK poly keep)
open Straight (w)
open Covariance (aggregate dev sign)
variable {G : Finset (Finset ℕ)} {A : ℝ} {b₀ : ℕ → ℝ}

def band (G : Finset (Finset ℕ)) (r : ℕ) :=
  {d ∈ G | r^206 < modulus d}

def Low (G : Finset (Finset ℕ)) (r n : ℕ) :=
  0.009*↑(r^209:ℕ)*volume n (lowerEnd r) ≤ aggregate (band G r) sign (r^209) n

theorem band_range (h : Setup Y r) (hg : Lower Y (lowerEnd r) G) (hd : d ∈ band G r) :
    d ⊆ primes (lowerEnd r) ∧ r^206 < modulus d ∧ modulus d ≤ (r^209)^2 := by
  obtain ⟨hd,hl⟩ := mem_filter.mp hd
  obtain ⟨ha,hb⟩ := hg.sizes _ hd
  rw [← pow_mul]
  exact ⟨ha,hl,by exact_mod_cast hb.trans h.space⟩

def stage (r n : ℕ) := clean n (lowerEnd r) (r^209)

theorem restrict (h : Setup Y r) (hg : Lower Y (lowerEnd r) G) (hw : base r ≤ n) :
    aggregate G sign (r^209) n ≤ aggregate (band G r) sign (r^209) n +
      0.001*↑(r^209:ℕ)*volume n (lowerEnd r) := by
  let T := G.filter fun d => ¬ r^206 < modulus d
  have ht : OK (lowerEnd r) ((r:ℝ)^206) T := by
    intro d hd
    obtain ⟨hd,hl⟩ := mem_filter.mp hd
    exact ⟨(hg.sizes _ hd).1,by exact_mod_cast le_of_not_gt hl⟩
  have he := (agg_small ht hw (by positivity)).trans (h.negligible n)
  apply le_trans _ (add_le_add le_rfl he)
  exact (sum_filter_add_sum_filter_not G (fun d => r^206 < modulus d)
    (fun d => sign d*dev (r^209) d n)).symm.le

theorem stage_size (h : Setup Y r) (hg : Lower Y (lowerEnd r) G) (hw : base r ≤ n)
    (hl : ¬Low G r n) : 0.01*↑(r^209:ℕ)*volume n (lowerEnd r) ≤ (stage r n).card := by
  have he := restrict h hg hw
  rw [agg_eq hg.sizes hw] at he
  have ht := mul_le_mul_of_nonneg_left (poly_rate (n:=n) hg le_rfl)
    (Nat.cast_nonneg (α:=ℝ) (r^209))
  unfold Low at hl
  unfold stage
  linarith only [he,ht,hl,poly_lower hg n (r^209)]

def Narrow (r n : ℕ) :=
  0.149*(stage r n).card ≤ ∑ p ∈ pool (lowerEnd r) (bridge r), errorAt n (lowerEnd r) (r^209) p

theorem goes_on (h : Setup Y r) (hn : ¬Narrow r n) :
    0.8*(stage r n).card ≤ ((lastSet n r).card:ℝ) := by
  rw [Narrow,sum_error] at hn
  have ht := mul_le_mul_of_nonneg_left h.budget (Nat.cast_nonneg (α:=ℝ) (stage r n).card)
  unfold stage lastSet at *
  linarith only [ht,hn,card_step h.sizes n (r^209)]

end
end LastPair


end A262954
