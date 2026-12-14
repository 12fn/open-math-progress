import R4bo
open OMA.S_oeis_a262954
namespace A262954
namespace Moments
open Finset Sift
open SplitSieve hiding scale
open Straight hiding pool scale
open RedLog (pool mem_pool pool_sub scale factors rate negRate mu)
open A262954.Uniform (roots roots_ok)
open scoped Classical
noncomputable section
variable {n i p q j k K J r H M X Y b W N : ℕ} {S T d e : Finset ℕ} {t u : ℝ}
variable {c : ℕ × ℕ} {F G : ℕ → ℕ} {a : Input} {U : ℕ → ℕ}
variable {V : Finset ℕ} {v l : ℕ}

def start (n : ℕ) := max 1 (threshold n)

theorem start_pos (n : ℕ) : 0 < start n := le_max_left 1 (threshold n) 

theorem err_empty (n H r : ℕ) : err n H r ∅ = 0 := by simp [err,w]

theorem tiny_level (hd : d ∈ level n 2) : d = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hs,hl⟩ := level_mem.mp hd
  have hv := (mem_pool.mp (hs hp)).2.2.2
  have he := Nat.le_of_dvd (mod_val (ground_ps hs)) (dvd_prod_of_mem (fun x => x) hp)
  change p ≤ modulus d at he
  omega

theorem first_gap (n H r J : ℕ) :
    ∑ d ∈ main n J 1, summand n H r J d =
      ∑ d ∈ middle n J, summand n H r J d := by
  apply sum_subset (main_sub ..)
  intro d hd he
  have ht : d ∈ level n (2*1) := low_level (by decide) n J (mem_sdiff.mpr ⟨hd,he⟩)
  rw [summand,tiny_level ht,err_empty,mul_zero]

theorem start_bound (hn : 1000000 < n) (hr : r < 3+3*Explicit.length n)
    (hs : Explicit.safe n r) (hc : Explicit.clear n (Explicit.length n) r) :
    3*(Explicit.length n:ℝ)/32 ≤
      ∑ d ∈ main n (order n) (start n), summand n (Explicit.length n) r (order n) d := by
  have hp : 0 < n := by omega
  rcases le_total 1 (threshold n) with h|h
  · rw [start,max_eq_right h]
    exact main_bound hp (Explicit.length_fits n) hr hs hc (order_odd n) (order_size n)
      h (threshold_fits n)
  rw [start,max_eq_left h,first_gap]
  exact (by linarith only [Nat.cast_nonneg (α:=ℝ) (Explicit.length n),
    gap_lower hp (Explicit.length_fits n) hr hs hc (order_odd n) (order_size n)])


def misses (n r : ℕ) := r < 3+3*Explicit.length n ∧ Explicit.safe n r ∧
  Explicit.clear n (Explicit.length n) r

def interval (n : ℕ) := keys n (order n) (start n)

theorem all_key (hn : 1000000 < n) (hm : misses n r) :
    ∃ c ∈ interval n, 3*(Explicit.length n:ℝ)/32 ≤
      pressure n (order n) * signedErr n (Explicit.length n) r (order n) c := by
  have hh := Explicit.length_two hn
  have he := start_bound hn hm.1 hm.2.1 hm.2.2
  rw [grouped] at he
  have hp : 0 < Explicit.length n := by omega
  obtain ⟨c,hc,hp',hu⟩ := largest (by positivity) (key_count n (order n) (start n)) he
  unfold interval
  generalize order n = J at *
  have ha : weight n J c.1 c.2 * total n (Explicit.length n) r J c =
      cap n J c.2 * signedErr n (Explicit.length n) r J c :=
    by rw [weight,signedErr,mul_comm _ (cap ..),mul_assoc]
  rw [ha] at hp' hu
  have ht := pos_of_mul_pos_right hp' (cap_bounds ..).1
  refine ⟨c,hc,hu.trans ?_⟩
  rw [pressure,Nat.cast_mul,mul_assoc _ (bits n : ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (cap_bounds ..).2 ht.le)
    (by positivity)

def cost (n : ℕ) := pressure n (order n) * (base n (order n):ℝ)^(order n)

theorem miss_shape (hn : 1000000 < n) (hm : misses n r) :
    ∃ c ∈ interval n, ∃ F ∈ shapes n (order n) c.1 c.2,
      3*(Explicit.length n:ℝ)/32 ≤
        cost n * drift n (Explicit.length n) r (order n) c.1 F := by
  obtain ⟨c,hc,hb⟩ := all_key hn hm
  exact ⟨c,hc,best_shape (by have := Explicit.length_two hn; omega) hc hb⟩

theorem obstruction (hn : 1000000 < n) (hf : ¬GoalAt n) :
    ∃ r < 3+3*Explicit.length n, Explicit.safe n r ∧
      ∃ c ∈ interval n, ∃ F ∈ shapes n (order n) c.1 c.2,
        3*(Explicit.length n:ℝ)/32 ≤
          cost n * drift n (Explicit.length n) r (order n) c.1 F := by
  obtain ⟨r,hr,hs,hc⟩ := Explicit.two_lines hf (Explicit.length n)
  exact ⟨r,hr,hs,miss_shape hn ⟨hr,hs,hc⟩⟩

theorem interval_info (hc : c ∈ interval n) (hf : F ∈ shapes n (order n) c.1 c.2) :
    c.1 ∈ Icc 1 (order n) ∧
    (∑ v ∈ range (base n (order n)), F v) = c.1 ∧
    (∀ d ∈ group (ground n) (slot n (order n) c.1) F,
      start n < modulus d ∧ 97*modulus d ≤ 96*(8*n+1)) := by
  refine ⟨mem_Icc.mpr ⟨key_pos hc,(key_info hc).1⟩,?_,
    fun _ hd => shape_range (start_pos n) hc hf hd⟩
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hf
  obtain ⟨hs,hk⟩ := mem_filter.mp (mem_filter.mp hd).1
  exact (profile_card (slot_lt (mem_powerset.mp hs) _ _)).trans hk

end
end Moments


end A262954
