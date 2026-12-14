import R4bn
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

def hits (S : Finset ℕ) (n i : ℕ) :=
  S.filter (fun p => p ∣ Sift.residual n i)

theorem seen_binomial (S : Finset ℕ) (n i k : ℕ) :
    elementary S k (seen n i) = ((hits S n i).card.choose k:ℝ) := by
  have he : powersetCard k (hits S n i) ⊆ powersetCard k S := by
    intro d hd
    obtain ⟨hs,h⟩ := mem_powersetCard.mp hd
    exact mem_powersetCard.mpr ⟨hs.trans (filter_subset ..),h⟩
  rw [elementary,← sum_subset he]
  · have hh (d : Finset ℕ) (hd : d ∈ powersetCard k (hits S n i)) :
        w (seen n i) d = 1 :=
      prod_eq_one fun _ hp => if_pos (mem_filter.mp ((mem_powersetCard.mp hd).1 hp)).2
    rw [sum_congr rfl hh,sum_const,card_powersetCard,nsmul_eq_mul,mul_one]
  intro d hd h
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hd
  obtain ⟨p,hp,hu⟩ := not_subset.mp (show ¬d ⊆ hits S n i from fun hh =>
    h (mem_powersetCard.mpr ⟨hh,hc⟩))
  exact prod_eq_zero hp (if_neg fun h => hu (mem_filter.mpr ⟨hs hp,h⟩))

def box (n J k v : ℕ) := bucket (ground n) (slot n J k) v

def predict (n J k : ℕ) (F : ℕ → ℕ) :=
  ∏ v ∈ range (base n J), elementary (box n J k v) (F v) (rate n)

def observed (n J k i : ℕ) (F : ℕ → ℕ) :=
  ∏ v ∈ range (base n J), (hits (box n J k v) n i).card.choose (F v)

def drift (n H r J k : ℕ) (F : ℕ → ℕ) :=
  (-1:ℝ)^k * (H * predict n J k F -
    ∑ i ∈ range H, (observed n J k (r+3*i) F:ℝ))

theorem drift_eq (hf : F ∈ shapes n J k b) (H r : ℕ) :
    drift n H r J k F = (-1:ℝ)^k * ∑ d ∈ group (ground n) (slot n J k) F, err n H r d := by
  rw [drift,predict,← show ∑ d ∈ group (ground n) (slot n J k) F, w (rate n) d =
      ∏ v ∈ range (base n J), elementary (box n J k v) (F v) (rate n) from shape_prod hf _]
  simp only [err,sum_sub_distrib,← mul_sum]
  rw [sum_comm (s:=group (ground n) (slot n J k) F)]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  simp only [observed,Nat.cast_prod,shape_prod hf,sample,seen_binomial,box]


theorem shape_total (n H r J : ℕ) (c : ℕ × ℕ) :
    signedErr n H r J c = ∑ F ∈ shapes n J c.1 c.2, drift n H r J c.1 F := by
  rw [signedErr,total,← sum_fiberwise_of_maps_to
    (show ∀ d ∈ cell n J c.1 c.2, profile (slot n J c.1) d ∈ shapes n J c.1 c.2
      from fun _ hd => mem_image_of_mem _ hd),mul_sum]
  refine sum_congr rfl fun F hf => ?_
  rw [fiber_group hf,drift_eq hf]

theorem key_pos (he : c ∈ keys n J X) : 0 < c.1 := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp he
  change 0 < d.card
  by_contra! h
  have hd' := mem_filter.mp hd
  have ht := hd'.2.2
  rw [show d = ∅ from card_eq_zero.mp (by omega),bin,sum_empty,Nat.cast_zero,zero_div] at ht
  have hn : 0 ≤ Real.log X := by
    rcases Nat.eq_zero_or_pos X with rfl|hx
    · simp
    exact Real.log_nonneg (by exact_mod_cast hx)
  linarith

theorem best_shape (hh : 0 < H) (he : c ∈ keys n J X)
    (hb : 3*(H:ℝ)/32 ≤ pressure n J * signedErr n H r J c) :
    ∃ F ∈ shapes n J c.1 c.2, 3*(H:ℝ)/32 ≤
      pressure n J * (base n J:ℝ)^J * drift n H r J c.1 F := by
  rw [shape_total,mul_sum] at hb
  obtain ⟨F,hF,_,hu⟩ := largest (by positivity) (shapes_le (key_info he).1 n c.2) hb
  refine ⟨F,hF,?_⟩
  rw [Nat.cast_pow,← mul_assoc,mul_comm _ (pressure n J)] at hu
  exact hu

theorem shape_range (hx : 0 < X) (he : c ∈ keys n J X)
    (hf : F ∈ shapes n J c.1 c.2) (hd : d ∈ group (ground n) (slot n J c.1) F) :
    X < modulus d ∧ 97*modulus d ≤ 96*(8*n+1) := by
  rw [← fiber_group hf,← cell_fiber he] at hd
  exact main_range hx (mem_filter.mp (mem_filter.mp hd).1).1

def threshold (n : ℕ) := Explicit.length n / (128*bits n)

theorem threshold_fits (n : ℕ) : 128*bits n*threshold n ≤ Explicit.length n :=
  Nat.mul_div_le .. 

theorem fail_shape (hn : 1000000 < n) (hf : ¬GoalAt n) (hx : 0 < threshold n) :
    let H := Explicit.length n
    let J := order n
    ∃ r < 3+3*H, Explicit.safe n r ∧ ∃ c ∈ keys n J (threshold n),
      ∃ F ∈ shapes n J c.1 c.2, 3*(H:ℝ)/32 ≤
        pressure n J * (base n J:ℝ)^J * drift n H r J c.1 F := by
  dsimp only
  have hh : 0 < Explicit.length n := by have := Explicit.length_two hn; omega
  obtain ⟨r,hr,hs,hc⟩ := Explicit.two_lines hf (Explicit.length n)
  obtain ⟨c,he,hb⟩ := big_key hh (by omega) (Explicit.length_fits n) hr hs hc
    (order_odd n) (order_size n) hx (threshold_fits n)
  exact ⟨r,hr,hs,c,he,best_shape hh he hb⟩

end
end Moments


end A262954
