import R5ch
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

variable {E : Finset (Finset ℕ)} {h : Bool} {f : ℕ → ℝ}

def mix (G E : Finset (Finset ℕ)) (r : ℕ) :=
  G ∪ Covariance.pairs E (startAt r) (bridge r)

theorem mix_value (ha : Limit false r 418 0.23 G) (hb : Limit true r 208 1.57 E)
    (f : ℕ → ℝ) :
    poly (mix G E r) f = poly G f - poly E f * ∑ p ∈ pool (startAt r) (bridge r), f p := by
  have ht : Disjoint G (Covariance.pairs E (startAt r) (bridge r)) := by
    rw [disjoint_left]
    intro d hd he
    obtain ⟨e,he,p,hp,rfl⟩ := Covariance.pairs_spec.mp he
    exact (mem_pool.mp hp).2.2.2.not_ge
      (mem_primes.mp ((ha.sizes _ hd).1 (mem_insert_self ..))).2.2
  rw [← Covariance.pairs_total hb.sizes,poly,mix,sum_union ht,poly,sub_eq_add_neg,← sum_neg_distrib]
  simp only [sign,neg_mul,neg_neg,Moments.signed]

theorem mix_ok (h : Setup Y r) (ha : Limit false r 418 0.23 G) (hb : Limit true r 208 1.57 E) :
    OK (bridge r) ((r:ℝ)^418) (mix G E r) := by
  intro d hd
  rcases mem_union.mp hd with hg|hg
  · exact ⟨(ha.sizes _ hg).1.trans (primes_mono h.end_le),(ha.sizes _ hg).2⟩
  refine ⟨Covariance.pairs_sub hb.sizes h.end_le hg,?_⟩
  obtain ⟨e,he,p,hp,rfl⟩ := Covariance.pairs_spec.mp hg
  rw [Covariance.modal (Covariance.larger (hb.sizes _ he).1 hp),Nat.cast_mul]
  have hh : (p:ℝ) ≤ (r:ℝ)^210 := by exact_mod_cast (show p ≤ r^210 from (mem_pool.mp hp).2.2.1)
  apply (mul_le_mul hh (hb.sizes _ he).2 (Nat.cast_nonneg _) (by positivity)).trans
  rw [← pow_add]

def Heavy (n r : ℕ) := 0.29 < ∑ p ∈ pool (startAt r) (bridge r), rate n p

theorem mix_rate (ha : Limit false r 418 0.23 G) (hb : Limit true r 208 1.57 E)
    (hh : ¬Heavy n r) : 0.02*volume n (startAt r) ≤ poly (mix G E r) (rate n) := by
  have hl := ha.onRate n
  have hu := hb.onRate n
  have hp := B_pos (startAt r)
  simp only [dir,if_true,Bool.false_eq_true,if_false] at hl hu
  rw [show 0.23/B (startAt r)*(volume n (startAt r)*B (startAt r)) =
    0.23*volume n (startAt r) by field_simp] at hl
  rw [show 1.57/B (startAt r)*(volume n (startAt r)*B (startAt r)) =
    1.57*volume n (startAt r) by field_simp] at hu
  rw [mix_value ha hb]
  have ht := mul_le_mul
    (show poly E (rate n) ≤ 2.57*volume n (startAt r) by linarith only [hu])
    (le_of_not_gt (show ¬0.29 < ∑ p ∈ pool (startAt r) (bridge r), rate n p from hh))
    (sum_nonneg fun p _ => Moments.rate_pos n p)
    (mul_nonneg (by norm_num) (volume_pos ..).le)
  linarith only [hl,ht,volume_pos n (startAt r)]

end
end LastPair


end A262954
