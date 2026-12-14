import R5bf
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
open Formula (OK Chosen gap poly)
variable {J : ℕ}

def join (a : Finset ℕ × ℕ) := insert a.2 a.1

def pairs (C : Finset (Finset ℕ)) (N U : ℕ) := (C ×ˢ pool N U).image join

def sign (d : Finset ℕ) := -(-1:ℝ)^d.card

theorem sign_le (d : Finset ℕ) : |sign d| ≤ 1 := by simp [sign]

theorem sign_insert (hp : p ∉ d) : sign (insert p d) = (-1:ℝ)^d.card := by
  rw [sign,card_insert_of_notMem hp,pow_succ,mul_neg_one,neg_neg]

theorem larger (hd : d ⊆ primes N) (hp : p ∈ pool N U) : p ∉ d :=
  fun h => (mem_pool.mp hp).2.2.2.not_ge (mem_primes.mp (hd h)).2.2

theorem join_inj (hc : OK N A C) :
    Set.InjOn join (↑(C ×ˢ pool N U) : Set (Finset ℕ × ℕ)) := by
  rintro ⟨d,p⟩ hd ⟨e,q⟩ he hh
  obtain ⟨hd,hp⟩ := mem_product.mp hd
  obtain ⟨he,hq⟩ := mem_product.mp he
  change insert p d = insert q e at hh
  have ht : p ∈ insert q e := hh ▸ mem_insert_self p d
  obtain rfl := (mem_insert.mp ht).resolve_right (larger (hc _ he).1 hp)
  have hi := congrArg (fun t : Finset ℕ => t.erase p) hh
  simp only [erase_insert (larger (hc _ hd).1 hp),erase_insert (larger (hc _ he).1 hp)] at hi
  rw [hi]

theorem pairs_spec : e ∈ pairs C N U ↔ ∃ d ∈ C, ∃ p ∈ pool N U, insert p d = e := by
  simp only [pairs,mem_image,Prod.exists,mem_product,join]
  aesop

theorem pairs_sub (hc : OK N A C) (hu : N ≤ U) (he : e ∈ pairs C N U) :
    e ⊆ primes U := by
  obtain ⟨d,hd,p,hp,rfl⟩ := pairs_spec.mp he
  obtain ⟨ha,hb,hc',_⟩ := mem_pool.mp hp
  exact insert_subset (mem_primes.mpr ⟨ha,hb,hc'⟩) ((hc _ hd).1.trans (primes_mono hu))

theorem insert_prod (hp : p ∉ d) (f : ℕ → ℝ) :
    sign (insert p d) * w f (insert p d) = signed f d * f p := by
  rw [sign_insert hp,w,prod_insert hp,signed,w]
  ring

theorem pairs_total (hc : OK N A C) (f : ℕ → ℝ) (U : ℕ) :
    ∑ d ∈ pairs C N U, sign d*w f d = poly C f * ∑ p ∈ pool N U, f p := by
  rw [pairs,sum_image (join_inj hc),sum_product,poly,sum_mul]
  refine sum_congr rfl fun d hd => ?_
  rw [mul_sum]
  exact sum_congr rfl fun p hp => insert_prod (larger (hc _ hd).1 hp) f

theorem gap_eq (hc : OK N A C) (hw : (2*H)^4 ≤ n) (hu : N ≤ U) :
    gap C n H N U = aggregate (pairs C N U) sign H n := by
  have he (d : Finset ℕ) (hd : d ∈ pairs C N U) : dev H d n =
      (∑ i ∈ range H, w (seen n i) d) - (H:ℝ)*w (rate n) d := by
    rw [dev_eq hw (pairs_sub hc hu hd)]
    simp only [Formula.err,Formula.residue,one_mul]
  rw [aggregate,sum_congr rfl (fun d hd => congrArg (sign d * ·) (he d hd))]
  simp only [mul_sub,mul_sum,sum_sub_distrib]
  rw [sum_comm (s:=pairs C N U)]
  simp only [mul_left_comm (sign _) (H:ℝ),← mul_sum,pairs_total hc,Formula.gap,Formula.total,uses,mul_assoc]

end
end Covariance


end A262954
