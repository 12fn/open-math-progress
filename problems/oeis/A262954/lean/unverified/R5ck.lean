import R5cj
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

def Rich (n r : ℕ) :=
  0.01*↑(r^209:ℕ)*volume n (startAt r) ≤ (lastSet n r).card ∧
  (lastSet n r).card ≤ count n r + 1 ∧
  ∃ T ⊆ lastSet n r, (lastSet n r).card ≤ T.card + 1 ∧
    ∀ i ∈ T, Pair n i (bridge r)

def Shape (G : Finset (Finset ℕ)) (r : ℕ) :=
  ∀ d ∈ G, d ⊆ primes (bridge r) ∧ r^206 < modulus d ∧ modulus d ≤ (r^209)^2 ∧
    (d.filter (fun p => startAt r < p)).card ≤ 1

theorem shape (h : Setup Y r) (ha : Limit false r 418 0.23 G)
    (hb : Limit true r 208 1.57 E) : Shape (band (mix G E r) r) r := by
  intro d hd
  obtain ⟨hd,hl⟩ := mem_filter.mp hd
  obtain ⟨ht,hu⟩ := mix_ok h ha hb d hd
  refine ⟨ht,hl,by rw [← pow_mul]; exact_mod_cast hu,?_⟩
  have he (S : Finset ℕ) (hs : S ⊆ primes (startAt r)) :
      (S.filter (fun p => startAt r < p)) = ∅ :=
    filter_eq_empty_iff.mpr fun _ hp => not_lt.mpr (mem_primes.mp (hs hp)).2.2
  rcases mem_union.mp hd with hd|hd
  · rw [he d (ha.sizes _ hd).1,card_empty]; decide
  obtain ⟨e,he',p,hp,rfl⟩ := Covariance.pairs_spec.mp hd
  rw [filter_insert,he e (hb.sizes _ he').1,if_pos (mem_pool.mp hp).2.2.2]
  simp

theorem decisive (h : Setup Y r) (ha : Limit false r 418 0.23 G)
    (hb : Limit true r 208 1.57 E) (hm : Located Z r n) (hf : ¬GoalAt n)
    (hh : ¬Heavy n r) : Shortfall (band (mix G E r) r) r n ∨ Rich n r := by
  apply or_iff_not_imp_left.mpr
  intro hl
  have ht : ((lastSet n r).card:ℝ) - 1 ≤
      total n (bridge r) (r^209) (RootMoment.poolHalf n (bridge r)) :=
    RootMoment.half_lower hm.fits hf _
  obtain ⟨T,hT,h₁,h₂⟩ := misses_subset (lastSet n r) hf
  refine ⟨residual_size h ha hb hm.fits hh hl,?_,T,hT,h₁,fun i hi =>
    pair_of_miss hm.fits (hT hi) (fourth hm) (h₂ i hi)⟩
  rw [count_eq hm,sub_le_iff_le_add] at ht
  exact_mod_cast ht

theorem sharp :
    ∃ k, ∀ r ≥ k, ∃ G, Shape G r ∧
    ∀ n, base r ≤ n → n < base (r+1) → ¬GoalAt n →
      Heavy n r ∨ Shortfall G r n ∨ Rich n r := by
  obtain ⟨Y,a,hY⟩ := setup_exists
  obtain ⟨Z,b,hZ⟩ := Linear.eventual
  refine ⟨a+b+2^843,fun r hr => ?_⟩
  have h := hY.mono (show a ≤ r by omega)
  obtain ⟨⟨G,hg⟩,⟨E,he⟩⟩ := h.both
  refine ⟨_,shape h hg he,fun n hl hu hf => ?_⟩
  have hm : Located Z r n := ⟨hZ _ ((by omega : b ≤ r).trans
    (Nat.le_self_pow (by decide : 100 ≠ 0) r)),by omega,hl,hu⟩
  exact or_iff_not_imp_left.mpr (decisive h hg he hm hf)

end
end LastPair


end A262954
