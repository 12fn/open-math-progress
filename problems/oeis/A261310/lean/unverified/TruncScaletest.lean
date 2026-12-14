import Concentration
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

def truncScale (b : ℕ) := X b / (2^21*softTarget (Nat.log 2 (X b)))

def truncLimit (b n w A : ℕ) :=
  let E := aboveSize b n w
  2^(((A+8)/9)*E.card)*trimProd b n w E ≤ (X b)^4*w^(events b n \ E).card

def truncBound (b n : ℕ) :=
  truncLimit b n (truncScale b) (softTarget (Nat.log 2 (X b)))

theorem trim_lower (b n w : ℕ) (E : Finset ℕ) :
    w^(events b n \ E).card ≤ trimProd b n w E := by
  unfold trimProd
  simpa only [prod_const] using prod_le_prod' (s:=events b n \ E)
    (fun i _ => Nat.le_add_right w (g i))

theorem trunc_few {A : ℕ} (hw : 0 < w) (ha : X b ^ 4 < 2^A)
    (ht : truncLimit b n w A) : (aboveSize b n w).card ≤ 8 := by
  by_contra! hh
  let E := aboveSize b n w
  have hu : A ≤ (A+8)/9*E.card := by
    apply le_trans _ (Nat.mul_le_mul_left _ (show 9 ≤ E.card from hh))
    omega
  have hp := ha.trans_le (Nat.pow_le_pow_right (by decide) hu)
  have hv := Nat.mul_lt_mul_of_pos_right hp (by positivity : 0 < w^(events b n \ E).card)
  exact hv.not_ge ((Nat.mul_le_mul_left _ (trim_lower b n w E)).trans ht)

theorem truncScale_pos (hl : 222 ≤ Nat.log 2 (X b)) : 0 < truncScale b := by
  let L := Nat.log 2 (X b)
  have hh : 4*(L+1) ≤ 2^(10+(L-222)/12) := by
    have hv := Nat.lt_two_pow_self (n:=(L-222)/12)
    rw [pow_add]
    omega
  apply Nat.div_pos _ (by unfold softTarget; positivity)
  apply (Nat.mul_le_mul_left (2^21) hh).trans
  rw [←pow_add]
  have hp : 0 < X b := by unfold X;omega
  exact (Nat.pow_le_pow_right (by decide) (show 21+(10+(L-222)/12) ≤ L by
    unfold L;omega)).trans (Nat.pow_log_le_self _ hp.ne')

namespace Cycle
variable (h : Cycle b n)
include h

theorem no_truncLimit {A : ℕ} (hc : ¬(X n).Prime) (hw : 0 < w)
    (ha : X b ^ 4 < 2^A) (hs : 2^21*A*w ≤ X b) : ¬truncLimit b n w A := by
  intro ht
  let E := aboveSize b n w
  have hh := h.eight_mass hc (trunc_few hw ha ht)
  have he : ∀ i ∈ events b n \ E, g i ≤ w := by
    intro i hi
    obtain ⟨hi,hf⟩ := mem_sdiff.mp hi
    exact le_of_not_gt (fun hg => hf (mem_filter.mpr ⟨hi,hg⟩))
  have hv : trimProd b n w E ≤ 2^A*w^(events b n \ E).card := by
    exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^(((A+8)/9)*E.card))).trans
      (ht.trans (Nat.mul_le_mul_right _ ha.le))
  have hu := trim_mass hw he hv
  change X b < 2^20*kept E b n at hh
  linarith only [hh,hu,hs]

theorem no_trunc (hc : ¬(X n).Prime) : ¬truncBound b n := by
  apply h.no_truncLimit hc (truncScale_pos (h.log_lower hc))
  · unfold softTarget
    rw [mul_comm 4,pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) _) (by decide)
  · exact Nat.mul_div_le _ _

end Cycle
end ZeroSpacing

