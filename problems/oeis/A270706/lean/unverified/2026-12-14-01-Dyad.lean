import Damped
namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

def basket (B J : ℕ) := small J \ small B

lemma reciprocal_aux {z : ℕ} (hz : 7 ≤ z) {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ z ≤ p) (k : ℕ) (hu : ∀ p ∈ s, p ≤ z^(2^k)) :
    (∑ p ∈ s, (1:ℝ)/p) - (∑ p ∈ s, log p/p) / log (↑(z^(2^k):ℕ):ℝ) ≤
      (k:ℝ)*(8/5) := by
  have aux (k : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s,p.Prime ∧ z ≤ p)
      (hu : ∀ p ∈ s, p ≤ z^(2^k)) :
      (∑ p ∈ s, log p/p) / log (↑(z^(2^k):ℕ):ℝ) ≤ 8/5 := by
    have h1 : 7 ≤ z^(2^k) := hz.trans (Nat.le_self_pow (by positivity) _)
    have hw : Window (z^(2^k)) s :=
      ⟨h1,fun p hp => ⟨(hs p hp).1,hz.trans (hs p hp).2,hu p hp⟩⟩
    rw [div_le_iff₀ (by linarith [log_large h1])]
    have := (size_bound hw).2
    unfold sizeW at this
    linarith
  have inc (b : ℕ) (hb : 7 ≤ b) (s : Finset ℕ) (h : ∀ p ∈ s,b ≤ p) :
      (∑ p ∈ s,(1:ℝ)/p) ≤ (∑ p ∈ s,log p/p)/log b := by
    rw [le_div_iff₀ (by linarith [log_large hb]),sum_mul]
    refine sum_le_sum fun p hp => ?_
    rw [div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by exact_mod_cast h p hp))
      (by positivity)
  induction k generalizing s with
  | zero =>
    have h := aux 0 s hs hu
    have h' := inc z hz s (fun p hp => (hs p hp).2)
    norm_num at h h' ⊢
    linarith
  | succ k ih =>
    let b := z^(2^k)
    let u := s.filter (· ≤ b)
    let v := s.filter (fun p => ¬ p ≤ b)
    have h := ih (s:=u) (fun p hp => hs p (mem_filter.mp hp).1) (fun _ hp => (mem_filter.mp hp).2)
    have h' := inc b (hz.trans (Nat.le_self_pow (by positivity) _)) v
      (fun p hp => (lt_of_not_ge (mem_filter.mp hp).2).le)
    have he (f : ℕ → ℝ) : (∑ p ∈ u,f p) + (∑ p ∈ v,f p) = ∑ p ∈ s,f p :=
      sum_filter_add_sum_filter_not ..
    have hb : log (↑(z^(2^(k+1)):ℕ):ℝ) = 2*log (b:ℝ) := by
      rw [pow_succ 2, pow_mul,Nat.cast_pow,Real.log_pow]
      simp [b]
    have h1 := aux (k+1) s hs hu
    change (∑ p ∈ u,(1:ℝ)/p) - (∑ p ∈ u,log p/p)/log (b:ℝ) ≤ _ at h
    rw [hb] at h1 ⊢
    rw [←he (fun p => (1:ℝ)/p),←he (fun p => log p/p),add_div,mul_comm (2:ℝ),←div_div,←div_div]
    rw [←he (fun p => log p/p),add_div,mul_comm (2:ℝ),←div_div,←div_div] at h1
    push_cast;linarith


def floorP (B : ℕ) := max 7 (B+1)
def edge (B H : ℕ) := min ((floorP B)^128) (H/100)

lemma basket_bound (B H : ℕ) :
    (∑ p ∈ basket B (edge B H),(1:ℝ)/p) ≤ 64/5 := by
  let s := basket B (edge B H)
  have hz : 7 ≤ floorP B := le_max_left ..
  have hs : ∀ p ∈ s,p.Prime ∧ floorP B ≤ p := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
    obtain ⟨_,hi,h5⟩ := small_spec.mp h1
    have hh : B < p := lt_of_not_ge (fun h => h2 (small_spec.mpr ⟨h,hi,h5⟩))
    exact ⟨hi.1,max_le (by have := hi.2;omega) hh⟩
  have hu : ∀ p ∈ s,p ≤ (floorP B)^(2^7) :=
    fun _ h => (small_spec.mp (mem_sdiff.mp h).1).1.trans (min_le_left ..)
  have h := reciprocal_aux hz hs 7 hu
  have ht := hz.trans (Nat.le_self_pow (by positivity : (2:ℕ)^7 ≠ 0) _)
  have he := (size_bound (s:=s) ⟨ht,fun p hp => ⟨(hs p hp).1,hz.trans (hs p hp).2,hu p hp⟩⟩).2
  have hg : (∑ p ∈ s, log p/p) / log (↑((floorP B)^(2^7):ℕ):ℝ) ≤ 8/5 := by
    rw [div_le_iff₀ (by linarith [log_large ht])]
    unfold sizeW at he
    linarith
  change (∑ p ∈ s,(1:ℝ)/p) ≤ _
  push_cast at h hg;linarith

end
end A270706.Grid
