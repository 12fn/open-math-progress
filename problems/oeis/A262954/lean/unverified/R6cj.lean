import R6ci
open OMA.S_oeis_a262954
namespace A262954
namespace Spectrum
open Finset Sift Bilinear Wave MainWeight LowFreq
open SplitSieve (point)
open Divide (branch interval)
open scoped Classical ComplexConjugate
noncomputable section
variable {n m r p k i j h d a b H D X Y Z W L A K B q c : ℕ}
variable {S : Finset ℕ} {T : ℕ → Finset ℕ} {u v w t : ℝ}

theorem eventual : ∃ N, ∀ n ≥ N, wide (bits n) ∧ (bits n)^246000 ≤ 8*n+1 := by
  obtain ⟨b,hb⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt 246001 (by norm_num : (1:ℝ)<2)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  refine ⟨2^(100+b),?_⟩
  intro n hn
  have hl := Nat.le_log_of_pow_le (by decide : 1<2)
    (hn.trans (by omega : n ≤ 8*n+1))
  have hp : 100+b ≤ bits n := hl.trans (Nat.le_succ _)
  have ha : (bits n:ℝ)^246001 / 2^bits n < 1 := hb _ (by omega : b ≤ bits n)
  have ht : bits n^246001 ≤ 2^bits n := by
    exact_mod_cast ((div_lt_one (by positivity : (0:ℝ)<2^bits n)).mp ha).le
  refine ⟨⟨by omega,(Nat.pow_le_pow_right (by omega) (by decide)).trans ht⟩,?_⟩
  have he : 2^bits n ≤ 2*(8*n+1) := by
    rw [bits,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have hh := ht.trans he
  rw [show 246001=246000+1 by rfl,pow_succ'] at hh
  exact Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right _ (show 2 ≤ bits n by omega)).trans hh) (by decide)

theorem span_ok (hl : B^246000 ≤ M) (hm : m^1000 ≤ M^235)
    (hh : M^249 ≤ H^1000) (hp : 0 < m) (hn : 0 < M) (r : ℕ) :
    B^246 ≤ len m H r := by
  apply len_lower hp
  apply (Nat.pow_le_pow_iff_left (by decide : 1000 ≠ 0)).mp
  rw [mul_pow,← pow_mul]
  apply (Nat.mul_le_mul hm hl).trans
  rw [← pow_succ]
  exact (Nat.pow_le_pow_right hn (by decide)).trans hh

end
end Spectrum
namespace Spectrum
open Finset Sift Bilinear Wave MainWeight LowFreq
open SplitSieve (point)
open Divide (branch interval)
open scoped Classical ComplexConjugate
noncomputable section
variable {n m r p k i j h d a b H D X Y Z W L A K B q c : ℕ}
variable {S : Finset ℕ} {T : ℕ → Finset ℕ} {u v w t : ℝ}

set_option exponentiation.threshold 1200
def Burst (n c : ℕ) := ∃ H Z p m r D X,
  (4*(Z*H))^4 ≤ n ∧ (8*n+1)^249 ≤ H^1000 ∧ 1 < Z ∧
  branch c n Z p ∧ Refine.extendsBy Z (p^2) m ∧ r < m ∧
  (∀ i ∈ line H m r, p^2 ∣ Sift.residual n i) ∧
  m^1000 ≤ (8*n+1)^235 ∧ (8*n+1)^14 ≤ D^1000 ∧
  D < X ∧ X ≤ 4*root n ∧
  let S := interval Z p D X
  let W := mesh (bits n) (len m H r)
  0 < W ∧ ∃ z ∈ bins S W, 1/(bits n:ℝ)^500 < ‖partialSum S W c n m r (freq z)‖

theorem fromPeak (hn : 2 ≤ n) (hb : wide (bits n)) (hl : bits n^246000 ≤ 8*n+1)
    (h : Divide.Peak n c) : Burst n c := by
  obtain ⟨H,Z,p,m,r,D,X,h₁,h₂,hz,f,he,hr,hs,hm,hd,hd',hx,⟨K,hg,hk,hc⟩,hv⟩ := h
  have ha := span_ok hl hm h₂ (Nat.zero_lt_of_lt hr) (by omega) r
  refine ⟨H,Z,p,m,r,D,X,h₁,h₂,hz,f,he,hr,hs,hm,hd,hd',hx,(mesh_spec hb ha).1,?_⟩
  have ht : interval Z p D X ⊆ roughSet Z X := by
    intro d h
    obtain ⟨h,_⟩ := mem_filter.mp h
    obtain ⟨h,hg⟩ := mem_filter.mp h
    exact mem_rough.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp h).1,(mem_Ioc.mp h).2,hg⟩
  exact launch (good hz he D X) ht hg hk (hx.trans (root_bound hn)) hr
    (size_of_gap hz h₁) hb hc ha hv

theorem main : ∃ N, ∀ n ≥ N, ¬GoalAt n → Burst n 1 ∨ Burst n 2 := by
  obtain ⟨N,hN⟩ := Divide.main
  obtain ⟨M,hM⟩ := eventual
  refine ⟨N+M+2,?_⟩
  intro n hn hf
  obtain ⟨hb,hl⟩ := hM n (by omega)
  exact (hN n (by omega) hf).imp
    (fromPeak (by omega) hb hl) (fromPeak (by omega) hb hl)

end
end Spectrum

end A262954
