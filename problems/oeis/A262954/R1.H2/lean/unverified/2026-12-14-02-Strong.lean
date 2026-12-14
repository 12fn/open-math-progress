import ToLarge
namespace A262954.Strong
open Finset Sift Bilinear Wave MainWeight LowFreq
open SplitSieve (point)
open Divide (interval)
open LongLine (branch)
open Spectrum
open scoped Classical ComplexConjugate
noncomputable section
variable {n m r p k i j h d a b H D X Y Z W L A K B q c : ℕ}
variable {S : Finset ℕ} {T : ℕ → Finset ℕ} {u v w t : ℝ}

set_option exponentiation.threshold 1200
theorem width_ok (hb : wide B) (hl : B^246000 ≤ M) (hm : m^1000 ≤ M^135)
    (hh : M^249 ≤ H^1000) (hp : 0 < m) (hn : 0 < M) (r : ℕ) :
    M^112 ≤ mesh B (len m H r)^1000 := by
  let W := mesh B (len m H r)
  have hb' := hb.1
  have h : 0 < W := (mesh_spec hb (span_ok hl
    (hm.trans (Nat.pow_le_pow_right hn (by decide))) hh hp hn r)).1
  have h₀ : 2^1000 ≤ M := (Nat.pow_le_pow_left (by omega : 2 ≤ B) 1000).trans
    ((Nat.pow_le_pow_right (by omega) (by decide)).trans hl)
  have he : H ≤ m*(2*W*B^246) := by
    by_contra! hv
    have hu : 2*W*B^246 ≤ len m H r := len_lower hp hv.le
    have ht : 2*W ≤ W := (Nat.le_div_iff_mul_le (by positivity : 0 < B^246)).mpr hu
    omega
  have he' := hh.trans (Nat.pow_le_pow_left he 1000)
  simp only [mul_pow,← pow_mul B] at he'
  have ht := he'.trans (Nat.mul_le_mul hm (Nat.mul_le_mul (Nat.mul_le_mul_right _ h₀) hl))
  have hu : M^137*M^112 ≤ M^137*W^1000 := by
    rw [← pow_add]
    exact ht.trans_eq (by ring)
  exact Nat.le_of_mul_le_mul_left hu (pow_pos hn _)

def Burst (n c : ℕ) := ∃ H Z p m r D X,
  (4*(Z*H))^4 ≤ n ∧ (8*n+1)^249 ≤ H^1000 ∧ 1 < Z ∧
  branch c n Z p ∧ Refine.extendsBy Z (p^2) m ∧ r < m ∧
  (∀ i ∈ line H m r, p^2 ∣ Sift.residual n i) ∧
  m^1000 ≤ (8*n+1)^135 ∧ (8*n+1)^114 ≤ D^1000 ∧
  D < X ∧ X ≤ 4*root n ∧
  let S := interval Z p D X
  let W := mesh (bits n) (len m H r)
  (8*n+1)^112 ≤ W^1000 ∧ ∃ z ∈ bins S W, 1/(bits n:ℝ)^500 < ‖partialSum S W c n m r (freq z)‖

theorem fromPeak (hn : 2 ≤ n) (hb : wide (bits n)) (hl : bits n^246000 ≤ 8*n+1)
    (h : LongLine.Peak n c) : Burst n c := by
  obtain ⟨H,Z,p,m,r,D,X,h₁,h₂,hz,f,he,hr,hs,hm,hd,hd',hx,⟨K,hg,hk,hc⟩,hv⟩ := h
  have ha := span_ok hl (hm.trans (Nat.pow_le_pow_right (by omega) (by decide))) h₂ (Nat.zero_lt_of_lt hr) (by omega) r
  refine ⟨H,Z,p,m,r,D,X,h₁,h₂,hz,f,he,hr,hs,hm,hd,hd',hx,width_ok hb hl hm h₂ (Nat.zero_lt_of_lt hr) (by omega) r,?_⟩
  have ht : interval Z p D X ⊆ roughSet Z X := by
    intro d h
    obtain ⟨h,_⟩ := mem_filter.mp h
    obtain ⟨h,hg⟩ := mem_filter.mp h
    exact mem_rough.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp h).1,(mem_Ioc.mp h).2,hg⟩
  exact launch (good hz he D X) ht hg hk (hx.trans (root_bound hn)) hr
    (size_of_gap hz h₁) hb hc ha hv

theorem main : ∃ N, ∀ n ≥ N, ¬GoalAt n → Burst n 1 ∨ Burst n 2 := by
  obtain ⟨N,hN⟩ := LongLine.main
  obtain ⟨M,hM⟩ := eventual
  refine ⟨N+M+2,?_⟩
  intro n hn hf
  obtain ⟨hb,hl⟩ := hM n (by omega)
  exact (hN n (by omega) hf).imp
    (fromPeak (by omega) hb hl) (fromPeak (by omega) hb hl)

end
end A262954.Strong
