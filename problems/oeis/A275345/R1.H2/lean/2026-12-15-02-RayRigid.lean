import PeakPrime
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


variable {l : Filter ℕ} [l.NeBot] {s r t w : Multiset ℕ} {B v : ℝ} {u : ℕ → ℝ}

lemma OnRay.rigid (h : OnRay l s r B v u) (g : OnRay l t w B v u) (hp : Peak r B)
    (hs : ∀ i ∈ s, 1 ≤ i) (ht : ∀ i ∈ t, 1 ≤ i)
    (hr : ∀ i ∈ r, 1 ≤ i) (hw : ∀ i ∈ w, 1 ≤ i)
    (hr0 : r ≠ 0) (hw0 : w ≠ 0) : s = t ∧ r = w := by
  obtain ⟨a,ha,hma⟩ := r.toFinset.exists_max_image id (by simpa using hr0)
  obtain ⟨b,hb,hmb⟩ := w.toFinset.exists_max_image id (by simpa using hw0)
  rw [Multiset.mem_toFinset] at ha hb
  obtain ⟨A,C₀,hv,hA,hC,he⟩ := h.prime_equal g hp ha
    (fun i hi => hma i (Multiset.mem_toFinset.mpr hi)) (hr _ ha) hb
    (fun i hi => hmb i (Multiset.mem_toFinset.mpr hi)) (hw _ hb)
  have hl : a ≤ b := by
    apply max_rate_order (w := w) ha (hr _ ha) h.hb
    intro n
    obtain ⟨p,hp,hf,_⟩ := he n
    exact ⟨p,hp,hf⟩
  have hu : b ≤ a := by
    apply max_rate_order (w := r) hb (hw _ hb) h.hb
    intro n
    obtain ⟨p,hp,hf,_⟩ := he n
    exact ⟨p,hp,hf.symm⟩
  rw [le_antisymm hu hl] at he
  constructor
  · apply ray_equal (y := A) hs ht hC.ne'
    intro n
    obtain ⟨p,hp,_,hg⟩ := he (n+a)
    refine ⟨p-a+1,by omega,?_⟩
    rw [rayLead,rayLead,mul_right_comm _ _ C₀,mul_right_comm _ _ A] at hg
    exact mul_right_cancel₀ (pow_ne_zero _ hv.ne') hg
  · apply ray_equal (x := 1) (y := 1) hr hw one_ne_zero
    intro n
    obtain ⟨p,hp,hg,_⟩ := he (n+a)
    refine ⟨p-a+1,by omega,?_⟩
    rw [mul_one,mul_one]
    exact mul_right_cancel₀ (pow_ne_zero (p-a+2) h.hb.ne') hg

end
end Granvik
