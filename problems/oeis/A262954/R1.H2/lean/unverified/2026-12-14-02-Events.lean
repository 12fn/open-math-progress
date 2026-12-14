import BatchEnd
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
def Event (n c p : ℕ) := ∃ H Z m r D X,
  (4*(Z*H))^4 ≤ n ∧ (8*n+1)^249 ≤ H^1000 ∧ 1 < Z ∧
  branch c n Z p ∧ Refine.extendsBy Z (p^2) m ∧ r < m ∧
  (∀ i ∈ line H m r, p^2 ∣ Sift.residual n i) ∧
  m^1000 ≤ (8*n+1)^135 ∧ (8*n+1)^114 ≤ D^1000 ∧
  D < X ∧ X ≤ 4*root n ∧
  let S := interval Z p D X
  let W := mesh (bits n) (len m H r)
  (8*n+1)^112 ≤ W^1000 ∧ ∃ z ∈ bins S W, 1/(bits n:ℝ)^500 < ‖partialSum S W c n m r (freq z)‖

theorem fromLine (hn : 2 ≤ n) (hb : wide (bits n)) (hl : bits n^246000 ≤ 8*n+1)
    (h : LongLine.atPrime n c p) : Event n c p := by
  obtain ⟨H,Z,m,r,D,X,h₁,h₂,hz,f,he,hr,hs,hm,hd,hd',hx,⟨K,hg,hk,hc⟩,hv⟩ := h
  have ha := span_ok hl (hm.trans (Nat.pow_le_pow_right (by omega) (by decide))) h₂ (Nat.zero_lt_of_lt hr) (by omega) r
  refine ⟨H,Z,m,r,D,X,h₁,h₂,hz,f,he,hr,hs,hm,hd,hd',hx,width_ok hb hl hm h₂ (Nat.zero_lt_of_lt hr) (by omega) r,?_⟩
  have ht : interval Z p D X ⊆ roughSet Z X := by
    intro d h
    obtain ⟨h,_⟩ := mem_filter.mp h
    obtain ⟨h,hg⟩ := mem_filter.mp h
    exact mem_rough.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp h).1,(mem_Ioc.mp h).2,hg⟩
  exact launch (good hz he D X) ht hg hk (hx.trans (root_bound hn)) hr
    (size_of_gap hz h₁) hb hc ha hv

theorem simultaneous : ∃ N, ∀ n ≥ N, ¬GoalAt n → LongLine.batch Event n := by
  obtain ⟨N,hN⟩ := LongLine.batch_main
  obtain ⟨M,hM⟩ := eventual
  refine ⟨N+M+2,?_⟩
  intro n hn hf
  obtain ⟨hb,hl⟩ := hM n (by omega)
  have h (c p) := fromLine (n:=n) (c:=c) (p:=p) (by omega) hb hl
  rcases hN n (by omega) hf with ht|ht|⟨T,ht,hT⟩
  · exact .inl (h _ _ ht)
  · exact .inr (.inl (h _ _ ht))
  refine .inr (.inr ⟨T,ht,?_⟩)
  intro p hp
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hT p hp
  exact ⟨h₁,h₂,h₃,h₄,h _ _ h₅⟩

end
end A262954.Strong
