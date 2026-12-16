import J53
namespace A239428.Coarse
open OMA.S_oeis_a239428 Finset
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r L Y H D C : ℕ}

open A239428.Basis (defect defect_spec defect_le)

theorem accumulate (hm : 53 ≤ m) (hx : Cyclic.Pack t x) :
    defect (m+x) ≤ defect m + t := by
  obtain ⟨y,hy,hy',ha,he⟩ := defect_spec hm
  obtain ⟨j,hj,hh⟩ := hx
  refine le_trans (b := defect m+j) (defect_le ⟨y,hy,by omega,ha,?_⟩)
    (Nat.add_le_add_left hj _)
  rw [show m+x-y=m-y+x by omega]
  exact Basis.append he hh

theorem step_down (hk : 3 ≤ k) (hn : 53 ≤ n) (hu : n ≤ width k ^ 4) :
    ∃ m, 53 ≤ m ∧ m ≤ n ∧ m ≤ 2^50*width k ∧ Cyclic.Pack cost (n-m) := by
  let H := width k
  have hp : 0 < H := by unfold H width;positivity
  let q := (n-53)/H
  have hq : q ≤ H^3 := Nat.le_of_mul_le_mul_right (by
    rw [← pow_succ]
    exact (Nat.div_mul_le_self (n-53) H).trans (by exact (Nat.sub_le ..).trans hu)) hp
  have ha : q*H ≤ n-53 := Nat.div_mul_le_self .. 
  have hb : n-53 < q*H+H := by
    rw [← Nat.succ_mul]
    exact (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have hc : 2*cost+54 ≤ 2^50 := by decide
  have hd := Nat.mul_le_mul_right H hc
  rw [add_mul,mul_assoc] at hd
  rcases le_or_gt cost q with h|h
  · obtain ⟨x,hx,h₁,h₂⟩ := bounded hk ((Nat.sub_le q cost).trans hq)
    change (q-cost)*H ≤ x+cost*H at h₁
    change x ≤ (q-cost)*H+cost*H at h₂
    rw [Nat.sub_mul] at h₁ h₂
    have := Nat.mul_le_mul_right H h
    refine ⟨n-x,by omega,by omega,by omega,?_⟩
    rwa [show n-(n-x)=x by omega]
  · have := Nat.mul_le_mul_right H h.le
    exact ⟨n,hn,le_rfl,by omega,by rw [Nat.sub_self]; exact Cyclic.empty_pack _⟩

end
end A239428.Coarse
