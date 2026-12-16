import J66
namespace A239428.Spread
open OMA.S_oeis_a239428 Finset Sift
open Coarse
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C : ℕ} {A U : Finset ℕ}

theorem step_down (hn : 53 ≤ n) (hk : 2^116 ≤ H) (hu : (order n/80)^2 ≤ H) :
    ∃ m, 53 ≤ m ∧ m ≤ n ∧ m ≤ 2^127*H ∧ Cyclic.Pack cost (n-m) := by
  have hp : 0 < H := by omega
  let q := (n-53)/H
  have ha : q*H ≤ n-53 := Nat.div_mul_le_self .. 
  have hb : n-53 < q*H+H := by
    rw [← Nat.succ_mul]
    exact (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have hc : 2*cost+54 ≤ 2^127 := by decide
  have hd := Nat.mul_le_mul_right H hc
  rw [add_mul,mul_assoc] at hd
  rcases le_or_gt cost q with h|h
  · have hq : (order (q*H)/80)^2 ≤ H :=
      (Nat.pow_le_pow_left (Nat.div_le_div_right (Nat.log_mono_right (ha.trans (Nat.sub_le ..)))) _).trans hu
    obtain ⟨x,hx,h₁,h₂⟩ := bounded hk (Nat.sub_le q cost) hq
    change (q-cost)*H ≤ x+cost*H at h₁
    change x ≤ (q-cost)*H+cost*H at h₂
    rw [Nat.sub_mul] at h₁ h₂
    have := Nat.mul_le_mul_right H h
    refine ⟨n-x,by omega,by omega,by omega,?_⟩
    rwa [show n-(n-x)=x by omega]
  · have := Nat.mul_le_mul_right H h.le
    exact ⟨n,hn,le_rfl,by omega,by rw [Nat.sub_self]; exact Cyclic.empty_pack _⟩

open A239428.Basis (defect)

theorem reduce (hn : 53 ≤ n) :
    ∃ m, 53 ≤ m ∧ m ≤ n ∧ m ≤ 2^127*(2^116+(order n)^2) ∧
      defect n ≤ defect m+cost := by
  have hu : (order n/80)^2 ≤ 2^116+(order n)^2 :=
    (Nat.pow_le_pow_left (Nat.div_le_self _ _) _).trans (Nat.le_add_left ..)
  obtain ⟨m,hm,hm',h₁,h₂⟩ := step_down hn (Nat.le_add_right ..) hu
  exact ⟨m,hm,hm',h₁,by simpa only [Nat.add_sub_of_le hm'] using accumulate hm h₂⟩

end
end A239428.Spread
