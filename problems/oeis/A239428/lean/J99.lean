import J98
namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

structure Setup (N H Y k Z : ℕ) : Prop where
  wide : Y=H^4
  level : order Y=k
  ample : k^20 ≤ H
  big : 2^220 ≤ k
  hi : 4*Y ≤ Z
  lo : Z^160 ≤ N
  size : (H:ℝ) ≤ (1000*log Z)^2
  rank : 160*Translates.rank k^2 ≤ k

theorem Setup.basic (h : Setup N H Y k Z) :
    1 ≤ k ∧ k ≤ H ∧ H ≤ Y ∧ 8 ≤ Y ∧ Z ≤ N := by
  have ht := (Nat.le_self_pow (by decide : 20 ≠ 0) k).trans h.ample
  have hu := (Nat.le_self_pow (by decide : 4 ≠ 0) H).trans h.wide.ge
  have := h.big
  exact ⟨by omega,ht,hu,by omega,(Nat.le_self_pow (by decide : 160 ≠ 0) _).trans h.lo⟩

def allowance (H k : ℕ) := H^3/k^7+1

theorem Setup.pairs (h : Setup N H Y k Z) (g : Moment.Gate A N Z v) (hv : v ≤ 3*k^3) :
    (∑ d ∈ blocked Y, (Moment.rows A d).card)*H^2 ≤
      3*k^3*(2*N)*H^2+(blocked Y).card*(2^94*N*k^4) := by
  have hb : 0 ∉ blocked Y := by simp [blocked,Collision.bad]
  have hc : A.card ≤ 2*N := by
    have := card_le_card (g.small.trans (show good N (2*N) ⊆ Ioc N (2*N) from filter_subset ..))
    rw [Nat.card_Ioc] at this
    omega
  have hh (d) (hd : d ∈ blocked Y) :
      (Moment.rows A d).card*H^2 ≤
        (if d ≤ v then 2*N*H^2 else 0) + 2^94*N*k^4 := by
    split
    · exact (Nat.mul_le_mul_right _ ((card_le_card (filter_subset ..)).trans hc)).trans
        (Nat.le_add_right ..)
    · rename_i he
      have hu : d ≤ Y := by
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
        exact mem_range.mp (mem_filter.mp hi).1
      rw [zero_add]
      apply (row_uniform g (by have := h.basic;omega) h.hi h.lo (by omega : v < d) hu
        h.level h.size).trans
      calc
        _ ≤ 2^90*N*(2*k)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (by have := h.basic;omega) 4)
        _ = _ := by ring
  have ht := sum_le_sum hh
  rw [← sum_mul,sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at ht
  have hs : ((blocked Y).filter (· ≤ v)).card ≤ 3*k^3 := by
    have he : (blocked Y).filter (· ≤ v) ⊆ Ioc 0 v := by
      intro d hd
      obtain ⟨hd,hv⟩ := mem_filter.mp hd
      exact mem_Ioc.mpr ⟨Nat.pos_of_ne_zero (fun e => hb (e ▸ hd)),hv⟩
    exact (card_le_card he).trans (by simpa)
  apply ht.trans
  rw [mul_assoc (3*k^3)]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _

end
end A239428.Thin
