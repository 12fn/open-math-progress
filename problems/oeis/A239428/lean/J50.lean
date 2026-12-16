import J49
namespace A239428.Coarse
open OMA.S_oeis_a239428 Finset
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r L Y H D C : ℕ}

theorem extend (H t r : ℕ) : blocks H t r ⊆ blocks H t (r+1) :=
  filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.le_succ r))

theorem new_mark (hr : r*H ≤ x) (hu : x ≤ (r+1)*H)
    (hc : height (r*H) < height x) :
    (blocks H 1 r).card+1 ≤ (blocks H 1 (r+1)).card := by
  obtain ⟨y,hy,hp⟩ := positive hr hc
  have he := mem_Ioc.mp hy
  have h : r+1 ∈ blocks H 1 (r+1) := by
    refine mem_prefix.mpr ⟨by omega,le_rfl,y,Cyclic.single_pack hp,?_⟩
    rw [Nat.succ_mul,one_mul]
    rw [Nat.succ_mul] at hu
    omega
  have hn : r+1 ∉ blocks H 1 r := fun hi => (Nat.not_succ_le_self r) (mem_prefix.mp hi).2.1
  simpa only [card_insert_of_notMem hn] using card_le_card (insert_subset h (extend H 1 r))

theorem maximum (hk : 3 ≤ k) (h : x ≤ r*width k) :
    height x * k^2 ≤ 51000000*width k*(blocks (width k) 1 r).card := by
  induction r generalizing x with
  | zero =>
    have : x = 0 := by simpa using h
    rw [this,show height 0 = 0 by decide]
    simp
  | succ r ih =>
    have hh := Nat.mul_le_mul_left (51000000*width k) (card_le_card (extend (width k) 1 r))
    rcases le_or_gt x (r*width k) with hl|hl
    · exact (ih hl).trans hh
    have ht := ih (le_refl (r*width k))
    rcases le_or_gt (height x) (height (r*width k)) with hd|hd
    · exact (Nat.mul_le_mul_right _ hd).trans (ht.trans hh)
    have hm := Nat.mul_le_mul_left (51000000*width k) (new_mark hl.le h hd)
    rw [Nat.mul_succ] at hm
    rw [Nat.succ_mul] at h
    have he := local_upper hk hl.le h
    rw [Nat.sub_mul] at he
    omega

end
end A239428.Coarse
