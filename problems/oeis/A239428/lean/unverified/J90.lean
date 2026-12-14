import J89
namespace A239428.Asymmetric
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q : ℕ} {A U : Finset ℕ}

def groups (N Y : ℕ) := (range (2*N/Y+1)).filter fun q => N ≤ q*Y+Y

theorem group_spec (hy : 0 < Y) :
    q ∈ groups N Y ↔ q*Y ≤ 2*N ∧ N ≤ q*Y+Y := by
  simp only [groups,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hy]

theorem group_count (hn : Y ≤ N) : (groups N Y).card*Y ≤ 3*N := by
  have hu : (groups N Y).card ≤ 2*N/Y+1 := (card_le_card (filter_subset ..)).trans
    (card_range ..).le
  apply (Nat.mul_le_mul_right _ hu).trans
  rw [Nat.succ_mul]
  have := Nat.div_mul_le_self (2*N) Y
  omega

theorem batch_total (hn : 0 < N) (hj : 0 < J) (hh : 0 < H) :
    (cells N H 0).card = ∑ q ∈ groups N (J*H), (batch N H J q).card := by
  obtain ⟨f,hf⟩ := selection H N
  have hm : Set.MapsTo (fun j => (j-1)/J) ↑(cells N H 0) ↑(groups N (J*H)) := by
    intro j hj'
    have ht : j ∈ batch N H J ((j-1)/J) := mem_filter.mpr ⟨hj',rfl⟩
    have he := location hf hj ht
    obtain ⟨ha,hb,_⟩ := enter_info hn (hf _ hj').1
    exact (group_spec (by positivity : 0 < J*H)).mpr (by dsimp;omega)
  exact card_eq_sum_card_fiberwise hm

theorem local_loss (hn : 0 < N) (hj : 0 < J) (hh : 0 < H) (hu : 2*(J*H) ≤ N)
    (hk : 160*rank (order (J*H))^2 ≤ order (J*H))
    (he : J*H ≤ 8*(order (J*H))^2*(enters (J*H)).card) (q M : ℕ) :
    (batch N H J q).card*H ≤ fee (J*H) M*H +
      ratio (J*H)*(hits (J*H) (q*(J*H)) M).card := by
  obtain ⟨f,hf⟩ := selection H N
  rcases le_or_gt (batch N H J q).card (fee (J*H) M) with h|h
  · exact (Nat.mul_le_mul_right H h).trans (Nat.le_add_right ..)
  rw [← values_card hf hj] at h
  have ht := limit (by positivity) hk he (selected hf hj hn hu q) h
  exact ((Nat.mul_le_mul_right H (batch_le hj)).trans ht).trans (Nat.le_add_left ..)

end
end A239428.Asymmetric
