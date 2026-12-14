import ReflectDouble
open Finset OMA.S_oeis_a268298
namespace A268298


lemma double_Ico {y : ℕ} (ho : Odd y) (i : ℕ) (hi : i ∈ Ico 1 y) :
    2*i%y ∈ Ico 1 y := by
  obtain ⟨hi,hiy⟩ := mem_Ico.mp hi
  refine mem_Ico.mpr ⟨?_,Nat.mod_lt _ (by omega)⟩
  by_contra! h
  have hd := Nat.dvd_of_mod_eq_zero (by omega : 2*i%y=0)
  exact Nat.not_dvd_of_pos_of_lt hi hiy
    ((Nat.coprime_two_left.mpr ho).symm.dvd_of_dvd_mul_left hd)

lemma double_sum {y : ℕ} (ho : Odd y) (f : ℕ → ℤ) :
    ∑ i ∈ Ico 1 y, f (2*i%y) = ∑ i ∈ Ico 1 y, f i := by
  have hinj : Set.InjOn (fun i => 2*i%y) ↑(Ico 1 y) := by
    intro i hi j hj hij
    have h := Nat.ModEq.cancel_left_of_coprime (Nat.coprime_two_left.mpr ho).symm
      (show 2*i ≡ 2*j [MOD y] from hij)
    exact h.eq_of_lt_of_lt (mem_Ico.mp hi).2 (mem_Ico.mp hj).2
  rw [← sum_image hinj]
  have h : (Ico 1 y).image (fun i => 2*i%y) = Ico 1 y := by
    apply eq_of_subset_of_card_le _ (card_image_of_injOn hinj).ge
    exact image_subset_iff.mpr (double_Ico ho)
  rw [h]

lemma refl_total {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    ∑ i ∈ Ico 1 y, reflS x y i = 2*(F (x-1) y-1) := by
  have hr : ∑ i ∈ Ico 1 y, reflD x y i = ∑ i ∈ Ico 1 y, F x (i+1) := by
    apply sum_bij' (fun i _ => y-i) (fun i _ => y-i)
    all_goals intro i hi;rw [mem_Ico] at hi
    all_goals first | rfl | rw [mem_Ico];omega | omega
  have hs : ∑ i ∈ Ico 1 y, F x (i+1) = F (x-1) y-1 := by
    have h := sum_Ico_sub (F (x-1)) (show 1 ≤ y by omega)
    rw [show F (x-1) 1=1 by simp [F]] at h
    rw [← h]
    exact sum_congr rfl fun i hi => by rw [signed_step hx (mem_Ico.mp hi).1];ring
  unfold reflS
  rw [sum_add_distrib,hr,hs,two_mul]

