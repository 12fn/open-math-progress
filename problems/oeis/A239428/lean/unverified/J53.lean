import J52
namespace A239428.Coarse
open OMA.S_oeis_a239428 Finset
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r L Y H D C : ℕ}

theorem grow (h : near H t j) (ht : t ≤ m) : near H m j := by
  obtain ⟨x,hx,ha,hb⟩ := h
  have := Nat.mul_le_mul_right H ht
  exact ⟨x,hx.grow ht,by omega⟩

theorem more (hk : 3 ≤ k) (hr : r ≤ width k ^ 3) (t : ℕ) :
    r + loss*(blocks (width k) t r).card ≤
    loss*(blocks (width k) (t+1) r).card + (blocks (width k) t r).card := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases last_gap (H:=width k) t r with h|⟨u,hu,h₁,h₂⟩
    · have he := (marked hk hr).trans (Nat.mul_le_mul_left _ h.2)
      rw [h.1,mul_zero,add_zero,add_zero]
      exact he
    have hh := marked hk (show r-(u+1) ≤ width k ^ 3 by omega)
    have h₃ := Nat.mul_le_mul_left loss h₂
    rw [mul_add,mul_add,mul_one] at h₃
    rw [h₁,Nat.mul_succ]
    have h₄ := ih u hu (by omega)
    omega

theorem many (hk : 3 ≤ k) (hr : r ≤ width k ^ 3) (t : ℕ) :
    near (width k) (t+t) r ∨ t*r ≤ 2*loss*(blocks (width k) t r).card := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases ih with h|h
    · exact Or.inl (grow h (by omega))
    rcases lt_or_ge r (2*(blocks (width k) t r).card) with h'|h'
    · exact Or.inl (grow (fill h') (by omega))
    right
    have hh := more hk hr t
    rw [Nat.succ_mul]
    rw [mul_assoc] at h ⊢
    omega

def cost := loss+1+(loss+1)

theorem bounded (hk : 3 ≤ k) (hr : r ≤ width k ^ 3) : near (width k) cost r := by
  rcases Nat.eq_zero_or_pos r with h|h
  · rw [h]; exact origin .. 
  rcases many hk hr (loss+1) with he|he
  · exact he
  apply fill
  by_contra! ht
  have hm := Nat.mul_le_mul_left loss ht
  rw [Nat.succ_mul] at he
  rw [mul_left_comm] at hm
  rw [mul_assoc] at he
  omega

end
end A239428.Coarse
