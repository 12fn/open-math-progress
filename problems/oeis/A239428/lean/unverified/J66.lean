import J65
namespace A239428.Spread
open OMA.S_oeis_a239428 Finset Sift
open Coarse
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C : ℕ} {A U : Finset ℕ}

def budget : ℕ := 2^124

theorem marked_all (hk : 2^116 ≤ H) (hr : r ≤ N) (hn : (order (N*H)/80)^2 ≤ H) :
    r ≤ budget*(blocks H 1 r).card := by
  rcases le_or_gt (2^240) (r*H) with h|h
  · apply density h
    exact (Nat.pow_le_pow_left (Nat.div_le_div_right
      (Nat.log_mono_right (Nat.mul_le_mul_right H hr))) _).trans hn
  rcases Nat.eq_zero_or_pos r with ht|ht
  · simp [ht]
  have hp : 0 < (blocks H 1 r).card :=
    card_pos.mpr ⟨1,mem_prefix.mpr ⟨by decide,ht,base1 H⟩⟩
  have hx := (Nat.mul_le_mul_left r hk).trans h.le
  apply le_trans _ (Nat.le_mul_of_pos_right budget hp)
  unfold budget
  omega

theorem more (hk : 2^116 ≤ H) (hr : r ≤ N) (hn : (order (N*H)/80)^2 ≤ H) (t : ℕ) :
    r + budget*(blocks H t r).card ≤
    budget*(blocks H (t+1) r).card + (blocks H t r).card := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases last_gap (H:=H) t r with h|⟨u,hu,h₁,h₂⟩
    · have he := (marked_all hk hr hn).trans (Nat.mul_le_mul_left _ h.2)
      rw [h.1,mul_zero,add_zero,add_zero]
      exact he
    have hh := marked_all hk (show r-(u+1) ≤ N by omega) hn
    have h₃ := Nat.mul_le_mul_left budget h₂
    rw [mul_add,mul_add,mul_one] at h₃
    rw [h₁,Nat.mul_succ]
    have h₄ := ih u hu (by omega)
    omega

theorem many (hk : 2^116 ≤ H) (hr : r ≤ N) (hn : (order (N*H)/80)^2 ≤ H) (t : ℕ) :
    near H (t+t) r ∨ t*r ≤ 2*budget*(blocks H t r).card := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases ih with h|h
    · exact Or.inl (grow h (by omega))
    rcases lt_or_ge r (2*(blocks H t r).card) with h'|h'
    · exact Or.inl (grow (fill h') (by omega))
    right
    have hh := more hk hr hn t
    rw [Nat.succ_mul]
    rw [mul_assoc] at h ⊢
    omega

def cost := budget+1+(budget+1)

theorem bounded (hk : 2^116 ≤ H) (hr : r ≤ N) (hn : (order (N*H)/80)^2 ≤ H) : near H cost r := by
  rcases Nat.eq_zero_or_pos r with h|h
  · rw [h]; exact origin .. 
  rcases many hk hr hn (budget+1) with he|he
  · exact he
  apply fill
  by_contra! ht
  have hm := Nat.mul_le_mul_left budget ht
  rw [Nat.succ_mul] at he
  rw [mul_left_comm] at hm
  rw [mul_assoc] at he
  omega

end
end A239428.Spread
