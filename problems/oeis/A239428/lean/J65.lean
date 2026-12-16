import J64
namespace A239428.Spread
open OMA.S_oeis_a239428 Finset Sift
open Coarse
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C : ℕ} {A U : Finset ℕ}

def toll : ℕ := 35000*310000^2

theorem cover_mass (hk : 3 ≤ k) (hn : (2^k)^80 ≤ r*H)
    (hl : order (r*H)+2 ≤ 110*k) (hh : k^2 ≤ H) :
    r*H ≤ toll*(k*(entries H r).card+H*(blocks H 1 r).card) := by
  have hu : 2^23 ≤ r*H := (width_large hk).trans hn
  obtain ⟨x,hx,he⟩ := height_lower hu
  have h : r*H ≤ 310000*(height x*k^2) := by
    apply he.trans
    calc
      _ ≤ 25*(110*k)^2*height x := by gcongr
      _ = 302500*(height x*k^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  apply le_of_mul_le_mul_left _ (show 0 < r*H by omega)
  calc
    _ ≤ (310000*(height x*k^2))^2 := by rw [← sq];gcongr
    _ = 310000^2*(height x*k^2)^2 := mul_pow ..
    _ ≤ _ := Nat.mul_le_mul_left _ (height_bound hk hn hx hh)
    _ = _ := by unfold toll;ring

theorem combine (hn : 0 < N) (ha : N ≤ toll*(x+y)) (hb : x^2 ≤ 30000*N*y) :
    N ≤ 2^124*y := by
  rcases le_or_gt x y with h|h
  · exact ha.trans ((Nat.mul_le_mul_left _ (Nat.add_le_add_right h y)).trans
      (by rw [← two_mul,← mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)))
  have hh : N ≤ 2*toll*x := by
    apply ha.trans
    rw [mul_comm 2, mul_assoc, two_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left h.le _)
  apply le_of_mul_le_mul_left _ hn
  calc
    _ ≤ (2*toll*x)^2 := by rw [← sq];gcongr
    _ = (2*toll)^2*x^2 := mul_pow ..
    _ ≤ _ := Nat.mul_le_mul_left _ hb
    _ = N*((2*toll)^2*30000*y) := by ring
    _ ≤ N*(2^124*y) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))

theorem density (hn : 2^240 ≤ r*H) (hh : (order (r*H)/80)^2 ≤ H) :
    r ≤ 2^124*(blocks H 1 r).card := by
  let k := order (r*H)/80
  have hk : 3 ≤ k := by
    have : 240 ≤ order (r*H) := Nat.le_log_of_pow_le (by decide) hn
    unfold k;omega
  have hp : 0 < r*H := by omega
  have hu : (2^k)^80 ≤ r*H := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)).trans
      (Nat.pow_log_le_self 2 hp.ne')
  have hm := cover_mass hk hu (by unfold k at *;omega) hh
  have he := entries_bound hk ((Nat.pow_le_pow_right (by positivity)
    (by decide : 40 ≤ 80)).trans hu) ((Nat.le_self_pow (by decide) k).trans hh)
  have ht := combine hp hm he
  rw [mul_left_comm,mul_comm H] at ht
  exact Nat.le_of_mul_le_mul_right ht (Nat.pos_of_mul_pos_left hp)

end
end A239428.Spread
