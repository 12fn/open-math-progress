import Bundle2
namespace A239428.Scale
open OMA.S_oeis_a239428 Nat Finset

theorem half_mass {m n : ℕ} (hm : 32 ≤ m) (hn : 2^m ≤ n) :
    2^(m+1) < 64*(m+1)^2*(good 0 (n/2)).card := by
  let j := m/2
  have hj : 16 ≤ j := by unfold j; omega
  have he : 2*j ≤ m := by unfold j; omega
  have hu : m ≤ 2*j+1 := by unfold j; omega
  let b := 2^(2*j-9)
  have hb : 512*b = 2^(2*j) := by
    unfold b
    rw [show 512 = 2^9 by decide, ← pow_add, Nat.add_sub_of_le (by omega)]
  have hN := (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans hn
  let R := (good 0 (n/2)).card
  have hs : 2^(2*j) ≤ 16*(2*j)^2*R := by
    have hd := dyadic_mass hj hb
    rw [hb] at hd
    apply le_trans hd
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro k hk
    obtain ⟨h,hg⟩ := mem_filter.mp hk
    obtain ⟨hl,hr⟩ := mem_Ioc.mp h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hg⟩
  have hr : 0 < R := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hs)
  calc
    _ ≤ 2^(2*j+2) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 4*2^(2*j) := by rw [pow_add]; ring
    _ ≤ 4*(16*(2*j)^2*R) := Nat.mul_le_mul_left _ hs
    _ = 64*(2*j)^2*R := by ring
    _ < 64*(m+1)^2*R := by gcongr; omega

end A239428.Scale
