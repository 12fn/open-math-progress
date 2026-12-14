import D3
namespace A239428.Triangle
open Finset Lag Edge Scale

theorem mass {m n : ℕ} (hm : 33 ≤ m) (hn : 2^m ≤ n) (hn' : n < 2^(m+1)) :
    (8:ℤ)^(m+1) < 65536*((m:ℤ)+1)^4*T (2^(m+1)) n := by
  have hn₂ : 2^(m-1) ≤ n/2 := by
    rw [Nat.le_div_iff_mul_le (by decide),← pow_succ, Nat.sub_add_cancel (by omega)]
    exact hn
  have hh := half_mass (by omega : 32 ≤ m-1) hn₂
  rw [Nat.sub_add_cancel (by omega),Nat.div_div_eq_div_mul] at hh
  let R := (good 0 (n/4)).card
  have hs : (2:ℤ)^m < 64*((m:ℤ)+1)^2*R := by
    exact_mod_cast lt_of_lt_of_le hh (show 64*m^2*R ≤ 64*(m+1)^2*R by gcongr;omega)
  have hu : (2:ℤ)^m ≤ 2*((n/2+1:ℕ):ℤ) := by exact_mod_cast (show 2^m ≤ 2*(n/2+1) by omega)
  calc
    _ = 8*(2:ℤ)^m*((2:ℤ)^m)^2 := by
      rw [pow_succ,show (8:ℤ) = 2^3 by rfl,← pow_mul,mul_comm 3,pow_mul]
      ring
    _ < 8*(2:ℤ)^m*(64*((m:ℤ)+1)^2*R)^2 := by gcongr
    _ ≤ 8*(2*((n/2+1:ℕ):ℤ))*(64*((m:ℤ)+1)^2*R)^2 := by gcongr
    _ = 65536*((m:ℤ)+1)^4*(((n/2+1:ℕ):ℤ)*(R:ℤ)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (top hn') (by positivity)

end A239428.Triangle
