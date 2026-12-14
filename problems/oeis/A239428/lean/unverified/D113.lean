import D112
namespace A239428.Frequent
open OMA.S_oeis_a239428 Finset Batch Explicit
open Triple (order)
open scoped Classical
variable {n m u v G : ℕ}

structure Enough (n u v : ℕ) : Prop where
  total : u+v=n
  first : n ≤ 51*(order n+2)^2*(group u).card
  second : n ≤ 200*(order n+2)^2*(group v).card
  product : 8*n ≤ (group u).card*(group v).card

theorem large_scale (hm : 36 ≤ m) : 8*51^2*(m+2)^4 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide +kernel
  | succ m hm ih =>
    rw [pow_succ 2]
    have hh : (m+1+2)^4 ≤ 2*(m+2)^4 := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hm
      ring_nf
      omega
    linarith

theorem balanced (hn : 2^36 ≤ n) : Enough n (n/2) (n-n/2) := by
  have hh : 36 ≤ order n := Nat.le_log_of_pow_le (by decide) hn
  have hp : 2^order n ≤ n := Nat.pow_log_le_self _ (by omega)
  let G := order n+2
  have hv (x : ℕ) (hx : n/2 ≤ x) (hu : x ≤ n) :
      n ≤ 51*G^2*(group x).card := by
    have hl : 2^23 ≤ x := by omega
    have he := group_le hl hu
    change x ≤ 25*G^2*(group x).card at he
    linarith only [he,show 25*n ≤ 51*x by omega]
  have h₁ := hv (n/2) le_rfl (by omega)
  have h₂ := hv (n-n/2) (by omega) (by omega)
  refine ⟨by omega,h₁,h₂.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))),?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 51^2*G^4)
  have hc : 8*51^2*G^4 ≤ n := (large_scale hh).trans hp
  linarith only [Nat.mul_le_mul_right n hc,Nat.mul_le_mul h₁ h₂]

theorem intermediate (hn : 2^25 ≤ n) (hu : n < 2^36) :
    Enough n (n-8385361) 8385361 := by
  have hlo : 25 ≤ order n := Nat.le_log_of_pow_le (by decide) hn
  have hhi : order n < 36 := Nat.log_lt_of_lt_pow (by omega) hu
  have h₁ := group_le (by omega : 2^23 ≤ n-8385361) (Nat.sub_le n _)
  have h₂ := tail_part
  have h₃ : 27^2 ≤ (order n+2)^2 := Nat.pow_le_pow_left (by omega) _
  have h₄ : (order n+2)^2 ≤ 37^2 := Nat.pow_le_pow_left (by omega) _
  have he : n ≤ 34*(order n+2)^2*(group (n-8385361)).card := by
    linarith only [h₁,show 25*n ≤ 34*(n-8385361) by omega]
  refine ⟨by omega,he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))),?_,?_⟩
  · exact le_trans (by omega : n ≤ 200*27^2*488667)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₃) h₂)
  · linarith only [he,Nat.mul_le_mul_right (group (n-8385361)).card h₄,
      Nat.mul_le_mul_left (group (n-8385361)).card h₂,Nat.zero_le (group (n-8385361)).card]

end A239428.Frequent
