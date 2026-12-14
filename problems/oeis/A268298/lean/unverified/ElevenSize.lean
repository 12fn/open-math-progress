import FiveFinish
open Finset OMA.S_oeis_a268298
namespace A268298

def elevenA (x y : ℕ) := (11*y).choose (x-1)

lemma eleven_error {x y : ℕ} (hx : 2187 ≤ x) (hl : x≤y) (hu : y<11*x) :
    2*(x*y).choose 10 < elevenA x y := by
  have hh {n : ℕ} (hn : 2187 ≤ n) : 2*(11*n^2)^10 < 5^(n-1) := by
    induction n,hn using Nat.le_induction with
    | base => decide +kernel
    | succ n hn ih =>
      rw [show n+1-1=n-1+1 by omega,pow_succ 5]
      apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right ih (by decide : 0<5))
      have hn' : 20*(n+1) ≤ 21*n := by omega
      apply (Nat.mul_le_mul_left_iff (by decide : 0 < 20^20)).mp
      have hh := Nat.pow_le_pow_left hn' 20
      rw [mul_pow,mul_pow] at hh
      have ht := hh.trans (Nat.mul_le_mul_right _ (by decide +kernel : 21^20 ≤ 20^20*5))
      rw [mul_pow 11,mul_pow 11,← pow_mul,← pow_mul]
      norm_num only [show 2*10=20 by decide]
      linarith only [ht]
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 ((Nat.choose_le_pow _ _).trans
    (Nat.pow_le_pow_left (by nlinarith : x*y≤11*x^2) _))) ((hh hx).trans_le ?_)
  unfold elevenA
  simpa using (bin_lower_nat (n:=11*y) (k:=x-1) (a:=5) (b:=1) (by omega))

lemma eleven_step {x y : ℕ} (hx : 2187 ≤ x) (hl : x≤y) (hu : y ≤ 2*x) :
    2*elevenA (y+1) x * elevenA x y ≥ 3*elevenA y x * elevenA x (y+1) := by
  have h := binom_iter_hi (n:=11*y) (k:=x-1) (x:=10) (y:=11) (by omega) 11 (by intro i hi;omega)
  have h1 : 10^11*elevenA x (y+1) ≤ 11^11*elevenA x y := by
    unfold elevenA;rw [mul_add,mul_one];exact h
  have h2 : elevenA (y+1) x*y=elevenA y x*(11*x-y+1) := by
    have h' := Nat.choose_succ_right_eq (11*x) (y-1)
    rw [show 11*x-(y-1)=11*x-y+1 by omega,show y-1+1=y by omega] at h'
    simpa only [elevenA,Nat.add_sub_cancel] using h'
  apply (Nat.mul_le_mul_left_iff (by omega : 0 < 10^11*y)).mp
  calc
    _ = 3*y*elevenA y x*(10^11*elevenA x (y+1)) := by ring
    _ ≤ 3*y*elevenA y x*(11^11*elevenA x y) := Nat.mul_le_mul_left _ h1
    _ = (3*y*11^11)*(elevenA y x*elevenA x y) := by ring
    _ ≤ (2*10^11*(11*x-y+1))*(elevenA y x*elevenA x y) := by exact Nat.mul_le_mul_right _ (by omega)
    _ = _ := by
      rw [show 10^11*y*(2*elevenA (y+1) x*elevenA x y) =
        2*10^11*(elevenA (y+1) x*y)*elevenA x y by ring,h2];ring

lemma eleven_early {x y : ℕ} (hx : 2187 ≤ x) (hl : x<y) (hu : y ≤ 2*x) :
    2*elevenA y x ≥ 3*elevenA x y := by
  induction y,hl using Nat.le_induction with
  | base =>
    have h := eleven_step hx le_rfl (by omega)
    rw [mul_right_comm 3] at h
    exact (Nat.mul_le_mul_right_iff (show 0 < elevenA x x from Nat.choose_pos (by omega))).mp h
  | succ y hl ih =>
    have h := eleven_step hx (by omega : x≤y) (by omega)
    have hi : elevenA x y ≤ elevenA y x := by have := ih (by omega);omega
    rw [mul_right_comm 3] at h
    apply (Nat.mul_le_mul_right_iff (show 0 < elevenA x y from Nat.choose_pos (by omega))).mp
    exact (Nat.mul_le_mul_left _ hi).trans h
