import RelClasses
open Finset OMA.S_oeis_a268298
namespace A268298

def fiveA (x y : ℕ) := (5*y).choose (x-1)

lemma five_error {x y : ℕ} (hx : 2000 ≤ x) (hl : x≤y) (hu : y<5*x) :
    100*(x*y).choose 4 < fiveA x y := by
  have hh {n : ℕ} (hn : 2000 ≤ n) : 100*(5*n^2)^4 < 5^(n-1) := by
    induction n,hn using Nat.le_induction with
    | base => decide +kernel
    | succ n hn ih =>
      rw [show n+1-1=n-1+1 by omega,pow_succ]
      apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right ih (by decide : 0<5))
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hn
      ring_nf
      gcongr <;> omega
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 100 ((Nat.choose_le_pow _ _).trans
    (Nat.pow_le_pow_left (by nlinarith : x*y≤5*x^2) _))) ((hh hx).trans_le ?_)
  unfold fiveA
  simpa using (bin_lower_nat (n:=5*y) (k:=x-1) (a:=5) (b:=1) (by omega))

lemma five_step {x y : ℕ} (hx : 2000 ≤ x) (hl : x≤y) (hu : 5*y ≤ 6*x) :
    51*fiveA (y+1) x * fiveA x y ≥ 52*fiveA y x * fiveA x (y+1) := by
  have h := binom_iter_hi (n:=5*y) (k:=x-1) (x:=4) (y:=5) (by omega) 5 (by intro i hi;omega)
  have h1 : 4^5*fiveA x (y+1) ≤ 5^5*fiveA x y := by
    unfold fiveA;rw [mul_add,mul_one];exact h
  have h2 : fiveA (y+1) x*y=fiveA y x*(5*x-y+1) := by
    have h' := Nat.choose_succ_right_eq (5*x) (y-1)
    rw [show 5*x-(y-1)=5*x-y+1 by omega,show y-1+1=y by omega] at h'
    simpa only [fiveA,Nat.add_sub_cancel] using h'
  apply (Nat.mul_le_mul_left_iff (by omega : 0 < 4^5*y)).mp
  calc
    _ = 52*y*fiveA y x*(4^5*fiveA x (y+1)) := by ring
    _ ≤ 52*y*fiveA y x*(5^5*fiveA x y) := Nat.mul_le_mul_left _ h1
    _ = (52*y*5^5)*(fiveA y x*fiveA x y) := by ring
    _ ≤ (51*4^5*(5*x-y+1))*(fiveA y x*fiveA x y) := by exact Nat.mul_le_mul_right _ (by omega)
    _ = _ := by
      rw [show 4^5*y*(51*fiveA (y+1) x*fiveA x y) =
        51*4^5*(fiveA (y+1) x*y)*fiveA x y by ring,h2];ring

lemma five_early {x y : ℕ} (hx : 2000 ≤ x) (hl : x<y) (hu : 5*y ≤ 6*x) :
    51*fiveA y x ≥ 52*fiveA x y := by
  induction y,hl using Nat.le_induction with
  | base =>
    have h := five_step hx le_rfl (by omega)
    rw [mul_right_comm 52] at h
    exact (Nat.mul_le_mul_right_iff (show 0 < fiveA x x from Nat.choose_pos (by omega))).mp h
  | succ y hl ih =>
    have h := five_step hx (by omega : x≤y) (by omega)
    have hi : fiveA x y ≤ fiveA y x := by have := ih (by omega);omega
    rw [mul_right_comm 52] at h
    apply (Nat.mul_le_mul_right_iff (show 0 < fiveA x y from Nat.choose_pos (by omega))).mp
    exact (Nat.mul_le_mul_left _ hi).trans h
