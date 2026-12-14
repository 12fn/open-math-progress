import AnyFinish
open Finset OMA.S_oeis_a268298
namespace A268298

lemma square_base {g : ℕ} (hg : 0 < g) :
    27^g ≤ 3*(3*g+1)*(3*g).choose (g-1)*4^g := by
  have hh := wt_lower (n:=3*g) (k:=g) (by decide : 0 < 1) (by decide : 0 < 2)
    (by omega) (by omega) (by omega)
  rw [one_pow,mul_one,show 3*g-g=2*g by omega,pow_mul 2,pow_mul (1+2)] at hh
  have hw := choose_prev_lower (c:=3) hg (by omega : g≤3*g) (by omega)
  apply hh.trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hw)).trans
  exact le_of_eq (by change (3*g+1)*(3*(3*g).choose (g-1)*4^g)=_;ring)

lemma square_early_weight {x : ℕ} (hx : 100 ≤ x) :
    9*(25*(x+2)).choose (3*(x+2)) < (15*x).choose (5*x-1) := by
  have hh := weight_upper (n:=25*(x+2)) (k:=3*(x+2)) (a:=3) (b:=22) (d:=1)
    (p:=x+2) (c:=9635) (by decide) (by decide) (by decide) (by omega) (by omega)
    (by omega) (by decide +kernel)
  have hl := weight_lower (n:=15*x) (k:=5*x) (a:=5) (b:=10) (d:=1)
    (p:=x) (c:=14012) (by decide) (by decide) (by decide) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by decide +kernel)
  have hw := choose_prev_lower (c:=4) (by omega : 0 < 5*x) (by omega : 5*x≤15*x) (by omega)
  have h := exp_poly (k:=15) (c:=9*4*10*9635^2) (a:=9635) (b:=14012)
    (by decide : 0 < 100) (by decide) hx (by decide +kernel) (by decide)
  have h1 := (h.trans_le hl).trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw))
  apply (Nat.mul_lt_mul_left (by positivity : 0 < 4*10*(15*x+1))).mp
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 9 hh)).trans_lt ?_
  rw [pow_add]
  convert! h1 using 1 <;> ring

lemma square_far_weight {g : ℕ} (hg : 500 ≤ g) :
    3*(2*g)*2^(5*g/2) < (3*g).choose (g-1) := by
  have h2 : 2^(5*g/2) ≤ 6^g := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
    rw [← pow_mul,← pow_mul 6,mul_comm g 2,pow_mul 6]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show 5*g/2*2 ≤ 5*g by omega)).trans
      (by rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _)
  have h3 := exp_poly (a:=24) (b:=25) (c:=3) (k:=2) (by decide : 0 < 500)
    (by decide) hg (by decide +kernel) (by decide)
  have h4 := exp_poly (a:=25) (b:=27) (c:=3) (k:=3) (by decide : 0 < 500)
    (by decide) hg (by decide +kernel) (by decide)
  have h := ((Nat.mul_le_mul_left (3*(3*g+1)) h3.le).trans_lt h4).trans_le (square_base (by omega : 0<g))
  apply (Nat.mul_lt_mul_left (by positivity : 0 < 3*(3*g+1)*4^g)).mp
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega : 3*(2*g) ≤ 3*(2*g+1)) h2)) ?_
  rw [show (24:ℕ)=4*6 by decide,mul_pow] at h
  convert! h using 1 <;> ring

lemma square_early {g : ℕ} (hg : 500 ≤ g) :
    9*mag (3*g^2) (3*g/5) < (3*g).choose (g-1) := by
  let x := g/5
  let m := 3*g/5
  have hx : 100 ≤ x := by unfold x;omega
  have hm : 0 < m := by unfold m;omega
  have hh : 3*g^2/m ≤ 25*(x+2) := by
    apply Nat.div_le_of_le_mul
    have h1 : 5*g+25 ≤ 25*(x+2) := by unfold x;omega
    have h2 : 3*g ≤ 5*m+4 := by unfold m;omega
    nlinarith [Nat.mul_le_mul_left g h2,Nat.mul_le_mul_right m h1]
  have hl : (15*x).choose (5*x-1) ≤ (3*g).choose (g-1) := by
    unfold x
    refine le_trans (Nat.choose_le_choose _ ?_) (bin_monotone_half ?_ ?_) <;> omega
  apply lt_of_le_of_lt _ ((square_early_weight hx).trans_le hl)
  refine Nat.mul_le_mul_left 9 ((Nat.choose_le_choose _ hh).trans (bin_monotone_half ?_ ?_))
  · dsimp [x,m];omega
  omega
