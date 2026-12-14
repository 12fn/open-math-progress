import FiveFinish
open Finset OMA.S_oeis_a268298
namespace A268298

lemma eleven_asc {n i j : ℕ} (hi : i≤j) (hj : i+j≤n) :
    n.choose i ≤ n.choose j := by
  have aux {b : ℕ} (h1 : i≤b) (h2 : 2*b≤n) : n.choose i ≤ n.choose b := by
    induction b,h1 using Nat.le_induction with
    | base => exact le_rfl
    | succ b hb ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases h : 2*j≤n
  · exact aux hi h
  rw [← Nat.choose_symm (by omega : j≤n)]
  exact aux (by omega) (by omega)

lemma eleven_window {x y k d a b L U v : ℕ} (hx : 2187 ≤ x) (hl : x<y) (hk : k≤y-1)
    (hy : k+(y-1)≤11*x) (hd : 0<d) (ha : 0<a) (hb : 0<b) (hv : 0<v)
    (hkd : k*d=a*x) (hab : a+b=11*d) (hvy : 11*y≤(1+v)*x)
    (hw : L^d*(a^a*b^b) ≤ (a+b)^(a+b))
    (hw' : (1+v)^(1+v) ≤ U^1*(1^1*v^v))
    (hL : 0<L) (h0 : b*(11*2187+1)*U^2187 < L^2187) (h1 : 2188*U ≤ 2187*L) :
    (11*y).choose (x-1) < (11*x).choose (y-1) := by
  have hkn : k ≤ 11*x := by omega
  have he : (11*x-k)*a = k*b := by
    rw [Nat.sub_mul]
    apply Nat.sub_eq_of_eq_add
    nlinarith [congrArg (k*·) hab]
  have hb1 := weight_lower (c:=L) hd ha hb hkd hkn (by rw [hab];exact le_of_eq (by ring))
    (by rw [hab];nlinarith) (by rw [add_mul];omega) (by rw [he,add_mul];omega) hw
  have hb2 := weight_upper (p:=x) (c:=U) (by decide : 0<1) (by decide : 0<1) hv
    (by omega : x*1=1*x) (by omega : x ≤ 11*y) (by omega) hw'
  have hA := choose_prev_upper (c:=1) (by omega : 0<x) (by omega : x≤11*y) (by omega)
  rw [one_mul] at hA
  have he' := exp_poly (by decide : 0<2187) hL hx h0 h1
  apply (Nat.mul_lt_mul_left (by positivity : 0<b*(11*x+1))).mp
  refine (Nat.mul_le_mul_left _ (hA.trans hb2)).trans_lt (he'.trans_le (hb1.trans ?_))
  rw [mul_comm _ b,← mul_assoc]
  exact Nat.mul_le_mul_left _ (eleven_asc hk hy)

lemma eleven_mid {x y : ℕ} (hx : 2187 ≤ x) (h27 : 27 ∣ x) (hl : 2*x<y) (hu : 11*y≤96*x) :
    (11*y).choose (x-1) < (11*x).choose (y-1) := by
  by_cases h : y≤3*x
  · exact eleven_window (k:=2*x) (a:=2) (b:=9) (d:=1) (v:=32) (L:=184) (U:=89)
      hx (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by decide) (by omega) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide)
  exact eleven_window (k:=61*(x/27)) (a:=61) (b:=236) (d:=27) (v:=95) (L:=266) (U:=260)
    hx (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by decide) (by omega) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide)

lemma eleven_high {x y : ℕ} (hx : 2187 ≤ x) (h27 : 27 ∣ x) (hl : 44*x≤5*y) (hu : y<11*x) :
    2*(11*x).choose (y-1) < (11*y).choose (x-1) := by
  have h := weight_lower (n:=96*x) (k:=x) (a:=1) (b:=95) (d:=1) (c:=259) (p:=x)
    (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by decide +kernel)
  have hh := weight_upper (n:=11*x) (k:=20*(x/9)) (a:=20) (b:=79) (d:=9) (c:=254) (p:=x)
    (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by decide +kernel)
  have hb : (11*x).choose (y-1) ≤ 254^x := by
    rw [← Nat.choose_symm (by omega : y-1≤11*x)]
    exact (eleven_asc (by omega) (by omega)).trans hh
  have ha : 259^x ≤ 95*96*(96*x+1)*(11*y).choose (x-1) := by
    have h1 := choose_prev_lower (c:=96) (by omega : 0<x) (by omega : x≤96*x) (by omega)
    have h2 := (Nat.choose_le_choose (x-1) (by omega : 96*x≤11*y))
    apply h.trans
    convert! Nat.mul_le_mul_left ((96*x+1)*95) (h1.trans (Nat.mul_le_mul_left 96 h2)) using 1 <;> ring
  have he := exp_poly (a:=254) (b:=259) (c:=95*96*2) (k:=96) (by decide : 0<2187)
    (by decide) hx (by decide +kernel) (by decide)
  apply (Nat.mul_lt_mul_left (by positivity : 0 < 95*96*(96*x+1))).mp
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hb)) ?_
  convert! he.trans_le ha using 1
  ring
