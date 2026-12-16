import HarmonicAlg
open Finset OMA.S_oeis_a268298
namespace A268298

lemma odd_top_length {p k r w L : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (ho : Odd p)
    (hc : p ≡ 2 [MOD 3]) (hr : 1 < r) (ht : 27*p^(r-1) ≤ 3^(k+1))
    (hu : 3^(k+1) < p^r) (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1)
    (hL : 0 < L) (hL' : L ≤ 68) (hn : r=3^w*(2*L+1)) :
    L=8 ∨ L=23 ∨ L=25 ∨ L=66 := by
  have hw0 : 0 < 3^w := by positivity
  have heq : r=2*3^w*L+3^w := by rw [hn];ring
  obtain ⟨h1,h2⟩ := three_two_period hp.one_lt hc
  have h := harmonic_front (w:=w) (u:=2*3^w) hp hp3 ho (by decide) h1 h2
    rfl hL hL' (by omega) ht (by rw [mul_add,mul_one];omega) hr he
  let t := 3^(k+1)
  let y := -((p:ℤ)^(3^w))
  have ht0 : 2 < t := by dsimp [t];rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  have hyn : (p:ℤ)^r = -y^(2*L+1) := by
    dsimp [y]
    rw [Odd.neg_pow (show Odd (2*L+1) from ⟨L,rfl⟩),neg_neg,← pow_mul,← hn]
  have hy2 : (p:ℤ)^(2*3^w*harmonicBase)=(y^2)^harmonicBase := by
    dsimp [y]
    rw [neg_sq,← pow_mul,← pow_mul]
    ring
  have hy : y ≡ 1 [ZMOD 3] := by
    have hy' : (p:ℤ) ≡ -1 [ZMOD 3] := by
      have hx : (p:ℤ) ≡ 2 [ZMOD 3] := by exact_mod_cast hc
      exact hx.trans (by decide)
    have ho' : Odd (3^w) := (by decide : Odd 3).pow
    simpa only [y,ho'.neg_one_pow,neg_neg] using (hy'.pow (3^w)).neg
  obtain ⟨z,hz,hf⟩ := rear_top (d:=p^r) (k:=k)
  have hv : (p^r+1)/3^(k+1)=1 := Nat.div_eq_of_lt_le (by omega) (by dsimp [t] at ht0;omega)
  rw [hv,Nat.cast_one] at hz
  rw [Nat.cast_pow p,hyn,neg_add_eq_sub] at hf
  rw [hy2,hyn,neg_mul_neg] at h
  have hy' : y ≠ 1 := by
    dsimp [y]
    have : (0:ℤ) ≤ (p:ℤ)^(3^w) := by positivity
    omega
  exact odd_harmonic_check hL hL'
    (odd_endpoint_algebra (by omega) hy hy' (by positivity) hz hf h)
