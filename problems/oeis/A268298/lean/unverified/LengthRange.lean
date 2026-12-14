import LengthNine
open Finset OMA.S_oeis_a268298
namespace A268298

theorem length_window {k M A B s : ℕ} (hM : 1 < M) (ho : Odd M) (h3 : ¬3 ∣ M)
    (hA : 0 < A) (hB : A ≤ B) (h : ∀ q : ℕ, q.Prime → q ∣ M → A ≤ q ∧ q ≤ B)
    (hn : M.primeFactorsList.length ≤ 2*s+2) (hg : 9*B^s ≤ A^(s+1))
    (he : a (3^k*M)=1) :
    ∃ i j : ℕ, i+j=M.primeFactorsList.length ∧
      2*A^i < 3*(3^(k+1)*B^j) ∧ 2*(3^(k+1)*A^j) < 3*B^i := by
  let t := 3^(k+1)
  have ht : 0 < t := by dsimp [t];positivity
  rcases odd_nine hM ho h3 he with ⟨f,g,hf,hg',hfg,h1,h2⟩|⟨x,z,hx,hz,hx1,h1,h2,h3'⟩
  · obtain ⟨h0,ha,hb,hc,hd⟩ := factor_lengths (by omega) hg' hfg h
    have := Nat.mul_le_mul_left (3^(k+1)) hc
    have := Nat.mul_le_mul_left (3^(k+1)) hd
    exact ⟨_,_,h0,by omega,by omega⟩
  obtain ⟨y,hy⟩ := hx
  obtain ⟨w,hw⟩ := hz
  have hy0 := Nat.pos_of_mul_pos_left (by omega : 0 < x*y)
  have hw0 := Nat.pos_of_mul_pos_left (by omega : 0 < z*w)
  have hx0 : 0 < x := by omega
  have hz0 := Nat.pos_of_mul_pos_right (by omega : 0 < z*w)
  have hxy : x < 3^(k+1)*y := by rw [hy] at h1;nlinarith
  have hzw : 3^(k+1)*w < z := by rw [hw] at h2;nlinarith
  have hxz : x < z := by nlinarith
  have hyw : y < 9*w := by
    apply (Nat.mul_lt_mul_left hx0).mp
    rw [← hy,hw]
    nlinarith [Nat.mul_lt_mul_of_pos_right h3' hw0]
  have hwy : w < y := by
    apply (Nat.mul_lt_mul_left hx0).mp
    rw [← hy,hw]
    exact Nat.mul_lt_mul_of_pos_right hxz hw0
  obtain ⟨h0,hx,hx',hy',hy''⟩ := factor_lengths hx0 hy0 hy.symm h
  obtain ⟨h0',hz,hz',hw',hw''⟩ := factor_lengths hz0 hw0 hw.symm h
  have hh := close_lengths hA hB hg (h0.le.trans hn) (h0.trans h0'.symm)
    hx hx' hy' hy'' hz hz' hw' hw'' (by omega) h3' hyw (by omega)
  have hh' : y.primeFactorsList.length=w.primeFactorsList.length := by omega
  rw [← hh] at hz'
  rw [← hh'] at hw'
  have := Nat.mul_le_mul_left (3^(k+1)) hy''
  have := Nat.mul_le_mul_left (3^(k+1)) hw'
  exact ⟨_,_,h0,by omega,by omega⟩
