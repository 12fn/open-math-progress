import Parallel
namespace FourSquareRefinement.Cornacchia

def F (A B C a b : ℤ) := A*a^2+2*B*a*b+C*b^2

structure Class (n A B C d N h : ℤ) : Prop where
  hd : 0 < d
  hN : 0 < N
  prod : n=d*N
  divisor : d ∣ A
  lower : 0 ≤ h
  upper : h<N
  root : n ∣ F A B C h d

lemma primitive {n : ℕ} {A B C a b : ℤ} (hs : Squarefree n) (he : (n:ℤ)=F A B C a b) :
    IsCoprime a b := by
  let g := Int.gcd a b
  obtain ⟨s,hs'⟩ := Int.gcd_dvd_left a b
  obtain ⟨t,ht⟩ := Int.gcd_dvd_right a b
  have hd : g*g ∣ n := by
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_mul,he]
    refine ⟨F A B C s t,?_⟩
    change a=(g:ℤ)*s at hs'
    change b=(g:ℤ)*t at ht
    rw [hs',ht]; unfold F; ring
  exact Int.isCoprime_iff_gcd_eq_one.mpr (Nat.isUnit_iff.mp (hs g hd))

lemma gcdSplit (b n : ℤ) (hn : 0<n) :
    ∃ d N Y : ℤ, 0 < d ∧ 0 < N ∧ n=d*N ∧ b=d*Y ∧ IsCoprime Y N := by
  obtain ⟨N,hN⟩ := Int.gcd_dvd_right b n
  obtain ⟨Y,hY⟩ := Int.gcd_dvd_left b n
  have hd : 0 < (Int.gcd b n : ℤ) := by exact_mod_cast Int.gcd_pos_of_ne_zero_right b hn.ne'
  refine ⟨_,N,Y,hd,pos_of_mul_pos_right (hN ▸ hn) hd.le,hN,hY,?_⟩
  obtain ⟨x,y,hxy⟩ : ∃ x y : ℤ, (Int.gcd b n : ℤ)=b*x+n*y :=
    ⟨_,_,Int.gcd_eq_gcd_ab _ _⟩
  refine ⟨x,y,?_⟩
  apply mul_left_cancel₀ hd.ne'
  linear_combination -hxy - x*hY - y*hN

end FourSquareRefinement.Cornacchia
