import Aligned
namespace FourSquareRefinement.Cornacchia

variable {n A B C a b d N h : ℤ}

theorem recover (hA : 0<A) (ha : A<n) (hD : 5 ≤ A*C-B^2)
    (hc : IsCoprime a b) (he : n=F A B C a b) :
    ∃ d N h : ℤ, Class n A B C d N h ∧
      (run n A B d N h = (a,b) ∨ run n A B d N h = (-a,-b)) := by
  have hn := hA.trans ha
  have hb : b ≠ 0 := by
    intro h
    rw [h] at hc he
    have hs := Int.isCoprime_iff_gcd_eq_one.mp hc
    rw [Int.gcd_zero_right] at hs
    have hz : a=1 ∨ a= -1 := by omega
    unfold F at he
    rcases hz with hz|hz <;> rw [hz] at he <;> linarith
  have hi := identity A B C a b
  rw [← he] at hi
  have hX := (smallFirst (by omega) hb hi).1
  obtain ⟨d,N,h,Y,j,cl,hy,hj⟩ := getClass hn hc he
  have hM := mul_pos hA cl.hN
  have hY : Y ≠ 0 := by intro e; rw [e,mul_zero] at hy; contradiction
  have hd : A*N ∣ (A*a+B*b)-(A*h+B*d)*Y := ⟨j,by rw [hy,hj]; ring⟩
  have hs := narrow hA hn hD cl.hd cl.prod (Y:=Y) (by rwa [← hy] : A*n=(A*a+B*b)^2+(A*C-B^2)*(d*Y)^2)
  obtain ⟨_,_,hv,hp⟩ := returned hM (mul_pos hA hn).le (cl.large hA ha) hs hX.le hY hd
  obtain ⟨hv',_,ht,hu⟩ := cl.run_eq hA ha
  let uv := pick (A*n) (A*N) (A*h+B*d)
  let st := run n A B d N h
  have ht' : st.2≠0 := ht.symm ▸ mul_ne_zero cl.hd.ne' hv'
  have hle : |st.2| ≤ |b| := by
    rw [ht,hy,abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  have he' : a*st.2=st.1*b := by
    apply mul_left_cancel₀ hA.ne'
    change (A*a+B*b)*uv.2=uv.1*Y at hp
    change A*st.1+B*st.2=uv.1 at hu
    rw [← hu,ht,hy] at hp
    rw [ht,hy]
    linear_combination d*hp
  refine ⟨d,N,h,cl,?_⟩
  exact (aligned hc ht' hle he').imp (fun p => Prod.ext p.1 p.2) (fun p => Prod.ext p.1 p.2)

end FourSquareRefinement.Cornacchia
