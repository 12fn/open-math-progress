import DyClass
open Finset OMA.S_oeis_a268298
namespace A268298

theorem dy_digits_odd {p s m : ℕ} (hp : p.Prime) (hp8 : p%8=7)
    (h3 : ¬3 ∣ p*2^(2*s+1)) (he : a (p*2^(2*s+1))=1) (hm : m ≤ s)
    (hb : (2:ℤ)^(s+m+1) ∣ boundary 2 (2*s+1) 3 p) (hf : 3*2^(2*m-1) < p) :
    2^(2*m+1) ∣ p+1 := by
  induction m with
  | zero => norm_num;omega
  | succ m ih =>
    by_cases hm0 : m=0
    · subst m
      norm_num
      omega
    rw [show 2*(m+1)-1=2*m+1 by omega] at hf
    obtain ⟨c,hc⟩ := ih (by omega) (dvd_trans (pow_dvd_pow _ (by omega)) hb)
      (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2)
        (by omega : 2*m-1≤2*m+1))) hf)
    let i := s-(m+1)
    have hh : 2*m+1+2*i+2=2*s+1 := by unfold i;omega
    have hd := dy_interior_dvd (u:=2*m+1) (i:=i) hp (by omega) (by rw [hh];exact h3)
      (by rw [hh];exact he) (by rw [hh,show 2*m+1+2+i=s+(m+1)+1 by unfold i;omega];exact hb)
    rw [show 2*(m+1)+1=2*m+1+2 by omega]
    exact twoDelta_force (by omega : 2≤2*m+1) hc ((dy_interior hp hf).dvd_iff.mp hd)

lemma dy_mod_odd (s : ℕ) : 2^(2*s+1) % 3 = 2 := by
  rw [pow_succ]
  have := dy_mod_three s
  omega
