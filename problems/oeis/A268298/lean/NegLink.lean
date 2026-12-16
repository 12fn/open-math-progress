import NegEdge
open Finset OMA.S_oeis_a268298
namespace A268298


lemma dy_interior_dvd {p u i : ℕ} (hp : p.Prime) (hp4 : p%4=3)
    (h3 : ¬3 ∣ p*2^(u+2*i+2)) (he : a (p*2^(u+2*i+2))=1)
    (hb : (2:ℤ)^(u+2+i) ∣ boundary 2 (u+2*i+2) 3 p) :
    (2:ℤ)^(u+2) ∣ interior 2 u 3 p := by
  have ho : Odd p := Nat.odd_iff.mpr (by omega)
  have hh := boundary_obstruction (k:=0) Nat.prime_two (Nat.coprime_two_right.mpr ho)
    hp.pos h3 (by simpa using he)
  norm_num at hh
  have hm := (dvd_add_left hb).mp hh
  rw [Nat.add_comm (u+2),pow_add,mul_dvd_mul_iff_left (by positivity : (2:ℤ)^i ≠ 0)] at hm
  exact hm

theorem dy_digits {p s m : ℕ} (hp : p.Prime) (hp4 : p%4=3)
    (h3 : ¬3 ∣ p*2^(2*s)) (he : a (p*2^(2*s))=1) (hm : m ≤ s)
    (hb : (2:ℤ)^(s+m) ∣ boundary 2 (2*s) 3 p) (hf : 3*2^(2*m-2) < p) :
    2^(2*m) ∣ p+1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hm0 : m=0
    · subst m
      norm_num
      omega
    rw [show 2*(m+1)-2=2*m by omega] at hf
    obtain ⟨c,hc⟩ := ih (by omega) (dvd_trans (pow_dvd_pow _ (by omega)) hb)
      (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2)
        (by omega : 2*m-2≤2*m))) hf)
    let i := s-(m+1)
    have hh : 2*m+2*i+2=2*s := by unfold i;omega
    have hd := dy_interior_dvd (u:=2*m) (i:=i) hp hp4 (by rw [hh];exact h3)
      (by rw [hh];exact he) (by rw [hh,show 2*m+2+i=s+(m+1) by unfold i;omega];exact hb)
    rw [Nat.mul_succ]
    exact twoDelta_force (by omega : 2≤2*m) hc ((dy_interior hp hf).dvd_iff.mp hd)

