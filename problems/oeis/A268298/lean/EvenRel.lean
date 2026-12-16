import RelRow
open Finset OMA.S_oeis_a268298
namespace A268298


lemma even_rel_endpoint {p t s v j : ℕ} (hp : p.Prime) (ht : 1<t) (hv : t=1+p^s*v)
    (hj : j ≤ 2*s) (hu : t ≤ p^(2*s-j)+1) :
    F (p^(2*s)) t * (v:ℤ) ≡ -((p:ℤ)^s) [ZMOD (p:ℤ)^(s+j+1)] := by
  have hp0 := hp.pos
  have hh := rel_down_pow hp (by positivity : 0 < p^j) (dvd_refl (p^j)) (t-2) (2*s-j)
  rw [← pow_add,Nat.add_sub_of_le hj,Nat.div_eq_of_lt (by omega : t-2<p^(2*s-j)),
    show t-2+1=t-1 by omega,show F (p^j-1) (0+1)=1 by simp [F]] at hh
  have h := hh.modEq (b:=0) hp (by simp)
  have heq := F_mul (by positivity : 0 < p^(2*s)) ht
  change F (p^(2*s)) t * (↑(t-1) : ℤ) = -(↑(p^(2*s) : ℕ)*F (p^(2*s)-1) (t-1)) at heq
  conv_lhs at heq => rw [show t-1=p^s*v by omega,Nat.cast_mul,Nat.cast_pow]
  rw [Nat.cast_pow,two_mul,pow_add (p:ℤ)] at heq
  have h1 : F (p^(2*s)) t * (v:ℤ) = -((p:ℤ)^s * F (p^(2*s)-1) (t-1)) := by
    apply mul_left_cancel₀ (by positivity : (p:ℤ)^s ≠ 0)
    rw [two_mul]
    linear_combination heq
  rw [h1,add_assoc s,pow_add _ s]
  simpa only [mul_one,Nat.add_zero] using (h.mul_left' (c:=(p:ℤ)^s)).neg

