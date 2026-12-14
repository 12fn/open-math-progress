import R6h
open OMA.S_oeis_a262954
namespace A262954
namespace SquareSlice
open Finset DivSum
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b x y z u v d w s t : ℕ}

def extra (n : ℕ) := 1 < (atX n 0).ncard

theorem of_extra (h : extra n) : GoalAt n := by
  have hu := sum_atX n {0}
  rw [sum_singleton] at hu
  unfold extra at h
  exact ⟨fun _ => by omega,fun _ => by omega⟩

theorem parity (he : 8*n+1=u^2) : u%2=1 := by have := square_cases u;omega

theorem trivial_pair (hu : 1 < u) (he : 8*n+1=u^2) : P n 0 (u/2) :=
  p_of_odd (z:=0) (Nat.odd_iff.mpr (parity he)) (by have := parity he;omega)
    (by simpa using he)

theorem second (he : 8*n+1=u^2) (hv : 1 < v) (hz : 0 < z)
    (ht : u^2 = v^2+8*z^2 ∨ u^2 = v^2+64*z^2) : extra n := by
  have hm : v < u := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    have : 0 < z^2 := by positivity
    omega
  have h₁ := parity he
  have h₂ : v%2=1 := by have := square_cases v;omega
  have hp : P n 0 (v/2) := by
    obtain ⟨y,rfl⟩ := Nat.odd_iff.mpr h₂
    rw [show (2*y+1)/2=y by omega]
    refine ⟨by omega,z,?_⟩
    have hh := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self y)
    rcases ht with ht|ht
    · left;nlinarith
    · right;nlinarith
  exact (Set.one_lt_ncard (atX_fin n 0)).mpr
    ⟨u/2,trivial_pair (hv.trans hm) he,v/2,hp,by omega⟩

theorem scale (he : 8*n+1=u^2) (hd : m ∣ u) (hv : 0 < v) (hz : 0 < z)
    (hv' : v = 1 → m < u) (ht : m^2 = v^2+8*z^2 ∨ m^2 = v^2+64*z^2) : extra n := by
  have hu : 0 < u := by have := parity he; omega
  obtain ⟨k,hk⟩ := hd
  have hk' : 0 < k := by rw [hk] at hu;exact Nat.pos_of_mul_pos_left hu
  apply second he (v := v*k) (z := z*k) _ (by positivity)
  · rw [hk,mul_pow,mul_pow,mul_pow]
    rcases ht with h|h
    · left;rw [h];ring
    · right;rw [h];ring
  · by_cases hh : v = 1
    · have : k ≠ 1 := by intro h;rw [h,mul_one] at hk;have := hv' hh;omega
      rw [hh,one_mul];omega
    exact (show 1 < v by omega).trans_le (Nat.le_mul_of_pos_right _ hk')


theorem gaussian (he : 8*n+1=u^2) (hd : m ∣ u)
    (h : m=a^2+b^2) (hb : 0 < b) (hb' : 4 ∣ b) : extra n := by
  have hm : m%2=1 := Nat.odd_iff.mp (Odd.of_dvd_nat (Nat.odd_iff.mpr (parity he)) hd)
  have hb₀ : b%2=0 := by omega
  have ha : 0 < a := by
    have := square_cases b
    by_contra! h'
    rw [show a=0 by omega] at h
    norm_num at h;omega
  have ht : m^2 = ((a:ℤ)^2-b^2).natAbs^2 + 64*(a*(b/4))^2 := by
    have hb₁ : b=4*(b/4) := by omega
    generalize b/4 = c at *
    rw [h,hb₁]
    zify;rw [sq_abs];ring
  have hv : 1 < ((a:ℤ)^2-b^2).natAbs := by
    have hc : a^2 ≠ b^2 := fun hh => by rw [hh] at h; omega
    have hv : a^2 ≠ b^2+1 := fun hh => by have := (Fourth.square_gap hh).2;omega
    have hw : b^2 ≠ a^2+1 := fun hh => by have := (Fourth.square_gap hh).2;omega
    zify at hc hv hw
    omega
  exact scale he hd (by omega : 0 < ((a:ℤ)^2-b^2).natAbs) (Nat.mul_pos ha
    (by omega : 0 < b/4)) (fun hh => by omega) (.inr ht)

theorem prime_norm1 (hp : p.Prime) (hh : p%8=1 ∨ p%8=5) : NormOne p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,h⟩ := Nat.Prime.sq_add_sq (show p%4 ≠ 3 by omega)
  exact ⟨a,b,h.symm⟩

theorem no_sq (hp : p.Prime) (h : p=a^2) : False := by
  have hd : a ∣ p := by rw [h,sq];exact dvd_mul_right ..
  have hh := hp.one_lt
  rcases hp.eq_one_or_self_of_dvd _ hd with ha|ha <;> nlinarith

theorem one (he : 8*n+1=u^2) (hp : p.Prime) (hd : p ∣ u) (hm : p%8=1) :
    extra n := by
  obtain ⟨a,b,h⟩ := prime_norm1 hp (.inl hm)
  have ha : 0 < a := Nat.pos_of_ne_zero fun e =>
    no_sq hp (a:=b) (by simpa [e] using h)
  have hb : 0 < b := Nat.pos_of_ne_zero fun e =>
    no_sq hp (a:=a) (by simpa [e] using h)
  have hh := square_cases a
  have ht := square_cases b
  by_cases hc : 4 ∣ b
  · exact gaussian he hd h hb hc
  exact gaussian he hd (h.trans (add_comm ..)) ha (by omega)


theorem fives (he : 8*n+1=u^2) (hp : p.Prime) (hq : q.Prime) (hd : p*q ∣ u)
    (hm : p%8=5) (hr : q%8=5) : extra n := by
  obtain ⟨a,b,ha,hb,h⟩ := five_form (prime_norm1 hp (.inr hm)) hm
  obtain ⟨c,d,hc,hd',h'⟩ := five_form (prime_norm1 hq (.inr hr)) hr
  have h₁ := Nat.odd_iff.mp (ha.mul hd')
  have h₂ := Nat.odd_iff.mp (hb.mul hc)
  apply gaussian he hd (a:=((a:ℤ)*c-4*b*d).natAbs) (b:=2*(a*d+b*c)) _ (by omega) (by omega)
  rw [h,h']
  zify;rw [sq_abs];ring

theorem three_lim (hp : p.Prime) (hm : p%8=3) (h : p=a^2+2*b^2)
    (hl : ((a:ℤ)^2-2*b^2).natAbs=1) : p=3 := by
  have hh := square_cases b
  have ht := square_cases a
  have hc : a^2=2*b^2+1 ∨ 2*b^2=a^2+1 := by zify;omega
  have hb : 0 < b := by
    by_contra! h₀
    rw [show b=0 by omega] at h;norm_num at h
    exact no_sq hp h
  have hk : p=4*b^2-1 := by omega
  have he : (2*b-1)*(2*b+1)=p := by
    have ht : 2*b-1+1=2*b := by omega
    nlinarith [show p+1=4*b^2 by omega,congrArg (·*(2*b+1)) ht]
  have hh := hp.eq_one_or_self_of_dvd (2*b+1) (he ▸ dvd_mul_left _ _)
  have := Nat.le_self_pow (by decide : 2 ≠ 0) b
  nlinarith [show 2*b+1=p by omega,show p+1=4*b^2 by omega]

theorem three (hu : 3 < u) (he : 8*n+1=u^2) (hp : p.Prime)
    (hd : p ∣ u) (hm : p%8=3) : extra n := by
  obtain ⟨a,b,h⟩ := prime_norm hp (.inr hm)
  have ha : 0 < a := by
    by_contra! hl
    rw [show a=0 by omega] at h;norm_num at h;omega
  have hb : 0 < b := by
    by_contra! hl
    rw [show b=0 by omega] at h;norm_num at h
    exact no_sq hp h
  have ht : p^2=((a:ℤ)^2-2*b^2).natAbs^2+8*(a*b)^2 := by
    rw [h];zify;rw [sq_abs];ring
  have hv : 0 < ((a:ℤ)^2-2*b^2).natAbs := by
    have := square_cases p
    apply Nat.pos_of_ne_zero
    intro hl
    rw [hl] at ht
    norm_num at ht;omega
  exact scale he hd hv (Nat.mul_pos ha hb) (fun hl => by have := three_lim hp hm h hl;omega)
    (.inl ht)

end
end SquareSlice


end A262954
