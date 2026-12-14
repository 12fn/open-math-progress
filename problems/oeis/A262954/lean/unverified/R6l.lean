import R6k
open OMA.S_oeis_a262954
namespace A262954
namespace SquareSlice
open Finset DivSum
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b x y z u v d w s t : ℕ}

theorem compose (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hm : p^2+3*q^2=u) (hn : a^2+3*b^2=v) (hu : u%3=1) (hv : v%3=1) :
    (u*v)%3=1 ∧ ∃ c d, 0 < c ∧ 0 < d ∧ c^2+3*d^2=u*v := by
  have ht : (u*v)%3=1 := by rw [Nat.mul_mod,hu,hv]
  let c := ((p:ℤ)*a-3*q*b).natAbs
  have hh : c^2+3*(p*b+q*a)^2=u*v := by
    rw [← hm,← hn]
    unfold c
    zify
    rw [sq_abs];ring
  refine ⟨ht,c,_,?_,by positivity,hh⟩
  by_contra! h
  rw [show c=0 by omega] at hh
  norm_num at hh;omega

theorem form3 (hu : 1 < u) (hh : ∀ p : ℕ, p.Prime → p ∣ u → p%3=1) :
    u%3=1 ∧ ∃ a b, 0 < a ∧ 0 < b ∧ a^2+3*b^2=u := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    obtain ⟨p,hp,r,rfl⟩ := Nat.exists_prime_and_dvd hu.ne'
    have hm := hh p hp (dvd_mul_right p r)
    obtain ⟨a,b,h⟩ := Fourth.three_form hp hm
    obtain ⟨ha,hb⟩ := Fourth.both_pos hp hm h
    by_cases he : r=1
    · rw [he,mul_one];exact ⟨hm,a,b,ha,hb,h.symm⟩
    have hr : 1 < r := by have := Nat.pos_of_mul_pos_left (show 0 < p*r by omega);omega
    have hs : r < p*r := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (by omega : 0 < r)
    obtain ⟨ht,c,d,hc,hd,h'⟩ := ih r hs hr (fun l hl h => hh l hl (dvd_mul_of_dvd_right h p))
    exact compose ha hb hc hd h.symm h' hm ht

theorem obstruction24 (hu : 3 < u) (he : 8*n+1=u^2) (hf : ¬ GoalAt n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ u ∧ (p%24=5 ∨ p%24=23) := by
  have hs := necessary hu he (fun h => hf (of_extra h))
  by_contra! hh
  obtain ⟨d,v,hv,hd,hh'⟩ := hs
  have ht (p : ℕ) (hp : p.Prime) (h : p ∣ u) : p%3=1 := by
    obtain ⟨h₁,h₂⟩ := hh p hp h
    have hn : p%3=0 → p=3 := fun h' =>
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h')).symm
    rw [hv] at h
    rcases hp.dvd_mul.mp h with h|h
    · rcases hd with rfl|⟨hd,hm⟩
      · exact (hp.not_dvd_one h).elim
      have := (Nat.prime_dvd_prime_iff_eq hp hd).mp h
      omega
    have := hh' p hp h
    omega
  obtain ⟨_,a,b,_,hb,h⟩ := form3 (by omega : 1 < u) ht
  have h' := Fourth.second_square hu hb he h.symm
  exact hf ⟨fun _ => by omega,fun _ => by omega⟩


theorem base_square (hd : d ∈ special) (he : 8*d+1=u^2) : d=0 := by
  have hh (a m : ℕ) (h : m=u^2) (hl : a^2 < m) (hu : m<(a+1)^2) : False := by
    rw [h] at hl hu
    have := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hl
    have := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hu
    omega
  simp only [special,mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact (hh 10 _ he (by decide) (by decide)).elim
  · exact (hh 59 _ he (by decide) (by decide)).elim
  · exact (hh 64 _ he (by decide) (by decide)).elim
  · exact (hh 131 _ he (by decide) (by decide)).elim
  · exact (hh 346 _ he (by decide) (by decide)).elim
  · exact (hh 640 _ he (by decide) (by decide)).elim

theorem div_square (hp : p.Prime) (he : u^2=p^2*b) :
    ∃ v, u=p*v ∧ v^2=b := by
  obtain ⟨v,hv⟩ := hp.dvd_of_dvd_pow (show p ∣ u^2 by
    rw [he];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _)
  refine ⟨v,hv,Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) ?_⟩
  rw [hv,mul_pow] at he
  exact he

theorem least_square (he : 8*n+1=u^2) (hf : ¬GoalAt n)
    (ih : ∀ m < n, 0 < m → GoalAt m) :
    Squarefree u ∨ ∃ p, p.Prime ∧ u=p^2 ∧ p%24=23 ∧ ¬IsSquare (-33:ZMod p) := by
  rcases Fourth.least_33 hf ih with h|⟨p,d,hp,hd,_,hc,hh⟩
  · left
    rw [he] at h
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    apply h p hp.one_lt
    rw [← sq] at hd
    rw [show (4:ℕ)=2*2 by decide,pow_mul]
    exact pow_dvd_pow_of_dvd hd _
  right
  rw [he,show (4:ℕ)=2+2 by decide,pow_add,mul_assoc] at hh
  obtain ⟨v,hv,hv'⟩ := div_square hp hh
  obtain ⟨w,hw,hw'⟩ := div_square hp hv'
  have hz := base_square hd hw'.symm
  rw [hz] at hw'
  have : w=1 := Nat.pow_left_injective (by decide : 2 ≠ 0) (by simpa using hw')
  exact ⟨p,hp,by rw [hv,hw,this,mul_one,sq],hc hz⟩


theorem family (hu : 1 < u) (he : 8*n+1=u^2) (_hk : 0 < k)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hf : k*u=(k^2+2*r^4)*s^2+2*t^2) : GoalAt n := by
  let w := ((u:ℤ)-2*k*s^2).natAbs
  have h : 8*n+1 = 8*(r*s)^4+w^2+8*(s*t)^2 := by
    rw [he]
    unfold w
    zify at hf ⊢
    rw [sq_abs]
    linear_combination 4*(s:ℤ)^2*hf
  have h₁ : w%2=1 := by have := square_cases w;omega
  have hp : 0 < r*s := by positivity
  have hv : ∃ y, P n (r*s) y := by
    by_cases h₂ : w=1
    · rw [h₂] at h
      norm_num at h
      exact square_pair (Nat.mul_pos hs ht) (by omega)
    exact ⟨_,p_of_odd (Nat.odd_iff.mpr h₁) (by omega) h⟩
  obtain ⟨y,hy⟩ := hv
  exact ofTwo (trivial_pair hu he) hy (.inl hp.ne)

end
end SquareSlice


end A262954
