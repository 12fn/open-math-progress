import RationalLoss6
namespace FourSquareRefinement.RationalSum
open Finset Moment Weight Transfer
variable {p q N M U V L i j : ℕ} {P : Finset ℕ}
variable [Fact p.Prime]


noncomputable def ratio (p : ℕ) [Fact p.Prime] (z : ℕ × ℕ) : ZMod p :=
  (z.1:ZMod p)/(4*z.2)

lemma cast_inj (hi : i<p) (hj : j<p) (h : (i:ZMod p)=j) : i=j := by
  have hh := congrArg ZMod.val h
  simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using hh

lemma denom (hp : 4<p) (hq : 0<q) (hl : q<p) : (4:ZMod p)*q≠0 := by
  apply mul_ne_zero
  · intro he
    exact (by decide : (4:ℕ)≠0) (cast_inj hp (by omega) (by simpa using he))
  intro he
  exact hq.ne' (cast_inj hl (by omega) (by simpa using he))

lemma inject (hp : 4<p) (hu : U<p) (h : Supply P M U) (hs : N*U<p) :
    Set.InjOn (ratio p) (good P N) := by
  rintro ⟨i,q⟩ hi ⟨j,r⟩ hj he
  obtain ⟨hi,hq⟩ := mem_filter.mp hi
  obtain ⟨hj,hr⟩ := mem_filter.mp hj
  obtain ⟨hi,hq'⟩ := mem_product.mp hi
  obtain ⟨hj,hr'⟩ := mem_product.mp hj
  change q∈P at hq'
  change r∈P at hr'
  have h1 := h.upper q hq'
  have h2 := h.upper r hr'
  have pq := h.prime q hq'
  have pr := h.prime r hr'
  replace he := (div_eq_div_iff (denom hp pq.pos (h1.trans_lt hu)) (denom hp pr.pos (h2.trans_lt hu))).mp he
  have h4 : (4:ZMod p)≠0 := by
    intro hz;have := denom hp pq.pos (h1.trans_lt hu);simp [hz] at this
  have he' : i*r=j*q := by
    apply cast_inj ((Nat.mul_le_mul (mem_Icc.mp hi).2 h2).trans_lt hs)
      ((Nat.mul_le_mul (mem_Icc.mp hj).2 h1).trans_lt hs)
    push_cast
    apply mul_left_cancel₀ h4
    linear_combination he
  have hd : q ∣ i*r := by rw [he'];exact dvd_mul_left _ _
  have ht : q=r := (Nat.prime_dvd_prime_iff_eq pq pr).mp ((pq.dvd_mul.mp hd).resolve_left hq)
  subst r
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right pq.pos he') rfl

end FourSquareRefinement.RationalSum
