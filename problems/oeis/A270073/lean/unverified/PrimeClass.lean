import ExactSearch
namespace FourSquareRefinement.Cornacchia
variable {p : ℕ} [Fact p.Prime] {A B C h d N : ℤ}

lemma trivialDivisor (cl : Class p A B C d N h) (hA : 0<A) (ha : A<p) :
    d=1 ∧ N=p := by
  have hd := cl.hd
  have hd' := Int.le_of_dvd hA cl.divisor
  have hp : p.Prime := Fact.out
  have hdp : d.toNat ∣ p := by
    apply Int.natCast_dvd_natCast.mp
    rw [Int.toNat_of_nonneg hd.le]
    exact ⟨N,cl.prod⟩
  have : d=1 := by rcases hp.eq_one_or_self_of_dvd _ hdp with h|h <;> omega
  have ht := cl.prod
  rw [this,one_mul] at ht
  exact ⟨this,ht.symm⟩

lemma leadingUnit (hA : 0<A) (ha : A<p) : (A:ZMod p) ≠ 0 := by
  intro h
  have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  exact ha.not_ge (Int.le_of_dvd hA h')

lemma byRoot (hA : 0<A) (ha : A<p) (hl : 0 ≤ h) (hu : h<p) :
    Class p A B C 1 p h ↔
      ((A:ZMod p)*h+B)^2 = -((A*C-B^2:ℤ):ZMod p) := by
  have hp : p.Prime := Fact.out
  have he : ((A:ZMod p)*h+B)^2 + ((A*C-B^2:ℤ):ZMod p) =
      (A:ZMod p)*((F A B C h 1):ZMod p) := by
    unfold F; push_cast; ring
  rw [← add_eq_zero_iff_eq_neg,he,mul_eq_zero,or_iff_right (leadingUnit hA ha),
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨fun h => h.root,fun hd =>
    ⟨by decide,by exact_mod_cast hp.pos,by simp,one_dvd _,hl,hu,hd⟩⟩

lemma computeRoot (hp : p%4=3) {r : ZMod p} {z : ZMod p} (hr : r^2=z) :
    r=z^((p+1)/4) ∨ r= -(z^((p+1)/4)) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← hr,← pow_mul,← pow_mul,show 2*((p+1)/4*2)=p+1 by omega,pow_succ r p,ZMod.pow_card,sq]

end FourSquareRefinement.Cornacchia
