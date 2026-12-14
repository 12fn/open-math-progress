import SmallL
open Finset OMA.S_oeis_a268298
namespace A268298

def inverseRepr (p d : ℕ) : ℤ := (↑((d : ZMod p)⁻¹).val : ℤ)

lemma cancel_digit {p d : ℕ} {x c c₀ : ℤ} (hp : p.Prime) (hd : ¬p ∣ d)
    (h : x*d=p*c) (hc : c ≡ c₀ [ZMOD (p:ℤ)]) :
    x ≡ (p:ℤ)*(c₀*inverseRepr p d) [ZMOD (p:ℤ)^2] := by
  have : Fact p.Prime := ⟨hp⟩
  have hdp : ¬ (p:ℤ) ∣ d := by exact_mod_cast hd
  have hx : (p:ℤ) ∣ x := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd
    (show (p:ℤ) ∣ x*d by rw [h];exact dvd_mul_right _ _)).resolve_right hdp
  obtain ⟨z,rfl⟩ := hx
  rw [mul_assoc] at h
  have he := mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0) h
  rw [sq]
  apply Int.ModEq.mul_left'
  rw [← ZMod.intCast_eq_intCast_iff,inverseRepr,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [← ZMod.intCast_eq_intCast_iff,← he,Int.cast_mul,Int.cast_natCast] at hc
  have hdn : (d : ZMod p) ≠ 0 := fun hz => hd ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  rw [← hc,mul_assoc,mul_inv_cancel₀ hdn,mul_one]

lemma lucas_minus_one {p u : ℕ} (hp : p.Prime) (ho : Odd p) (hu : 0 < u) (n : ℕ) :
    F (u*p-1) (n+1) ≡ F (u-1) (n/p+1) [ZMOD (p:ℤ)] := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 := hp.pos
  have he : u*p-1=(u-1)*p+(p-1) := by
    rw [Nat.sub_mul,one_mul]
    have := Nat.le_mul_of_pos_left p hu
    omega
  have hh := Choose.choose_modEq_choose_mod_mul_choose_div (n := u*p-1) (k := n) (p := p)
  have hmod : (u*p-1)%p=p-1 := rem_as he (by omega)
  have hdiv : (u*p-1)/p=u-1 := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.sub_add_cancel hu];have := Nat.mul_pos hu hp0;omega)
  rw [hmod,hdiv] at hh
  have ha := alt_choose (d := p-1) (b := 1) (i := n%p) hp
    (by rw [pow_one,Nat.sub_add_cancel hp0]) (by rw [pow_one];exact Nat.mod_lt _ hp0)
  have hs : (-1:ℤ)^n = (-1:ℤ)^(n%p)*(-1:ℤ)^(n/p) := by
    calc
      _ = (-1:ℤ)^(n%p+p*(n/p)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,ho.neg_one_pow]
  rw [F,F,Nat.add_sub_cancel,Nat.add_sub_cancel,hs]
  apply (hh.mul_left _).trans
  rw [mul_mul_mul_comm]
  simpa only [one_mul] using ha.mul_right ((-1:ℤ)^(n/p)*↑((u-1).choose (n/p)))

lemma lucas_plus_one {p : ℕ} (hp : p.Prime) (ho : Odd p) (u v : ℕ) :
    F v (u*p+1) ≡ F (v/p) (u+1) [ZMOD (p:ℤ)] := by
  have : Fact p.Prime := ⟨hp⟩
  have hh := Choose.choose_modEq_choose_mod_mul_choose_div (n := v) (k := u*p) (p := p)
  rw [Nat.mul_mod_left,Nat.mul_div_cancel _ hp.pos,Nat.choose_zero_right] at hh
  rw [F,F,Nat.add_sub_cancel,Nat.add_sub_cancel,mul_comm u p,pow_mul,ho.neg_one_pow,mul_comm p u]
  simpa using hh.mul_left ((-1:ℤ)^u)

lemma F_mul_upper {d e : ℕ} (he : 0 < e) :
    F d e * (↑(d+1) : ℤ) = -(↑e * F (d+1) (e+1)) := by
  have hh := congrArg (fun z : ℕ => (z:ℤ)) (Nat.add_one_mul_choose_eq d (e-1))
  rw [Nat.sub_add_cancel he] at hh
  simp only [Nat.cast_mul] at hh
  have hs : (-1:ℤ)^e = -(-1:ℤ)^(e-1) := by rw [← mul_neg_one ((-1:ℤ)^(e-1)),← pow_succ,Nat.sub_add_cancel he]
  rw [F,F,Nat.add_sub_cancel,hs]
  nth_rw 1 [mul_assoc,mul_comm (↑(d.choose (e-1)) : ℤ),hh]
  ring

def J (p u v : ℕ) : ℤ :=
  if v=1 then 0 else
  ↑u * (F ((v+1)/p) (u+1)*inverseRepr p (v+1) -
    F (u-1) ((v-2)/p+1)*inverseRepr p (v-1))

lemma J_mod {p u v : ℕ} (hp : p.Prime) (ho : Odd p) (hu : 0 < u)
    (hv : 0 < v) (ha : avoids p 1 v) :
    G (u*p) v ≡ (p:ℤ)*J p u v [ZMOD (p:ℤ)^2] := by
  have hp0 := hp.pos
  have h3 : 2 < p := by
    obtain ⟨i,hi⟩ := ho
    have := hp.two_le
    omega
  have h3' : 2 < u*p := by nlinarith
  rcases ha with h|⟨h1,h2⟩
  · rw [h,G_unit h3',J,if_pos rfl,mul_zero]
  rw [pow_one] at h1 h2
  have hv' : 1 < v := by
    by_contra! h
    exact h1 (by rw [show v=1 by omega];simp)
  have ha0 := lucas_minus_one hp ho hu (v-2)
  have ha' : F (u*p) v * (↑(v-1) : ℤ) = (p:ℤ)*(-↑u*F (u*p-1) (v-2+1)) := by
    rw [F_mul (by positivity) hv',F,Nat.add_sub_cancel,Nat.cast_mul]
    ring
  have hb' : F v (u*p) * (↑(v+1) : ℤ) = (p:ℤ)*(-↑u*F (v+1) (u*p+1)) := by
    rw [F_mul_upper (by positivity),Nat.cast_mul]
    ring
  have hfront := cancel_digit hp h1 ha' (ha0.mul_left (-(u:ℤ)))
  have hback := cancel_digit hp h2 hb' ((lucas_plus_one hp ho u (v+1)).mul_left (-(u:ℤ)))
  rw [G,B,if_neg hv'.ne',if_neg (by omega : u*p ≠ 1),sub_zero,add_zero,J,if_neg hv'.ne']
  convert! hfront.sub hback using 1
  ring

def combinedG (p u v : ℕ) : ℤ :=
  if v=1 ∨ (¬p ∣ v-1) ∧ ¬p ∣ v+1 then (p:ℤ)*J p u v else G (u*p) v

lemma combinedG_mod {p u v : ℕ} (hp : p.Prime) (ho : Odd p) (hu : 0 < u)
    (hv : 0 < v) :
    G (u*p) v ≡ combinedG p u v [ZMOD (p:ℤ)^2] := by
  rw [combinedG]
  split
  next h => exact J_mod hp ho hu hv (by simpa [avoids] using h)
  next => rfl

def combined (p t L : ℕ) : ℤ :=
  ∑ z ∈ L.divisorsAntidiagonal,
    (combinedG p (t*z.2) z.1 - combinedG p z.1 (t*z.2))

def secondSum (p t L : ℕ) : ℤ :=
  ∑ z ∈ L.divisorsAntidiagonal,
    (J p (t*z.2) z.1 - J p z.1 (t*z.2))

lemma combined_congruence {p k L : ℕ} (hp : p.Prime) (ho : Odd p)
    (hc : L.Coprime p) (hL : 0 < L) (h3 : ¬3 ∣ L*p) :
    a (3^k*(L*p)) - 1 ≡ combined p (3^(k+1)) L [ZMOD (p:ℤ)^2] := by
  have hp0 := hp.pos
  have hh := residual (k := k) (by positivity : 0 < L*p) h3
  rw [← pow_one p,sum_prime_factor hp hc _ (fun f g => G (3^(k+1)*g) f),pow_one] at hh
  rw [hh,combined]
  apply Int.ModEq.sum
  intro z hz
  have hf := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
  have hg := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
  have hu : 0 < 3^(k+1)*z.2 := by positivity
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self,pow_zero,
    pow_one,mul_one,← mul_assoc (3^(k+1))]
  rw [G_swap (3^(k+1)*z.2),← sub_eq_add_neg]
  exact (combinedG_mod hp ho hu hf).sub (combinedG_mod hp ho hf hu)

theorem combined_obstruction {p k L : ℕ} (hp : p.Prime) (ho : Odd p)
    (hc : L.Coprime p) (hL : 0 < L) (h3 : ¬3 ∣ L*p)
    (he : a (3^k*(L*p)) = 1) : (p:ℤ)^2 ∣ combined p (3^(k+1)) L := by
  have hh := combined_congruence (k := k) hp ho hc hL h3
  rw [he,sub_self] at hh
  exact Int.modEq_zero_iff_dvd.mp hh.symm

lemma combined_eq {p t L : ℕ}
    (ha : ∀ f ∈ L.divisors, avoids p 1 f ∧ avoids p 1 (t*f)) :
    combined p t L = (p:ℤ)*secondSum p t L := by
  rw [combined,secondSum,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have hf := (ha _ (Nat.fst_mem_divisors_of_mem_antidiagonal hz)).1
  have hg := (ha _ (Nat.snd_mem_divisors_of_mem_antidiagonal hz)).2
  simp only [avoids,pow_one] at hf hg
  rw [combinedG,combinedG,if_pos hf,if_pos hg,mul_sub]

theorem second_obstruction {p k L : ℕ} (hp : p.Prime) (ho : Odd p)
    (hc : L.Coprime p) (hL : 0 < L) (h3 : ¬3 ∣ L*p)
    (ha : ∀ f ∈ L.divisors, avoids p 1 f ∧ avoids p 1 (3^(k+1)*f))
    (he : a (3^k*(L*p)) = 1) : (p:ℤ) ∣ secondSum p (3^(k+1)) L := by
  have hh := combined_obstruction hp ho hc hL h3 he
  rwa [combined_eq ha,sq,mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)] at hh
#print axioms second_obstruction
