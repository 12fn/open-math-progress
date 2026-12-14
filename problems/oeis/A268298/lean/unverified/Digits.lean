import Compress
open Finset OMA.S_oeis_a268298
namespace A268298

def frontDigit (p a u v : ℕ) : ℤ :=
  if p ∣ v-1 then F (u*p^a) ((v-1)/p+1) else
    (p:ℤ)^(a+1) * (-↑u * F (u-1) ((v-2)/p^(a+1)+1) * inverseRepr p (v-1))

def backDigit (p a u v : ℕ) : ℤ :=
  if p ∣ v+1 then F ((v+1)/p-1) (u*p^a) else
    (p:ℤ)^(a+1) * (-↑u * F ((v+1)/p^(a+1)) (u+1) * inverseRepr p (v+1))

def endpointDigit (p a u v : ℕ) : ℤ :=
  if v=1 then 0 else frontDigit p a u v - backDigit p a u v

lemma frontDigit_mod {p a u v : ℕ} (hp : p.Prime) (ho : Odd p) (hu : 0 < u)
    (hv : 1 < v) :
    F (u*p^(a+1)) v ≡ frontDigit p a u v [ZMOD (p:ℤ)^(a+2)] := by
  have hp0 := hp.pos
  rw [frontDigit]
  split
  next h =>
    have hh := F_unshift_scale hp ho (dvd_mul_left (p^a) u) ((v-1)/p)
    rwa [Nat.div_mul_cancel h,Nat.sub_add_cancel (by omega : 1 ≤ v),mul_assoc,← pow_succ] at hh
  next h =>
    refine cancel_many hp h ?_ ((lucas_minus_power hp ho hu (v-2) (a+1)).mul_left (-(u:ℤ)))
    rw [F_mul (by positivity) hv,F,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_pow]
    ring

lemma backDigit_mod {p a u v : ℕ} (hp : p.Prime) (ho : Odd p) (hu : 0 < u) :
    F v (u*p^(a+1)) ≡ backDigit p a u v [ZMOD (p:ℤ)^(a+2)] := by
  have hp0 := hp.pos
  rw [backDigit]
  split
  next h =>
    have hv : 0 < (v+1)/p := Nat.div_pos (Nat.le_of_dvd (by omega) h) hp0
    have hh := F_shift_scale hp ho (dvd_mul_left (p^a) u) (by positivity) hv
    rwa [Nat.div_mul_cancel h,Nat.add_sub_cancel,mul_assoc,← pow_succ] at hh
  next h =>
    refine cancel_many hp h ?_ ((lucas_plus_power hp ho u (v+1) (a+1)).mul_left (-(u:ℤ)))
    rw [F_mul_upper (by positivity),Nat.cast_mul,Nat.cast_pow]
    ring

lemma endpointDigit_mod {p a u v : ℕ} (hp : p.Prime) (ho : Odd p)
    (hu : 0 < u) (hv : 0 < v) :
    G (u*p^(a+1)) v ≡ endpointDigit p a u v [ZMOD (p:ℤ)^(a+2)] := by
  have hp0 := hp.pos
  have hp3 : 3 ≤ p := by obtain ⟨m,hm⟩ := ho;have := hp.two_le;omega
  have h3 : 2 < u*p^(a+1) :=
    lt_of_lt_of_le (by omega : 2 < p) (Nat.le_of_dvd (by positivity)
      (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _))
  by_cases h : v=1
  · rw [h,G_unit h3,endpointDigit,if_pos rfl]
  rw [G,B,if_neg h,if_neg (by omega : u*p^(a+1) ≠ 1),sub_zero,add_zero,endpointDigit,if_neg h]
  exact (frontDigit_mod hp ho hu (by omega : 1 < v)).sub (backDigit_mod hp ho hu)

def threeDigit (k M : ℕ) : ℤ :=
  ∑ z ∈ M.divisorsAntidiagonal, endpointDigit 3 k z.2 z.1

theorem threeDigit_congruence {k M : ℕ} (hm : 0 < M) (h3 : ¬3 ∣ M) :
    a (3^k*M) - 1 ≡ threeDigit k M [ZMOD (3:ℤ)^(k+2)] := by
  rw [residual hm h3,threeDigit]
  apply Int.ModEq.sum
  intro z hz
  have hf := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
  have hg := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
  rw [mul_comm]
  exact endpointDigit_mod Nat.prime_three (by decide) hg hf

theorem threeDigit_obstruction {k M : ℕ} (hm : 0 < M) (h3 : ¬3 ∣ M)
    (he : a (3^k*M)=1) : (3:ℤ)^(k+2) ∣ threeDigit k M := by
  have hh := threeDigit_congruence (k:=k) hm h3
  rw [he,sub_self] at hh
  exact Int.modEq_zero_iff_dvd.mp hh.symm
#print axioms threeDigit_obstruction
