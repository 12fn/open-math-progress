import Lucas
open Finset OMA.S_oeis_a268298
namespace A268298

lemma avoid_product {q u v : ℕ} (hu : 1 < u) (hv : 1 < v)
    (hd : q ∣ u*v+1) (h : u*v+1 < q^2) : ¬ q ∣ v-1 := by
  intro hv'
  have hu' : q ∣ u+1 := by
    have hh := Nat.dvd_sub hd (dvd_mul_of_dvd_left hv' u)
    rw [Nat.sub_mul,one_mul,mul_comm v u,show u*v+1-(u*v-u)=u+1 by
      have := Nat.le_mul_of_pos_right u (by omega : 0 < v)
      omega] at hh
    exact hh
  have h1 := Nat.le_of_dvd (by omega : 0 < u+1) hu'
  have h2 := Nat.le_of_dvd (by omega : 0 < v-1) hv'
  nlinarith [Nat.mul_le_mul_right u (by omega : q+1 ≤ v),Nat.mul_le_mul_right (q+1) h1]

lemma avoid_product' {q u v : ℕ} (hu : 1 < u) (hv : 1 < v)
    (hd : q ∣ u*v+1) (h : u*v+1 < q^2) : ¬ q ∣ v+1 := by
  intro hv'
  have hu' : q ∣ u-1 := by
    have hh := Nat.dvd_sub (dvd_mul_of_dvd_left hv' u) hd
    rw [add_mul,one_mul,mul_comm v u,show u*v+u-(u*v+1)=u-1 by omega] at hh
    exact hh
  exact avoid_product hv hu (by rwa [mul_comm]) (by rwa [mul_comm v u]) hu'

lemma reduced_unit {q u : ℕ} (hq : 2 < q) : reducedG q u 1 = 0 := by
  simp [reducedG,F,Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hq]

lemma isolatedG {q u v : ℕ} (hq : 2 < q) (hu : 0 < u) (hv : 0 < v)
    (hd : q ∣ u*v+1) (h : u*v+1 < q^2) :
    reducedG q u v = if u=1 then -1 else 0 := by
  by_cases hu' : u=1
  · subst u
    rw [one_mul] at hd
    have h1 := Nat.le_of_dvd (by omega : 0 < v+1) hd
    have h2 : ¬q ∣ v-1 := by
      intro he
      have hh := Nat.dvd_sub hd he
      rw [show v+1-(v-1)=2 by omega] at hh
      exact Nat.not_dvd_of_pos_of_lt (by decide) hq hh
    simp [reducedG,h2,hd,show v ≠ 1 by omega,F]
  rw [if_neg hu']
  by_cases hv' : v=1
  · subst v;exact reduced_unit hq
  have h1 := avoid_product (by omega : 1 < u) (by omega : 1 < v) hd h
  have h2 := avoid_product' (by omega : 1 < u) (by omega : 1 < v) hd h
  simp [reducedG,h1,h2,hv']

theorem isolated_three {k M : ℕ} (hM : 0 < M) (h3 : ¬3 ∣ M)
    (hd : 3^(k+1) ∣ M+1) (h : M+1 < (3^(k+1))^2) :
    a (3^k*M) ≡ 0 [ZMOD 3] := by
  let t := 3^(k+1)
  have hq : 2 < t := by unfold t;rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  have hh : a (3^k*M)-1 ≡
      ∑ z ∈ M.divisorsAntidiagonal, (if z.2=1 then (-1:ℤ) else 0) [ZMOD 3] := by
    rw [residual hM h3]
    apply Int.ModEq.sum
    intro z hz
    have hf := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
    have hg := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
    have he : z.2*z.1 = M := (mul_comm _ _).trans (Nat.mem_divisorsAntidiagonal.mp hz).1
    rw [mul_comm (3^(k+1)),← isolatedG hq hg hf (by rwa [he]) (by rwa [he])]
    exact G_lucas Nat.prime_three (by decide) hg hf (by omega)
  rw [Nat.sum_divisorsAntidiagonal' (fun _ g => if g=1 then (-1:ℤ) else 0),
    sum_ite_eq',if_pos (Nat.mem_divisors.mpr ⟨one_dvd _,hM.ne'⟩)] at hh
  simpa using hh.add_right 1

lemma reduced_single {q t L : ℕ} (hq : 2 < q) (ht : 1 < t) (hL : 0 < L)
    (hd : q ∣ t*L+1) (h : t*L+1 < q^2) : reduced q t L = 1 := by
  have he : reduced q t L =
      ∑ z ∈ L.divisorsAntidiagonal, (if z.1=1 then (1:ℤ) else 0) := by
    rw [reduced]
    refine sum_congr rfl fun z hz => ?_
    have hf := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
    have hg := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
    have hu : 1 < t*z.2 := by nlinarith
    have h1 : t*z.2*z.1 = t*L := by rw [← (Nat.mem_divisorsAntidiagonal.mp hz).1];ring
    have h2 : z.1*(t*z.2) = t*L := by rw [mul_comm];exact h1
    rw [isolatedG hq (by omega : 0 < t*z.2) hf (by rwa [h1]) (by rwa [h1]),
      isolatedG hq hf (by omega : 0 < t*z.2) (by rwa [h2]) (by rwa [h2]),
      if_neg hu.ne']
    split <;> simp
  rw [he,Nat.sum_divisorsAntidiagonal (fun f _ => if f=1 then (1:ℤ) else 0),
    sum_ite_eq',if_pos (Nat.mem_divisors.mpr ⟨one_dvd _,hL.ne'⟩)]

theorem isolated_prime {p r k L : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hc : L.Coprime p)
    (hL : 0 < L) (h3 : ¬3 ∣ L*p^r) (hr : 0 < r)
    (hd : p^r ∣ 3^(k+1)*L+1) (h : 3^(k+1)*L+1 < (p^r)^2) :
    a (3^k*(L*p^r)) ≡ 2 [ZMOD (p:ℤ)] := by
  have hh := reduced_congruence (k := k) hp (hp.odd_of_ne_two hp2) hc hL h3 hr
  have hq : 2 < p^r := by
    have h' : p ≤ p^r := Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self _ hr.ne')
    have := hp.two_le
    omega
  rw [reduced_single hq (one_lt_pow₀ (by decide : 1 < 3) (by omega)) hL hd h] at hh
  simpa using hh.add_right 1
#print axioms isolated_three
#print axioms isolated_prime
