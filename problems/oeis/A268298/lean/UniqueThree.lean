import UniqueMain
open Finset OMA.S_oeis_a268298
namespace A268298


theorem sign_large_three {k u v : ℕ} (h3 : ¬3 ∣ v*u)
    (he : a (3^k*(v*u))=1) (hu : 0 < u) (hv : 1 < v)
    (hb : 2*(u*v)<3^(k+1)*(3^(k+1)-1))
    (hs : 3^(k+1) ∣ v-1 ∨ 3^(k+1) ∣ v+1) :
    (3:ℤ) ∣ reducedG (3^(k+1)) u v := by
  have hq : 2 < 3^(k+1) := lt_of_lt_of_le (by decide : 2<3) (Nat.le_self_pow (by omega) _)
  have hv0 : 0 < v := by omega
  have hh : a (3^k*(v*u))-1 ≡
      ∑ z ∈ (v*u).divisorsAntidiagonal, reducedG (3^(k+1)) z.2 z.1 [ZMOD 3] := by
    rw [residual (by positivity) h3]
    apply Int.ModEq.sum
    intro z hz
    have hf := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
    have hg := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
    rw [mul_comm (3^(k+1))]
    exact G_lucas Nat.prime_three (by decide) hg hf (by omega)
  rw [he,sub_self,sum_eq_single (v,u)] at hh
  · exact Int.modEq_zero_iff_dvd.mp hh.symm
  · intro z hz hn
    have hf := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
    have hg := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
    have hz' := (Nat.mem_divisorsAntidiagonal.mp hz).1
    refine sign_drop hq hu hv hb hs hg hf (by rw [mul_comm,hz',mul_comm]) ?_
    intro h
    rw [h] at hz'
    exact hn (Prod.ext h (Nat.eq_of_mul_eq_mul_left hv0 hz'))
  · exact fun h => False.elim (h (Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,by positivity⟩))

