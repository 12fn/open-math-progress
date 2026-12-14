import UniqueDrop
open Finset OMA.S_oeis_a268298
namespace A268298


lemma sign_flip {q t x y : ℕ} (hq : 2 < q) (ht : 0 < t)
    (hx : 1 < t*x) (hy : 0 < y) (h3 : ¬3 ∣ y*x) (ht3 : 3 ∣ t)
    (hb : 2*(t*(y*x))<q*(q-1)) (hs : q ∣ t*x-1 ∨ q ∣ t*x+1) :
    reduced q t (y*x) = -reducedG q y (t*x) := by
  have hx0 : 0 < x := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hx;omega)
  rw [show t*(y*x)=y*(t*x) by ring] at hb
  have drop := fun {a b : ℕ} => sign_drop (a:=a) (b:=b) hq hy hx hb hs
  have aux (z : ℕ × ℕ) (hz : z ∈ (y*x).divisorsAntidiagonal) :
      reducedG q (t*z.2) z.1=0 := by
    have hf := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
    have hg := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
    have he := (Nat.mem_divisorsAntidiagonal.mp hz).1
    refine drop (by positivity) hf (by rw [mul_assoc,mul_comm z.2,he];ring) ?_
    intro h
    rw [h] at he
    exact h3 (he ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht3 _) _)
  rw [reduced,sum_eq_single (y,x)]
  · have hm : (y,x) ∈ (y*x).divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,by positivity⟩
    rw [aux (y,x) hm,zero_sub]
  · intro z hz hn
    have hf := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
    have hg := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
    have he := (Nat.mem_divisorsAntidiagonal.mp hz).1
    rw [aux z hz,zero_sub,neg_eq_zero]
    refine drop hf (by positivity) (by rw [mul_left_comm,he];ring) ?_
    intro he'
    have hj := Nat.eq_of_mul_eq_mul_left ht he'
    rw [hj] at he
    exact hn (Prod.ext (Nat.eq_of_mul_eq_mul_right hx0 he) hj)
  · exact fun h => False.elim (h (Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,by positivity⟩))

