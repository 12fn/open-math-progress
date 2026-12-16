import UniqueSign
open Finset OMA.S_oeis_a268298
namespace A268298


lemma sign_drop {q u v a b : ℕ} (hq : 2 < q) (hu : 0 < u) (hv : 1 < v)
    (hb : 2*(u*v)<q*(q-1)) (hs : q ∣ v-1 ∨ q ∣ v+1)
    (ha : 0 < a) (hb' : 0 < b) (he : a*b=u*v) (hne : b≠v) :
    reducedG q a b = 0 := by
  by_cases hb1 : b=1
  · subst b
    exact reduced_unit hq
  have hh : ¬(q ∣ b-1 ∨ q ∣ b+1) := fun hs' =>
    hne (sign_unique hq hu hv hb hs ha (by omega) he hs')
  rw [not_or] at hh
  simp [reducedG,hb1,hh.1,hh.2]

lemma sign_test {q t x y : ℕ} (hq : 2 < q) (ht : 0 < t)
    (hx : 1 < x) (hy : 0 < y) (h3 : ¬3 ∣ x) (ht3 : 3 ∣ t)
    (hb : 2*(t*(x*y))<q*(q-1)) (hs : q ∣ x-1 ∨ q ∣ x+1) :
    reduced q t (x*y) = reducedG q (t*y) x := by
  have hx0 : 0 < x := by omega
  rw [show t*(x*y)=t*y*x by ring] at hb
  have drop := fun {a b : ℕ} => sign_drop (a:=a) (b:=b) hq (by positivity : 0<t*y) hx hb hs
  have aux (z : ℕ × ℕ) (hz : z ∈ (x*y).divisorsAntidiagonal) :
      reducedG q z.1 (t*z.2)=0 := by
    have hf := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
    have hg := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
    have he := (Nat.mem_divisorsAntidiagonal.mp hz).1
    exact drop hf (by positivity) (by rw [mul_left_comm,he];ring)
      (fun h => h3 (h ▸ dvd_mul_of_dvd_left ht3 _))
  rw [reduced,sum_eq_single (x,y)]
  · have hm : (x,y) ∈ (x*y).divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr (show x*y=x*y ∧ x*y≠0 from ⟨rfl,by positivity⟩)
    rw [aux (x,y) hm,sub_zero]
  · intro z hz hn
    have hf := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
    have hg := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
    have he := (Nat.mem_divisorsAntidiagonal.mp hz).1
    rw [aux z hz,sub_zero]
    refine drop (by positivity) hf (by rw [mul_assoc,mul_comm z.2,he];ring) ?_
    intro he'
    rw [he'] at he
    exact hn (Prod.ext he' (Nat.eq_of_mul_eq_mul_left hx0 he))
  · exact fun h => False.elim (h (Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,by positivity⟩))

