import LongPrefix
open Finset OMA.S_oeis_a268298
namespace A268298

lemma dyadic_tail (u v s : ℕ) :
    (∑ j ∈ range (s+3+1), G (v*2^(s+3-j)) (u*2^j)) =
      (∑ j ∈ range s, G (v*2^(s+3-j)) (u*2^j)) +
      G (8*v) (u*2^s) + G (4*v) (2*(u*2^s)) + G (2*v) (4*(u*2^s)) +
      G v (8*(u*2^s)) := by
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,
    show s+3-s=3 by omega,show s+3-(s+1)=2 by omega,show s+3-(s+2)=1 by omega,
    Nat.sub_self,pow_zero,mul_one]
  ring_nf

lemma dyadic_low {u v s : ℕ} (hu : 0 < u) (hv : v=27 ∨ 81 ≤ v) (ho : Odd v)
    (hl : u*2^s < 2*v) (hh : v < 2*(u*2^s)) (hz : s=0 → u<v) :
    ∑ j ∈ range (s+3+1), G (v*2^(s+3-j)) (u*2^j) < 0 := by
  rw [dyadic_tail]
  have hv0 : 27 ≤ v := by omega
  cases s with
  | zero =>
    simp only [sum_range_zero,zero_add,pow_zero,mul_one] at *
    have he := end_terms (K:=8) (.inl rfl) hu (hz trivial).le ho (by omega)
    have hg := penultimate hv0 (hz trivial) hh
    omega
  | succ s =>
    have he : Even (u*2^(s+1)) := by rw [pow_succ,← mul_assoc];exact even_two.mul_left _
    have hi := last_three hv he hl hh (fun h => (by obtain ⟨w,hw⟩ := he;obtain ⟨z,hz⟩ := ho;omega))
    cases s with
    | zero =>
      norm_num only [sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,pow_zero,mul_one,
        pow_one,show (2:ℕ)^4=16 by decide] at *
      have h := end_terms (K:=16) (.inr rfl) hu (by omega) ho (by omega)
      rw [mul_comm v 16,show 8*(u*2)=16*u by omega]
      omega
    | succ s =>
      have h0 := long_prefix (s:=s) hu hl
      have h1 := even_neg (by omega : 1 < v) (by positivity : 0 < 4*(u*2^(s+2))) (.inl ho)
      rw [show 2*(4*(u*2^(s+2)))=8*(u*2^(s+2)) by ring] at h1
      rw [show s+1+1=s+2 by omega,show s+2+3=s+5 by omega]
      rw [show s+1+1=s+2 by omega] at hi
      omega
