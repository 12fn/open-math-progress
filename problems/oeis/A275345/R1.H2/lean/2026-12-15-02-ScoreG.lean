import CodeG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


def evalN (n m : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x*m^(xs.length+1) + n * evalN n m xs

def realSum (l : List ℕ) (z : ℝ) :=
  ∑ k ∈ Finset.range l.length, (pickN l k : ℝ) * z^k

def score (l : List ℕ) (z : ℝ) := (z/(1+z))^2 * realSum l z

lemma realSum_cons (x : ℕ) (xs : List ℕ) (z : ℝ) :
    realSum (x::xs) z = x + z * realSum xs z := by
  rw [realSum,List.length_cons,Finset.sum_range_succ',realSum,Finset.mul_sum,add_comm]
  simp only [pickN,pow_zero,mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ];ring

lemma realSum_rat {m : ℕ} (hm : 0 < m) (n : ℕ) (l : List ℕ) :
    (evalN n m l : ℝ) = (m : ℝ)^l.length * realSum l (n/(m:ℝ)) := by
  induction l with
  | nil => simp [evalN,realSum]
  | cons x xs ih =>
    rw [evalN,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,ih,realSum_cons,List.length_cons,Nat.cast_pow,
      pow_succ]
    field_simp

lemma score_mono (l : List ℕ) {y z : ℝ} (hy : 0 ≤ y) (h : y ≤ z) :
    score l y ≤ score l z := by
  have hz := hy.trans h
  have hv : y/(1+y) ≤ z/(1+z) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  unfold score realSum
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) hv _) ?_ (by positivity) (by positivity)
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hy h _) (by positivity))

lemma MatchAt.raw_score {s t : Multiset ℕ} {u : ℝ} (h : MatchAt s t u) :
    u^2 * (∑ k ∈ Finset.range (s.sum+1), (ladder s k : ℝ) * (u/(1-u))^k) = 1 := by
  have h0 := h.hu
  have h1 := h.hv
  have hne : 1-u ≠ 0 := by linarith
  have hn : 0 < 1-u := by linarith
  have he := radix_eval h.hs h.sn h.hu h.hv h.es
  rw [radix,gen_closed,map_sub,map_pow,map_sub,map_one,aeval_X,map_mul,map_pow,aeval_X,
    map_sum,sub_eq_zero] at he
  apply mul_right_cancel₀ (pow_ne_zero s.sum hn.ne')
  rw [one_mul]
  nth_rw 2 [he]
  rw [mul_assoc,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hh := Finset.mem_range.mp hk
  simp only [map_mul,map_pow,map_sub,map_one,aeval_X,aeval_C,algebraMap_int_eq,
    Int.coe_castRingHom,ladder,div_pow]
  rw [show (1-u)^s.sum = (1-u)^k*(1-u)^(s.sum-k) by
    rw [← pow_add,Nat.add_sub_of_le (by omega)]]
  field_simp

lemma MatchAt.score_eq {l : List ℕ} {t : Multiset ℕ} {u : ℝ}
    (h : MatchAt l t u) :
    score (codeList l) (u/(1-u)) = pickN (codeList l) 0 := by
  let s : Multiset ℕ := l
  have h0 := h.hu
  have h1 := h.hv
  have hne : 1-u ≠ 0 := by linarith
  have hc (i : ℕ) : (pickN (codeList l) i : ℝ) = (denominator s : ℝ) * ladder s i := by
    exact_mod_cast code_correct l i
  rw [score,show u/(1-u)/(1+u/(1-u)) = u by rw [show 1+u/(1-u) = (1-u)⁻¹ by field_simp; ring]; field_simp,realSum,code_length,hc,ladder_zero]
  simp only [hc,mul_assoc,← Finset.mul_sum,Int.cast_one,mul_one]
  rw [mul_left_comm,h.raw_score,mul_one]

end
end Granvik
