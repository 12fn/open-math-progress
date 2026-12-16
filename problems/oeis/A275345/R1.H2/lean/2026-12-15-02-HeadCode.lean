import TailClass
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


def swiftChoose (n k : ℕ) := n.descFactorial k / k.factorial

lemma swiftChoose_correct (n k : ℕ) : swiftChoose n k = n.choose k := by
  rw [swiftChoose,Nat.descFactorial_eq_factorial_mul_choose,Nat.mul_div_cancel_left _
    (Nat.factorial_pos _)]

def headList (a : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | i, x :: l => x * swiftChoose (a+i) i :: headList a (i+1) l

lemma head_length (a i : ℕ) (l : List ℕ) : (headList a i l).length = l.length := by
  induction l generalizing i <;> simp [headList, *]

lemma head_pick (a i k : ℕ) (l : List ℕ) :
    pickN (headList a i l) k = pickN l k * (a+(i+k)).choose (i+k) := by
  induction l generalizing i k with
  | nil => simp [headList,pickN]
  | cons x xs ih =>
    cases k with
    | zero => simp [headList,pickN,swiftChoose_correct]
    | succ k =>
      rw [headList,pickN,pickN,ih,show i+1+k=i+(k+1) by omega]

def shortCode (a : ℕ) (l : List ℕ) := headList a 0 (codeList l)

lemma short_pick (a : ℕ) (l : List ℕ) (i : ℕ) :
    (pickN (shortCode a l) i : ℝ) =
    (denominator l : ℝ) * ((ladder l i : ℝ) * ((a+i).choose i : ℝ)) := by
  rw [shortCode,head_pick,zero_add,Nat.cast_mul,← mul_assoc]
  congr 1
  exact_mod_cast code_correct l i

variable {s t : Multiset ℕ} {a : ℕ} {u : ℝ}

lemma MatchAt.head_raw (h : MatchAt (a ::ₘ s) t u) :
    u^2 * (∑ k ∈ Finset.range (s.sum+1),
      ((ladder s k : ℝ)*((a+k).choose k : ℝ)) * (u/(1-u))^k) = (1-u)^a := by
  have hn := sub_pos.mpr h.hv
  have he := radix_eval h.hs h.sn h.hu h.hv h.es
  rw [radix,head_formula,map_sub,map_pow,map_sub,map_one,aeval_X,map_mul,map_pow,aeval_X,
    map_sum,sub_eq_zero,Multiset.sum_cons] at he
  apply mul_right_cancel₀ (pow_ne_zero s.sum hn.ne')
  rw [← pow_add,he,mul_assoc,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hh := Finset.mem_range.mp hk
  simp only [map_mul,map_pow,map_sub,map_one,aeval_X,aeval_C,algebraMap_int_eq,
    Int.coe_castRingHom,Int.cast_natCast,div_pow]
  rw [show (1-u)^s.sum = (1-u)^k*(1-u)^(s.sum-k) by
    rw [← pow_add,Nat.add_sub_of_le (by omega)]]
  field_simp

def shortScore (a : ℕ) (c : List ℕ) (y : ℝ) := (1+y)^a * score c y

lemma MatchAt.head_score {l : List ℕ} (h : MatchAt (a ::ₘ l) t u) :
    shortScore a (shortCode a l) (u/(1-u)) = pickN (shortCode a l) 0 := by
  have hn := (sub_pos.mpr h.hv).ne'
  have h1 : 1+u/(1-u)=(1-u)⁻¹ := by field_simp;ring
  rw [shortScore,score,h1,show u/(1-u)/(1-u)⁻¹ = u by field_simp,
    realSum,short_pick,ladder_zero]
  have hl : (shortCode a l).length = (l : Multiset ℕ).sum+1 := by
    rw [shortCode,head_length,code_length]
  rw [hl]
  simp only [short_pick,mul_assoc,← Finset.mul_sum,Int.cast_one,Nat.choose_zero_right,
    Nat.cast_one,mul_one]
  have hf := h.head_raw
  simp only [mul_assoc] at hf
  rw [mul_left_comm (u^2),hf,inv_pow]
  field_simp

end
end Granvik
