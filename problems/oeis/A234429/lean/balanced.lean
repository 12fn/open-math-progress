import blocks

open OMA.S_oeis_a234429
namespace A234429

def blockVal (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | d::l => blockVal B l * B + d

lemma blockVal_sum (k : ℕ) (l : List ℕ) (hb : ∀ d∈l, d<10^k) :
    digitSum (blockVal (10^k) l) = (l.map digitSum).sum := by
  induction l with
  | nil => simp [blockVal,digitSum]
  | cons d l ih =>
    rw [blockVal,decimal_join _ _ _ (hb d (by simp)),ih (fun i hi => hb i (by simp [hi]))]
    simp [Nat.add_comm]

lemma blockVal_lt (B : ℕ) (l : List ℕ) (_hB : 0<B) (hb : ∀ d∈l, d<B) :
    blockVal B l<B^l.length := by
  induction l with
  | nil => simp [blockVal]
  | cons d l ih =>
    have hd := hb d (by simp)
    have hh := ih (fun i hi => hb i (by simp [hi]))
    simp only [blockVal,List.length_cons,pow_succ]
    nlinarith [Nat.mul_le_mul_right B (show blockVal B l+1≤B^l.length by omega)]

def balancedPoly (B : ℕ) := B^4+B^2-(B+1)

lemma balanced_polynomial_add (B : ℕ) (hB : 2≤B) :
    balancedPoly B + (B+1) = B^4+B^2 := by
  exact Nat.sub_add_cancel (by nlinarith [sq_nonneg (B-1:ℤ),Nat.le_self_pow (by decide : 4≠0) B])

lemma balanced_linear_value (B w : ℕ) (hB : 2≤B) (hw : 0<w) (hwB : w<B) :
    w*balancedPoly B=blockVal B [B-w,B-w-1,w-1,0,w] := by
  have he := balanced_polynomial_add B hB
  simp [blockVal]
  zify [show w≤B by omega,show 1≤B-w by omega,show 1≤w by omega] at *
  linear_combination (w:ℤ)*he

lemma balanced_linear (k w : ℕ) (hw : 0<w) (hwB : w<10^k) :
    digitSum (w*balancedPoly (10^k))=18*k := by
  let B := 10^k
  change digitSum (w*balancedPoly B)=_
  rw [balanced_linear_value B w (by omega) hw hwB,blockVal_sum]
  · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    have h0 : digitSum 0=0 := by decide
    have h1 := decimal_complement k (B-w) (w-1) (by change _=B; omega)
    have h2 := decimal_complement k (B-w-1) w (by change _=B; omega)
    omega
  · simpa only [List.mem_cons,List.not_mem_nil,or_false] using
      (show ∀ d : ℕ, d=B-w ∨ d=B-w-1 ∨ d=w-1 ∨ d=0 ∨ d=w → d<B by omega)

def squareBlockList (B v : ℕ) := [v,2*v,B-v,B-2*v-1,B-v-1,B-2*v-1,2*v-1,0,v]

lemma balanced_square_value (B v : ℕ) (hv : 0<v) (hvB : 2*v<B) :
    v*(balancedPoly B)^2 = blockVal B (squareBlockList B v) := by
  have he := balanced_polynomial_add B (by omega)
  simp [blockVal,squareBlockList]
  zify [show v≤B by omega,show 2*v≤B by omega,show 1≤B-v by omega,
    show 1≤B-2*v by omega,show 1≤2*v by omega] at *
  have h : (balancedPoly B:ℤ)=B^4+B^2-((B:ℤ)+1) := by linarith
  rw [h]
  ring

lemma decimal_pred (n : ℕ) (hn : n%10≠0) : digitSum n=digitSum (n-1)+1 := by
  rw [decimal_split n,decimal_split (n-1),show (n-1)/10=n/10 by omega]
  omega

lemma balanced_square (k v : ℕ) (hv : 0<v) (hvB : 2*v<10^k)
    (h1 : v%10≠0) (h2 : (2*v)%10≠0) :
    digitSum (v*(balancedPoly (10^k))^2)=36*k := by
  let B := 10^k
  rw [balanced_square_value _ _ hv hvB,blockVal_sum]
  · change (List.map digitSum (squareBlockList B v)).sum=36*k
    simp only [squareBlockList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    have h0 : digitSum 0=0 := by decide
    have he1 := decimal_complement k (B-v) (v-1) (by change _=B; omega)
    have he2 := decimal_complement k (B-2*v-1) (2*v) (by change _=B; omega)
    have he3 := decimal_complement k (B-v-1) v (by change _=B; omega)
    have hp1 := decimal_pred v h1
    have hp2 := decimal_pred (2*v) h2
    omega
  · simp only [squareBlockList,List.mem_cons,List.not_mem_nil,or_false]
    omega

lemma balanced_square_lt (k v : ℕ) (hv : 0<v) (hvB : 2*v<10^k) :
    v*(balancedPoly (10^k))^2 < (10^k)^9 := by
  rw [balanced_square_value _ _ hv hvB]
  exact blockVal_lt _ (squareBlockList _ _) (by positivity) (by
    simp only [squareBlockList,List.mem_cons,List.not_mem_nil,or_false]
    omega)

theorem progression_digit_sum (A t k : ℕ) (hA : 0<A) (ht : t%10=1)
    (hq : 2*t^2<10^k) (hw : 2*A*t<10^k) :
    digitSum ((A*(10^k)^9+t*balancedPoly (10^k))^2)=digitSum (A^2)+54*k := by
  let B := 10^k
  let P := balancedPoly B
  have htpos : 0<t := by omega
  have htwo : 0<2*A*t := by positivity
  have hcross : 2*A*t*P < B^9 := by
    rw [show P=balancedPoly B by rfl,balanced_linear_value _ _ (by omega) htwo hw]
    have hsmall := blockVal_lt B [B-2*A*t,B-2*A*t-1,2*A*t-1,0,2*A*t]
      (by dsimp [B]; positivity) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)
    exact hsmall.trans_le (Nat.pow_le_pow_right (by dsimp [B]; positivity) (by simp))
  have hsquare : (t*P)^2<B^9 := by
    rw [mul_pow]
    exact balanced_square_lt _ _ (by positivity) hq
  have hv : t^2%10=1 := by rw [Nat.pow_mod,ht]
  have hv2 : (2*t^2)%10=2 := by omega
  have hsq := separated_square_of A (t*P) (k*9)
    (by rw [pow_mul,← mul_assoc]; exact hcross) (by rwa [pow_mul])
  rw [pow_mul] at hsq
  change digitSum ((A*B^9+t*P)^2)=_
  rw [hsq,← mul_assoc,mul_pow,balanced_linear _ _ htwo hw,
    balanced_square _ _ (by positivity) hq (by omega) (by omega)]
  omega

end A234429
