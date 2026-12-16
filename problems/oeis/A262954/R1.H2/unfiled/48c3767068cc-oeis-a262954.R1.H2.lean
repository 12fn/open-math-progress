import OMAReductions.R_oeis_a262954_R1

open OMA.S_oeis_a262954
namespace A262954

def exceptions : Finset ℕ := {1, 9, 13, 89, 449, 524, 1049, 2164, 14969, 51334}

def GoalAt (n : ℕ) := (0 < n → 0 < a n) ∧ (a n = 1 → n ∈ exceptions)

theorem finitePairs (n : ℕ) : Set.Finite {p : ℕ × ℕ | P n p.1 p.2} := by
  apply ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset
  rintro ⟨x,y⟩ ⟨hy,z,hz⟩
  change x ≤ n ∧ y ≤ n
  change x ^ 4 + y * (y + 1) / 2 + z ^ 2 = n ∨ x ^ 4 + y * (y + 1) / 2 + 8 * z ^ 2 = n at hz
  have hx := Nat.le_self_pow (n := 4) (by decide) x
  have ht : 2 * y ≤ y * (y + 1) := by nlinarith
  omega

theorem ofTwo {n x y u v : ℕ} (h : P n x y) (k : P n u v) (d : x ≠ u ∨ y ≠ v) :
    GoalAt n := by
  have ha : 1 < a n := (Set.one_lt_ncard (finitePairs n)).mpr
    ⟨(x,y), h, (u,v), k, by simp; tauto⟩
  exact ⟨fun _ => by omega, fun _ => by omega⟩

def sqMask : ℕ → ℕ
  | 0 => 0
  | z+1 => sqMask z ||| (2 ^ (z^2) ||| 2 ^ (8*z^2))

def extend (A B : ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
  (A.1 ||| (B.1 <<< i), A.2 ||| (B.2 <<< i) ||| (A.1 &&& (B.1 <<< i)))

def accumulate (f : ℕ → ℕ) (B : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | i+1 => extend (accumulate f B i) B (f i)

def tMask := accumulate (fun i => (i+1)*(i+2)/2) (sqMask 1001,0) 1414
def xMask := accumulate (fun i => i^4) tMask 32
def singles : ℕ := 2^1 ||| 2^9 ||| 2^13 ||| 2^89 ||| 2^449 ||| 2^524 ||| 2^1049 |||
  2^2164 ||| 2^14969 ||| 2^51334

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem covered :
    ((xMask.2 ||| (xMask.1 &&& singles) ||| 2^0) &&& (2^1000001 - 1)) = 2^1000001 - 1 := by
  decide +kernel

theorem sqMask_sound (k n : ℕ) (h : (sqMask k).testBit n = true) :
    ∃ z : ℕ, z^2 = n ∨ 8*z^2 = n := by
  induction k with
  | zero => simp [sqMask] at h
  | succ k ih =>
    simp only [sqMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq] at h
    exact h.elim ih (fun hz => ⟨k,hz⟩)

def Hit (f : ℕ → ℕ) (A n i : ℕ) := f i ≤ n ∧ A.testBit (n - f i) = true

theorem first_hit (f : ℕ → ℕ) (B : ℕ × ℕ) (k n : ℕ)
    (h : (accumulate f B k).1.testBit n = true) : ∃ i < k, Hit f B.1 n i := by
  induction k with
  | zero => simp [accumulate] at h
  | succ k ih =>
    rw [accumulate, extend, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨i,hi,hh⟩ := ih h
      exact ⟨i, by omega, hh⟩
    · exact ⟨k, by omega, by simpa [Hit, Nat.testBit_shiftLeft] using h⟩

theorem second_hit (f : ℕ → ℕ) (B : ℕ × ℕ) (k n : ℕ)
    (h : (accumulate f B k).2.testBit n = true) :
    (∃ i < k, Hit f B.2 n i) ∨
      ∃ i j, i < j ∧ j < k ∧ Hit f B.1 n i ∧ Hit f B.1 n j := by
  induction k with
  | zero => simp [accumulate] at h
  | succ k ih =>
    simp only [accumulate, extend, Nat.testBit_or, Bool.or_eq_true,
      Nat.testBit_and, Bool.and_eq_true] at h
    rcases h with (h | h) | ⟨h₁,h₂⟩
    · rcases ih h with ⟨i,hi,hh⟩ | ⟨i,j,hij,hj,hi',hj'⟩
      · exact .inl ⟨i, by omega, hh⟩
      · exact .inr ⟨i,j,hij,by omega,hi',hj'⟩
    · exact .inl ⟨k, by omega, by simpa [Hit, Nat.testBit_shiftLeft] using h⟩
    · obtain ⟨i,hi,hh⟩ := first_hit _ _ _ _ h₁
      exact .inr ⟨i,k,hi,by omega,hh,by simpa [Hit, Nat.testBit_shiftLeft] using h₂⟩

theorem pair_of_hit {n x i : ℕ} (hx : x^4 ≤ n)
    (h : Hit (fun j => (j+1)*(j+2)/2) (sqMask 1001) (n-x^4) i) : P n x (i+1) := by
  obtain ⟨hi,hz⟩ := h
  obtain ⟨z,hz⟩ := sqMask_sound _ _ hz
  refine ⟨by omega,z,?_⟩
  dsimp at hi hz
  rw [show i+1+1 = i+2 by omega]
  omega

theorem pair_of_first {n x : ℕ} (h : Hit (fun j => j^4) tMask.1 n x) : ∃ y, P n x y := by
  obtain ⟨hx,ht⟩ := h
  obtain ⟨i,_,hi⟩ := first_hit _ _ _ _ ht
  exact ⟨i+1, pair_of_hit hx hi⟩

theorem goal_of_second {n : ℕ} (h : xMask.2.testBit n = true) : GoalAt n := by
  rcases second_hit _ _ _ _ h with ⟨x,_,hx,ht⟩ | ⟨x,u,hxu,_,hx,hu⟩
  · rcases second_hit _ _ _ _ ht with ⟨i,_,_,hi⟩ | ⟨i,j,hij,_,hi,hj⟩
    · simp at hi
    · exact ofTwo (pair_of_hit hx hi) (pair_of_hit hx hj) (.inr (by omega))
  · obtain ⟨y,hy⟩ := pair_of_first hx
    obtain ⟨v,hv⟩ := pair_of_first hu
    exact ofTwo hy hv (.inl hxu.ne)

theorem small {n : ℕ} (hn : 0 < n) (h : n ≤ 1000000) : GoalAt n := by
  have hc := congrArg (fun m : ℕ => m.testBit n) covered
  have hn' : n < 1000001 := by omega
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one,
    hn', decide_true, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with (h2 | ⟨h1,he⟩) | h0
  · exact goal_of_second h2
  · obtain ⟨x,_,hx⟩ := first_hit _ _ _ _ h1
    obtain ⟨y,hy⟩ := pair_of_first hx
    refine ⟨fun _ => (Set.ncard_pos (finitePairs n)).mpr ⟨(x,y),hy⟩, fun _ => ?_⟩
    simp only [singles, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at he
    simpa only [exceptions, Finset.mem_insert, Finset.mem_singleton, eq_comm, or_assoc] using he
  · omega

namespace Pack
open Finset
open scoped Classical
variable {s t i j n m d w k X Y Z r H L U K : ℕ} {f : ℕ → ℕ}

def tree (w : ℕ) (f : ℕ → ℕ) (K : ℕ) : ℕ → ℕ → ℕ
  | 0,s => if s < K then 1 else 0
  | d+1,s => if s < K then
      tree w f K d s + (tree w f K d (s+2^d) <<< (w*(f (s+2^d)-f s)))
    else 0

def series (w : ℕ) (f : ℕ → ℕ) (K d : ℕ) :=
  tree w f K d 0 <<< (w*f 0)

def unitSum (w K : ℕ) := ((1 <<< (w*K))-1)/(2^w-1)

def tri (i : ℕ) := (i+1)*(i+2)/2
def fourth (x : ℕ) := x^4
def quad (x : ℕ) := x^2
def plus (x : ℕ) := 8*(x+1)^2

def total (w X Y Z H : ℕ) :=
  series w fourth X (Nat.log 2 X + 1) *
    (series w tri Y (Nat.log 2 Y + 1) *
      (series w quad Z (Nat.log 2 Z + 1) + series w plus H (Nat.log 2 H + 1)))


theorem tree_sum (hf : Monotone f) (w K d s : ℕ) :
    tree w f K d s * (2^w)^f s =
      ∑ i ∈ range (2^d), if s+i < K then (2^w)^f (s+i) else (0:ℕ) := by
  induction d generalizing s with
  | zero => by_cases h : s < K <;> simp [tree,h]
  | succ d ih =>
    rw [tree]
    split
    next h =>
      rw [pow_succ,mul_two,sum_range_add,add_mul,ih, Nat.shiftLeft_eq,mul_assoc,
        pow_mul,← pow_add, Nat.sub_add_cancel (hf (Nat.le_add_right _ _)), ih]
      simp only [add_assoc]
    next h =>
      rw [zero_mul]
      exact (sum_eq_zero fun i _ => if_neg (by omega)).symm

theorem series_eq (hf : Monotone f) (w K : ℕ) :
    series w f K (Nat.log 2 K+1) = ∑ i ∈ range K, (2^w)^f i := by
  rw [series,Nat.shiftLeft_eq,pow_mul,tree_sum hf]
  simp only [zero_add,← sum_filter]
  have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) K
  congr 1
  ext i
  simp only [mem_filter,mem_range]
  omega

theorem base_large (hw : 0 < w) : 2 ≤ (2:ℕ)^w :=
  Nat.le_self_pow hw.ne' _

theorem unit_eq (hw : 0 < w) (K : ℕ) :
    unitSum w K = ∑ i ∈ range K, (2^w)^i := by
  rw [unitSum,Nat.shiftLeft_eq,one_mul,pow_mul,Nat.geomSum_eq (base_large hw)]

def encode (w K : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range K, (2^w)^i*f i

theorem encode_step (w K : ℕ) (f : ℕ → ℕ) : encode w (K+1) f =
    f 0 + 2^w * encode w K (fun i => f (i+1)) := by
  rw [encode,encode,sum_range_succ',pow_zero,one_mul,add_comm,mul_sum]
  simp only [pow_succ',mul_assoc]

theorem digits (h : n < K) (hf : ∀ i, f i < 2^w) :
    encode w K f / 2^(w*n) % 2^w = f n := by
  induction K generalizing f n with
  | zero => omega
  | succ K ih =>
    rw [encode_step]
    cases n with
    | zero => simp [Nat.mod_eq_of_lt (hf 0)]
    | succ n =>
      rw [Nat.mul_succ,add_comm (w*n),pow_add,← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (hf 0),zero_add]
      exact ih (by omega) (fun i => hf _)

theorem initial (hw : 0 < w) (h : U ≤ K) (c : ℕ) :
    c*unitSum w U = encode w K (fun i => if i < U then c else 0) := by
  rw [unit_eq hw,mul_sum,encode]
  apply sum_subset_zero_on_sdiff (range_mono h)
  · intro i hi
    rw [if_neg (fun hi' => (mem_sdiff.mp hi).2 (mem_range.mpr hi')),mul_zero]
  intro i hi
  rw [if_pos (mem_range.mp hi),mul_comm]


abbrev Choice (Z H : ℕ) := Fin Z ⊕ Fin H
abbrev Box (X Y Z H : ℕ) := Fin X × Fin Y × Choice Z H

def term : Choice Z H → ℕ
  | .inl z => quad z.val
  | .inr z => plus z.val

def position (p : Box X Y Z H) := fourth p.1.val + tri p.2.1.val + term p.2.2
def hits (X Y Z H n : ℕ) := {p ∈ (univ : Finset (Box X Y Z H)) | position p = n}

theorem good (p : Box X Y Z H) (he : position p = n) :
    P n (p.1.val) (p.2.1.val+1) := by
  rcases p with ⟨x,y,(z|z)⟩
  · exact ⟨Nat.succ_pos _,z.val,.inl he⟩
  exact ⟨Nat.succ_pos _,z.val+1,.inr he⟩

theorem term_sum (w Z H : ℕ) :
    series w quad Z (Nat.log 2 Z+1) + series w plus H (Nat.log 2 H+1) =
    ∑ u : Choice Z H, (2^w)^term u := by
  have hq : Monotone quad := by intro a b hab; unfold quad;gcongr
  have hp : Monotone plus := by intro a b hab; unfold plus;gcongr
  rw [series_eq hq,series_eq hp,Fintype.sum_sum_type]
  exact congrArg₂ (·+·) (Fin.sum_univ_eq_sum_range (fun i => (2^w)^quad i) _).symm
    (Fin.sum_univ_eq_sum_range (fun i => (2^w)^plus i) _).symm

theorem as_sum (w X Y Z H : ℕ) : total w X Y Z H =
    ∑ p : Box X Y Z H, (2^w)^position p := by
  have ht : Monotone tri := by intro a b hab; unfold tri;gcongr
  have hx : Monotone fourth := by intro a b hab; unfold fourth;gcongr
  rw [total,series_eq hx,series_eq ht,term_sum,
      ← Fin.sum_univ_eq_sum_range (fun i => (2^w)^fourth i),
      ← Fin.sum_univ_eq_sum_range (fun i => (2^w)^tri i)]
  rw [sum_mul,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [sum_mul,mul_sum,Fintype.sum_prod_type]
  simp only [position,pow_add,mul_assoc,mul_sum]

theorem encoded (w U X Y Z H : ℕ) : ∃ K, U ≤ K ∧
    total w X Y Z H = encode w K (fun n => (hits X Y Z H n).card) := by
  let S := (univ : Finset (Box X Y Z H))
  let K := S.sup position + 1 + U
  have hl : ∀ p ∈ S, position p ∈ range K := by
    intro p hp
    have hh : position p ≤ S.sup position := le_sup (f := position) hp
    rw [mem_range]
    unfold K; omega
  refine ⟨K,by unfold K;omega,?_⟩
  rw [as_sum,encode,← sum_fiberwise_of_maps_to hl (fun p => (2^w)^position p)]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm,← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

end Pack
end A262954

namespace A262954.Pack
open Finset
open scoped Classical
variable {s t i j n m d w k X Y Z r H L U K A R : ℕ} {f : ℕ → ℕ}

/- Each digit of the binary product counts triangular and square summands.
Equality in the digit sum bound certifies that there were no carries.
The second product then counts distinct fourth powers. -/
def coeff (A i : ℕ) := A / 2^(7*i) % 2^7

def stripe (K A j : ℕ) := (A >>> (7*j)) &&& ((2^7-1)*unitSum 28 K)

def checksum (K A : ℕ) :=
  stripe K A 0 % (2^28-1) + stripe K A 1 % (2^28-1) +
  stripe K A 2 % (2^28-1) + stripe K A 3 % (2^28-1)

def binary (Y Z H : ℕ) :=
  series 7 tri Y (Nat.log 2 Y+1) *
    (series 7 quad Z (Nat.log 2 Z+1) + series 7 plus H (Nat.log 2 H+1))

def join6 (A : ℕ) :=
  let V := (A >>> 1) ||| (A >>> 2)
  let B := V ||| (V >>> 2)
  B ||| (V >>> 4)

def present (U A : ℕ) := (A ||| join6 A) &&& unitSum 7 U

theorem coeff_next (A i : ℕ) : coeff A (i+1) = coeff (A/128) i := by
  rw [coeff,coeff,Nat.mul_succ,add_comm (7*i),pow_add,Nat.div_div_eq_div_mul]
  rfl

theorem carry (K c : ℕ) (f : ℕ → ℕ) (he : A=c+encode 7 K f) :
    (∑ i ∈ range K, coeff A i) ≤ c+∑ i ∈ range K, f i ∧
    ((∑ i ∈ range K, coeff A i) = c+∑ i ∈ range K, f i →
      ∀ i<K, coeff A i = (if i=0 then c else 0)+f i) := by
  induction K generalizing A c f with
  | zero => simp
  | succ K ih =>
    let g := fun i => f (i+1)
    have ha : A = (c+f 0)+128*encode 7 K g := by rw [he,encode_step,← add_assoc];rfl
    have hd : A/128 = (c+f 0)/128 + encode 7 K g := by
      rw [ha,Nat.add_mul_div_left _ _ (by decide)]
    have h₀ : coeff A 0 = (c+f 0)%128 := by simp [coeff,ha]
    obtain ⟨hl,hh⟩ := ih _ g hd
    rw [sum_range_succ',sum_range_succ']
    simp_rw [coeff_next]
    unfold g at hl hh
    refine ⟨by omega, fun h => ?_⟩
    have hc : (c+f 0)/128=0 := by omega
    specialize hh (by omega)
    rintro (_|i) hi
    · simp;omega
    simp [coeff_next,hh i (by omega),hc]

theorem total_digits (he : A=encode 7 K f)
    (h : (∑ i ∈ range K, f i) ≤ ∑ i ∈ range K, coeff A i) :
    ∀ i<K, coeff A i = f i := by
  obtain ⟨hl,hh⟩ := carry K 0 f (show A=0+encode 7 K f by rwa [zero_add])
  simpa using hh (by omega)

theorem pad (hl : K≤U) (w : ℕ) (f : ℕ → ℕ) :
    encode w K f = encode w U (fun i => if i<K then f i else 0) := by
  rw [encode,encode]
  apply sum_subset_zero_on_sdiff (range_mono hl)
  · intro i hi
    rw [if_neg (fun hi' => (mem_sdiff.mp hi).2 (mem_range.mpr hi')),mul_zero]
  intro i hi
  rw [if_pos (mem_range.mp hi)]

theorem extract (hj : j<w) (hf : ∀ i, f i < 2^w) (K i : ℕ) :
    (encode w K f).testBit (j+w*i) = if i<K then (f i).testBit j else false := by
  have hh : ∀ i, (if i<K then f i else 0) < 2^w := by intro i;split;apply hf;positivity
  rw [pad (show K ≤ K+i+1 by omega), Nat.testBit_add]
  have hd := digits (w:=w) (show i<K+i+1 by omega) hh
  have he := congrArg (fun a => a.testBit j) hd
  simp only [Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and] at he
  rw [he];split <;> simp

theorem coeff_bit (hj : j<7) (A i : ℕ) :
    (coeff A i).testBit j = A.testBit (j+7*i) := by
  rw [coeff,Nat.testBit_mod_two_pow,Nat.testBit_add A,decide_eq_true hj,Bool.true_and]

theorem region (hw : 0<w) (hj : j<w) (hv : t≤w) (K i : ℕ) :
    ((2^t-1)*unitSum w K).testBit (j+w*i) = (decide (i<K) && decide (j<t)) := by
  have h : ∀ i : ℕ, (if i<K then 2^t-1 else 0) < 2^w := by
    have := Nat.pow_le_pow_right (show 0<2 by decide) hv
    have : 0<(2:ℕ)^w := by positivity
    intro i;split <;> omega
  rw [initial hw (le_refl K),extract hj h]
  split <;> simp_all [Nat.testBit_two_pow_sub_one]

theorem stripe_eq (K A r : ℕ) :
    stripe K A r = encode 28 K (fun i => coeff A (4*i+r)) := by
  have hf (i : ℕ) : coeff A (4*i+r)<2^28 :=
    (Nat.mod_lt _ (by decide : 0<2^7)).trans (by decide)
  apply Nat.eq_of_testBit_eq
  intro j
  let a := j%28
  let b := j/28
  have ha : a<28 := Nat.mod_lt _ (by decide)
  rw [show j=a+28*b from (Nat.mod_add_div j 28).symm, stripe,Nat.testBit_and,
    Nat.testBit_shiftRight,region (by decide : 0<28) ha (by decide : 7≤28),
    extract ha hf]
  by_cases h : b<K
  · by_cases ht : a<7
    · rw [if_pos h,coeff_bit ht,decide_eq_true ht,decide_eq_true h,
        Bool.true_and,Bool.and_true,show 7*r+(a+28*b) = a+7*(4*b+r) by omega]
    have hn : coeff A (4*b+r)<2^a :=
      (Nat.mod_lt _ (by decide : 0<2^7)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [h,ht,Nat.testBit_eq_false_of_lt hn]
  simp [h]

theorem stripe_bound (K A j : ℕ) :
    stripe K A j % (2^28-1) ≤ ∑ i ∈ range K, coeff A (4*i+j) := by
  have h : stripe K A j ≡ ∑ i ∈ range K, coeff A (4*i+j) [MOD 2^28-1] := by
    rw [stripe_eq,encode]
    apply Nat.ModEq.sum
    intro i _
    simpa using ((Nat.modEq_sub (by decide : 1≤2^28)).pow i).mul_right (coeff A (4*i+j))
  exact (le_of_eq h).trans (Nat.mod_le ..)

theorem quartets (A K : ℕ) :
    ∑ i ∈ range (4*K), coeff A i =
    (∑ i ∈ range K, coeff A (4*i+0)) + (∑ i ∈ range K, coeff A (4*i+1)) +
      (∑ i ∈ range K, coeff A (4*i+2)) + (∑ i ∈ range K, coeff A (4*i+3)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp only [sum_range_succ,sum_range_zero]
    omega

theorem checksum_bound (K A : ℕ) : checksum K A ≤ ∑ i ∈ range (4*K), coeff A i := by
  rw [checksum,quartets]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (stripe_bound ..) (stripe_bound ..))
    (stripe_bound ..)) (stripe_bound ..)

theorem bin_total (Y Z H : ℕ) : binary Y Z H = total 7 1 Y Z H := by
  have hx : Monotone fourth := by intro a b hab; unfold fourth;gcongr
  rw [total,series_eq hx]
  simp [binary,fourth]

theorem bin_bound (Y Z H K : ℕ) :
    (∑ i ∈ range K, (hits 1 Y Z H i).card) ≤ Y*(Z+H) := by
  unfold hits
  rw [sum_card_fiberwise_eq_card_filter]
  exact (card_filter_le ..).trans_eq (by simp [Box,Choice])

theorem join6_low (h : coeff A n < 2) : (join6 A).testBit (7*n) = false := by
  have hz (j : ℕ) (hj : 0<j) (hh : j<7) : A.testBit (j+7*n) = false := by
    rw [← coeff_bit hh]
    exact Nat.testBit_eq_false_of_lt (h.trans_le (by simpa using Nat.pow_le_pow_right (by decide : 0<2) hj))
  simp only [join6,Nat.testBit_or,Nat.testBit_shiftRight,← add_assoc]
  norm_num [hz]

theorem empty_low (h : coeff A n = 0) :
    (A ||| join6 A).testBit (7*n) = false := by
  have hh := coeff_bit (by decide : 0<7) A n
  rw [zero_add,h] at hh
  rw [Nat.testBit_or,join6_low (by omega),← hh];simp

def flag (A i : ℕ) := if (A ||| join6 A).testBit (7*i) then 1 else (0:ℕ)

theorem flag_le (A i : ℕ) : flag A i ≤ 1 := by unfold flag;split <;> omega

theorem single_bit (j i U : ℕ) (hj : j<7) :
    (unitSum 7 U).testBit (j+7*i) = (decide (i<U) && decide (j<1)) := by
  simpa only [pow_one,show 2-1=1 by rfl,one_mul] using
    region (by decide : 0<7) hj (by decide : 1≤7) U i

theorem pres_eq (U A : ℕ) : present U A = encode 7 U (flag A) := by
  have hf (i) : flag A i<2^7 := (flag_le A i).trans_lt (by decide)
  apply Nat.eq_of_testBit_eq
  intro n
  let j := n%7
  let i := n/7
  have hj : j<7 := Nat.mod_lt _ (by decide)
  rw [show n=j+7*i from (Nat.mod_add_div n 7).symm,present,Nat.testBit_and,single_bit _ _ _ hj,
    extract hj hf]
  by_cases hi : i<U
  · rw [if_pos hi,decide_eq_true hi,Bool.true_and]
    by_cases h : j=0
    · simp only [h,flag,zero_add];split <;> simp_all
    rw [decide_eq_false (by omega : ¬j<1),Bool.and_false]
    exact (Nat.testBit_eq_false_of_lt
      ((flag_le A i).trans_lt (Nat.one_lt_two_pow (by omega : j≠0)))).symm
  simp [hi]

def active (A U : ℕ) := {i ∈ range U | flag A i = 1}
def cells (X U A : ℕ) := range X ×ˢ active A U
def addr (p : ℕ × ℕ) := fourth p.1 + p.2
def fiber (X U A n : ℕ) := {p ∈ cells X U A | addr p = n}

theorem sum_active (A U : ℕ) :
    present U A = ∑ i ∈ active A U, (2^7)^i := by
  rw [pres_eq,encode,active,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  have := flag_le A i
  rcases (by omega : flag A i=0 ∨ flag A i=1) with h|h <;> simp [h]

theorem compact_sum (X U A : ℕ) :
    series 7 fourth X (Nat.log 2 X+1)*present U A =
    ∑ p ∈ cells X U A, (2^7)^addr p := by
  have hx : Monotone fourth := by intro a b hab; unfold fourth;gcongr
  rw [series_eq hx,sum_active,cells,sum_product,sum_mul]
  exact sum_congr rfl fun i _ => by simp [addr,pow_add,mul_sum]

theorem compact_eq (X U A : ℕ) : ∃ K, U ≤ K ∧
    series 7 fourth X (Nat.log 2 X+1)*present U A =
      encode 7 K (fun i => (fiber X U A i).card) := by
  let S := cells X U A
  let K := S.sup addr + 1 + U
  have he : ∀ p ∈ S, addr p ∈ range K := by
    intro p hp
    have hh : addr p ≤ S.sup addr := le_sup (f:=addr) hp
    rw [mem_range]
    unfold K;omega
  refine ⟨K,by unfold K;omega,?_⟩
  rw [compact_sum,encode,← sum_fiberwise_of_maps_to he (fun p => (2^7)^addr p)]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm,← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

theorem fiber_inj (X U A n : ℕ) : Set.InjOn (fun p : ℕ × ℕ => p.1) ↑(fiber X U A n) := by
  intro p hp q hq he
  have hh : fourth p.1 + p.2 = fourth q.1 + q.2 :=
    (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
  change p.1=q.1 at he
  rw [he] at hh
  exact Prod.ext he (Nat.add_left_cancel hh)

theorem fiber_card (X U A n : ℕ) : (fiber X U A n).card ≤ X := by
  apply le_trans _ (card_range X).le
  exact card_le_card_of_injOn Prod.fst (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)
    (fiber_inj ..)

theorem base_bit (hl : L≤n) (hu : n<U) : (unitSum 7 U-unitSum 7 L).testBit (7*n) = true := by
  have he : unitSum 7 U-unitSum 7 L =
      encode 7 U (fun i => if i<L then 0 else 1) := by
    have hp := initial (by decide : 0<7) (hl.trans hu.le) 1
    have hk := initial (by decide : 0<7) (le_refl U) 1
    rw [one_mul] at hp hk
    rw [hk,hp,encode,encode,encode]
    symm
    apply Nat.eq_sub_of_add_eq
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi => by rw [if_pos (mem_range.mp hi)];split <;> simp
  rw [he,← zero_add (7*n),extract (by decide : 0<7) (by intro i;split <;> decide)
    U n,if_pos hu,if_neg hl.not_gt]
  rfl

/- Four blocks in radix 2^(7K) suffice. Each coefficient is read
after carrying from the preceding blocks. -/
structure Quart where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def radix (K : ℕ) := (2^7:ℕ)^K

def number (K : ℕ) (x : Quart) :=
  x.a+radix K*(x.b+radix K*(x.c+radix K*x.d))

def times4 (x y : Quart) : Quart :=
  ⟨x.a*y.a, x.a*y.b+x.b*y.a, x.a*y.c+x.b*y.b+x.c*y.a,
    x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a⟩

def propagate (K : ℕ) (x : Quart) : Quart :=
  let b := x.b+(x.a >>> (7*K))
  let c := x.c+(b >>> (7*K))
  ⟨x.a,b,c,x.d+(c >>> (7*K))⟩

def bits4 (K : ℕ) (x : Quart) : Quart :=
  ⟨present K x.a,present K x.b,present K x.c,present K x.d⟩

def check4 (K : ℕ) (x : Quart) :=
  checksum (K/4) x.a+checksum (K/4) x.b+checksum (K/4) x.c+checksum (K/4) x.d

def piece (f : ℕ → ℕ) (a b c : ℕ) :=
  series 7 (fun i => f (a+i)-c) (b-a) (Nat.log 2 (b-a)+1)

def tri4 : Quart :=
  ⟨piece tri 0 11999 0,piece tri 11999 16970 72000000,0,0⟩

def quad4 : Quart :=
  ⟨piece quad 0 8486 0+piece plus 0 2999 0,
   piece quad 8486 12000 72000000+piece plus 2999 4242 72000000,0,0⟩

def fourth4 : Quart :=
  ⟨piece fourth 0 93 0,piece fourth 93 110 72000000,
    piece fourth 110 122 144000000,piece fourth 122 127 216000000⟩

def first4 := propagate 72000000 (times4 tri4 quad4)
def last4 := propagate 72000000 (times4 fourth4 (bits4 72000000 first4))

def checkbit (L K V : ℕ) :=
  let mask := unitSum 7 K-unitSum 7 L
  join6 V &&& mask = mask

def pass4 (x : Quart) :=
  checkbit 1000001 72000000 x.a ∧ checkbit 0 72000000 x.b ∧
  checkbit 0 72000000 x.c ∧ checkbit 0 72000000 x.d

theorem coeff_shift (A K i : ℕ) :
    coeff A (K+i)=coeff (A >>> (7*K)) i := by
  rw [coeff,coeff,Nat.mul_add,pow_add,← Nat.div_div_eq_div_mul,Nat.shiftRight_eq_div_pow]

theorem coeff_low (h : i<K) (A t : ℕ) :
    coeff (A+radix K*t) i=coeff A i := by
  have hh : A+radix K*t ≡ A [MOD 2^(7*K)] := by
    rw [radix,← pow_mul]
    exact Nat.add_mul_mod_self_left ..
  have he := hh.of_dvd (Nat.pow_dvd_pow 2 (by omega : 7*i+7≤7*K))
  unfold Nat.ModEq at he
  rw [pow_add] at he
  unfold coeff
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self A,he]

theorem coeff_more (K i A t : ℕ) :
    coeff (A+radix K*t) (K+i)=coeff (t+(A >>> (7*K))) i := by
  rw [coeff_shift,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,radix,← pow_mul,
    Nat.add_mul_div_left _ _ (by positivity),add_comm]

theorem times4_high (K : ℕ) (x y : Quart) :
    ∃ r, number K x*number K y=number K (times4 x y)+radix K^4*r := by
  refine ⟨x.b*y.d+x.c*y.c+x.d*y.b+radix K*(x.c*y.d+x.d*y.c+radix K*(x.d*y.d)),?_⟩
  simp only [number,times4]
  ring

def aligned4 (K : ℕ) (A : ℕ) (x : Quart) : Prop :=
  ∀ i, i<K → coeff A i=coeff x.a i ∧ coeff A (K+i)=coeff x.b i ∧
    coeff A (K+(K+i))=coeff x.c i ∧ coeff A (K+(K+(K+i)))=coeff x.d i

theorem tail4 (K r : ℕ) (x : Quart) :
    aligned4 K (number K x+radix K^4*r) (propagate K x) := by
  intro i hi
  rw [show number K x+radix K^4*r =
    x.a+radix K*(x.b+radix K*(x.c+radix K*(x.d+radix K*r))) by unfold number;ring]
  simp only [true_and,propagate,coeff_low hi,coeff_more,show ∀ a b c : ℕ, a+radix K*b+c=a+c+radix K*b
    from fun a b c => by omega]

theorem times4_aligned (K : ℕ) (x y : Quart) :
    aligned4 K (number K x*number K y) (propagate K (times4 x y)) := by
  obtain ⟨r,hr⟩ := times4_high K x y
  rw [hr]
  exact tail4 K r _

def prefix7 (f : ℕ → ℕ) (K : ℕ) := ∑ i∈range K, (2^7:ℕ)^f i

theorem piece_eq (hf : Monotone f) (h : s≤t) (hh : K≤f s) :
    prefix7 f t = prefix7 f s+radix K*piece f s t K := by
  have hm : Monotone (fun i => f (s+i)-K) :=
    fun _ _ he => Nat.sub_le_sub_right (hf (Nat.add_le_add_left he _)) _
  rw [piece,series_eq hm,prefix7,prefix7,mul_sum]
  conv => lhs;rw [← Nat.add_sub_of_le h,sum_range_add]
  congr 1
  exact sum_congr rfl fun i _ => by
    rw [radix,← pow_add,Nat.add_sub_of_le (hh.trans (hf (Nat.le_add_right s i)))]

theorem piece_first (hf : Monotone f) (t : ℕ) :
    piece f 0 t 0=prefix7 f t := by
  simpa [prefix7,radix] using (piece_eq hf (Nat.zero_le t) (Nat.zero_le _)).symm

theorem piece_last (hf : Monotone f) (h : s≤t) (hh : K≤f s) :
    number K ⟨piece f 0 s 0,piece f s t K,0,0⟩= series 7 f t (Nat.log 2 t+1) := by
  rw [number,series_eq hf]
  change _ = prefix7 f t
  rw [piece_eq hf h hh]
  simp only [piece_first hf,mul_zero,add_zero]

theorem piece_together {a b u v : ℕ} {g : ℕ → ℕ}
    (hf : Monotone f) (hg : Monotone g) (h : a≤b) (hh : K≤f a) (hu : u≤v) (hv : K≤g u) :
    number K ⟨piece f 0 a 0+piece g 0 u 0,piece f a b K+piece g u v K,0,0⟩ =
      series 7 f b (Nat.log 2 b+1) + series 7 g v (Nat.log 2 v+1) := by
  rw [← piece_last hf h hh,← piece_last hg hu hv,number,number,number]
  simp only [mul_zero,add_zero,mul_add]
  ac_rfl

theorem piece_four {a b c d : ℕ} (hf : Monotone f) (h : a≤b) (hh : K≤f a)
    (hu : b≤c) (hv : K+K≤f b) (hw : c≤d) (hz : K+(K+K)≤f c) :
    number K ⟨piece f 0 a 0,piece f a b K,piece f b c (K+K),piece f c d (K+(K+K))⟩ =
    series 7 f d (Nat.log 2 d+1) := by
  rw [number,series_eq hf]
  change _=prefix7 f d
  rw [piece_eq hf hw hz,piece_eq hf hu hv,piece_eq hf h hh]
  have he (i : ℕ) : radix (K+i)=radix K*radix i := pow_add ..
  simp only [he,piece_first hf,mul_add,mul_assoc,add_assoc]

theorem tri4_sum : number 72000000 tri4=series 7 tri 16970 (Nat.log 2 16970+1) :=
  piece_last (show Monotone tri by intro a b h; unfold tri;gcongr)
    (by decide : 11999≤16970) (by decide : 72000000≤tri 11999)

theorem quad4_sum : number 72000000 quad4 =
    series 7 quad 12000 (Nat.log 2 12000+1)+series 7 plus 4242 (Nat.log 2 4242+1) :=
  piece_together (show Monotone quad by intro a b h; unfold quad;gcongr)
    (show Monotone plus by intro a b h; unfold plus;gcongr)
    (by decide : 8486≤12000) (by decide : 72000000≤quad 8486)
    (by decide : 2999≤4242) (by decide : 72000000≤plus 2999)

theorem fourth4_sum : number 72000000 fourth4=series 7 fourth 127 (Nat.log 2 127+1) :=
  piece_four (show Monotone fourth by intro a b h;unfold fourth;gcongr)
    (by decide : 93≤110) (by decide : 72000000≤fourth 93)
    (by decide : 110≤122) (by decide) (by decide : 122≤127) (by decide)

variable {x : Quart}

theorem check4_bound (ha : aligned4 K A x) (hk : 4*(K/4)=K) :
    check4 K x ≤ ∑ i∈range (4*K),coeff A i := by
  have ht (a : ℕ) : checksum (K/4) a ≤ ∑ i∈range K,coeff a i := by
    simpa only [hk] using checksum_bound (K/4) a
  apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (ht x.a) (ht x.b)) (ht x.c)) (ht x.d)).trans
  rw [show 4*K=K+(K+(K+K)) by omega,sum_range_add,sum_range_add,sum_range_add]
  simp only [add_assoc]
  exact le_of_eq (congrArg₂ (·+·)
    (sum_congr rfl (fun i hi => (ha i (mem_range.mp hi)).1.symm))
    (congrArg₂ (·+·)
      (sum_congr rfl (fun i hi => (ha i (mem_range.mp hi)).2.1.symm))
      (congrArg₂ (·+·)
        (sum_congr rfl (fun i hi => (ha i (mem_range.mp hi)).2.2.1.symm))
        (sum_congr rfl (fun i hi => (ha i (mem_range.mp hi)).2.2.2.symm)))))

theorem flag_congr (h : coeff A i=coeff R j) : flag A i=flag R j := by
  have hh (k : ℕ) (hk : k<7) : A.testBit (k+7*i)=R.testBit (k+7*j) := by
    rw [← coeff_bit hk,← coeff_bit hk,h]
  unfold flag join6
  simp only [Nat.testBit_or,Nat.testBit_shiftRight,← add_assoc]
  have h₀ := hh 0 (by decide)
  rw [zero_add,zero_add] at h₀
  norm_num [h₀,hh]

theorem encode_more (K L : ℕ) (f : ℕ → ℕ) :
    encode 7 (K+L) f = encode 7 K f + radix K*encode 7 L (fun i => f (K+i)) := by
  rw [encode,encode,encode,sum_range_add,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [radix,pow_add,mul_assoc]

theorem head4 (h : ∀ i, i<K → coeff A (f i) = coeff R i) :
    encode 7 K (fun i => flag A (f i)) = present K R := by
  rw [pres_eq,encode,encode]
  exact sum_congr rfl fun i hi => by rw [flag_congr (h i (mem_range.mp hi))]

theorem aligned_mask (ha : aligned4 K A x) :
    present (4*K) A = number K (bits4 K x) := by
  rw [pres_eq,show 4*K=K+(K+(K+K)) by omega,encode_more,encode_more,encode_more]
  have h₀ : encode 7 K (flag A) = present K x.a :=
    head4 (f:=id) (fun i hi => (ha i hi).1)
  rw [h₀,head4 (fun i hi => (ha i hi).2.1),head4 (fun i hi => (ha i hi).2.2.1),
    head4 (fun i hi => (ha i hi).2.2.2)]
  rfl

theorem bin_correct4 (he : Y*(Z+H) ≤ ∑ i∈range K,coeff (binary Y Z H) i) (n : ℕ) :
    coeff (binary Y Z H) n = (hits 1 Y Z H n).card := by
  obtain ⟨R,hR,hA⟩ := encoded 7 (K+n+1) 1 Y Z H
  rw [← bin_total] at hA
  apply total_digits hA _ n (by omega)
  have ht := (bin_bound Y Z H R).trans (he)
  exact ht.trans (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.zero_le _))

theorem flag_hit4 (he : Y*(Z+H) ≤ ∑ i∈range K,coeff (binary Y Z H) i)
    (hf : flag (binary Y Z H) i = 1) : 0<(hits 1 Y Z H i).card := by
  by_contra! hl
  have hh := bin_correct4 he i
  simp [flag,empty_low (show coeff (binary Y Z H) i=0 by omega)] at hf

theorem addr_good4 (he : Y*(Z+H) ≤ ∑ i∈range K,coeff (binary Y Z H) i) {p : ℕ × ℕ}
    (h : p ∈ fiber X U (binary Y Z H) n) :
    ∃ y, OMA.S_oeis_a262954.P n p.1 y := by
  obtain ⟨hp,hn⟩ := mem_filter.mp h
  have ht := (mem_filter.mp (mem_product.mp hp).2).2
  obtain ⟨q,hq⟩ := card_pos.mp (flag_hit4 he ht)
  have hv := good q (mem_filter.mp hq).2
  have hz : q.1.val=0 := by have := q.1.isLt;omega
  change p.1^4+p.2 = n at hn
  obtain ⟨hy,z,hz'⟩ := hv
  rw [hz] at hz'
  refine ⟨_,hy,z,?_⟩
  norm_num at hz'
  omega

theorem fiber_good4 (he : Y*(Z+H) ≤ ∑ i∈range K,coeff (binary Y Z H) i)
    (hh : 2 ≤ (fiber X U (binary Y Z H) n).card) : GoalAt n := by
  obtain ⟨p,hp,q,hq,hh⟩ := one_lt_card.mp hh
  obtain ⟨y,hy⟩ := addr_good4 he hp
  obtain ⟨v,hv⟩ := addr_good4 he hq
  exact ofTwo hy hv (.inl (fun h => hh (fiber_inj _ _ _ _ hp hq h)))


theorem checkbit_good (h : checkbit L K A) (hl : L≤ i) (hu : i<K) : 2≤coeff A i := by
  unfold checkbit at h
  have ht := congrArg (fun m : ℕ => m.testBit (7*i)) h
  simp only [Nat.testBit_and,base_bit hl hu,Bool.and_true] at ht
  by_contra! hh
  rw [join6_low hh] at ht
  contradiction

theorem good4 {x : Quart} (ha : aligned4 K A x)
    (h₁ : checkbit L K x.a) (h₂ : checkbit 0 K x.b)
    (h₃ : checkbit 0 K x.c) (h₄ : checkbit 0 K x.d)
    (hl : L≤n) (hu : n<4*K) : 2≤coeff A n := by
  rcases lt_or_ge n K with h|h
  · rw [(ha n h).1]
    exact checkbit_good h₁ hl h
  rcases lt_or_ge n (2*K) with h'|h'
  · rw [show n=K+(n-K) by omega,(ha (n-K) (by omega)).2.1]
    exact checkbit_good h₂ (by omega) (by omega)
  rcases lt_or_ge n (3*K) with h''|h''
  · rw [show n=K+(K+(n-2*K)) by omega,(ha (n-2*K) (by omega)).2.2.1]
    exact checkbit_good h₃ (by omega) (by omega)
  rw [show n=K+(K+(K+(n-3*K))) by omega,(ha (n-3*K) (by omega)).2.2.2]
  exact checkbit_good h₄ (by omega) (by omega)

theorem quart_represent (a b c : Quart)
    (ha : number K a=series 7 tri Y (Nat.log 2 Y+1))
    (hb : number K b=series 7 quad Z (Nat.log 2 Z+1)+series 7 plus H (Nat.log 2 H+1))
    (hc : number K c=series 7 fourth X (Nat.log 2 X+1)) (hx : X<128)
    (hk : 4*(K/4)=K) {x y : Quart} (hs : x=propagate K (times4 a b))
    (ht : y=propagate K (times4 c (bits4 K x)))
    (h : check4 K x=Y*(Z+H))
    (h₁ : checkbit L K y.a) (h₂ : checkbit 0 K y.b)
    (h₃ : checkbit 0 K y.c) (h₄ : checkbit 0 K y.d)
    (hl : L≤n) (hu : n<4*K) : GoalAt n := by
  have hp := times4_aligned K a b
  rw [← hs,ha,hb] at hp
  change aligned4 K (binary Y Z H) x at hp
  have he := times4_aligned K c (bits4 K x)
  rw [← ht,hc,← aligned_mask hp] at he
  have hm := good4 he h₁ h₂ h₃ h₄ hl hu
  obtain ⟨N,hN,hn⟩ := compact_eq X (4*K) (binary Y Z H)
  rw [hn,coeff,digits (hu.trans_le hN)
    (fun i => (fiber_card X (4*K) (binary Y Z H) i).trans_lt hx)] at hm
  exact fiber_good4 (h.ge.trans (check4_bound hp hk)) hm

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
theorem quartCheck : check4 72000000 first4 = 16970*(12000+4242) ∧ pass4 last4 := by
  unfold pass4 checkbit
  decide +kernel

theorem through288 (hn : 0<n) (hl : n≤287999999) : GoalAt n := by
  rcases le_or_gt n 1000000 with h|h
  · exact small hn h
  exact quart_represent tri4 quad4 fourth4 tri4_sum quad4_sum fourth4_sum
    (by decide) (by decide) (x:=first4) (y:=last4) rfl rfl quartCheck.1
    quartCheck.2.1 quartCheck.2.2.1 quartCheck.2.2.2.1 quartCheck.2.2.2.2 h (by omega)

end A262954.Pack

namespace A262954

theorem reduce288 :
    (∀ n : ℕ, 3000<n → GoalAt n) ↔ ∀ n : ℕ, 287999999<n → GoalAt n := by
  refine ⟨fun h n hn => h n (by omega),fun h n hn => ?_⟩
  rcases le_or_gt n 287999999 with hl|hl
  · exact Pack.through288 (by omega) hl
  exact h n hl

end A262954

theorem OMA.solution : OMA.R_oeis_a262954_R1.H2 := by
  apply A262954.reduce288.mpr
  intro n hn
