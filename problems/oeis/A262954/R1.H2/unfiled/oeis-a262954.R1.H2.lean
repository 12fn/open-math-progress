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

theorem bin_correct (he : checksum K (binary Y Z H) = Y*(Z+H)) (n : ℕ) :
    coeff (binary Y Z H) n = (hits 1 Y Z H n).card := by
  obtain ⟨R,hR,hA⟩ := encoded 7 (4*K+n+1) 1 Y Z H
  rw [← bin_total] at hA
  apply total_digits hA _ n (by omega)
  have ht := (bin_bound Y Z H R).trans (he.ge.trans (checksum_bound K (binary Y Z H)))
  exact ht.trans (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.zero_le _))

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

theorem flag_hit (he : checksum K (binary Y Z H) = Y*(Z+H))
    (hf : flag (binary Y Z H) i = 1) : 0<(hits 1 Y Z H i).card := by
  by_contra! hl
  have hh := bin_correct he i
  simp [flag,empty_low (show coeff (binary Y Z H) i=0 by omega)] at hf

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

theorem addr_good (he : checksum K (binary Y Z H) = Y*(Z+H)) {p : ℕ × ℕ}
    (h : p ∈ fiber X U (binary Y Z H) n) :
    ∃ y, OMA.S_oeis_a262954.P n p.1 y := by
  obtain ⟨hp,hn⟩ := mem_filter.mp h
  have ht := (mem_filter.mp (mem_product.mp hp).2).2
  obtain ⟨q,hq⟩ := card_pos.mp (flag_hit he ht)
  have hv := good q (mem_filter.mp hq).2
  have hz : q.1.val=0 := by have := q.1.isLt;omega
  change p.1^4+p.2 = n at hn
  obtain ⟨hy,z,hz'⟩ := hv
  rw [hz] at hz'
  refine ⟨_,hy,z,?_⟩
  norm_num at hz'
  omega

theorem fiber_good (he : checksum K (binary Y Z H) = Y*(Z+H))
    (hh : 2 ≤ (fiber X U (binary Y Z H) n).card) : GoalAt n := by
  obtain ⟨p,hp,q,hq,hh⟩ := one_lt_card.mp hh
  obtain ⟨y,hy⟩ := addr_good he hp
  obtain ⟨v,hv⟩ := addr_good he hq
  exact ofTwo hy hv (.inl (fun h => hh (fiber_inj _ _ _ _ hp hq h)))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
theorem checksum100 : checksum 38000000 (binary 12900 8240 2914) = 12900*(8240+2914) := by
  decide +kernel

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

/- Only the lowest 2D bits of the convolution affect the test.
Split both factors at bit D and drop the high-high product. -/
variable {D : ℕ}

def shortMul (D A B : ℕ) :=
  let m := (1:ℕ) <<< D
  let a := A % m
  let b := A >>> D
  let c := B % m
  let d := B >>> D
  a*c + m*((a*d+b*c)%m)

theorem short_congr (D A B : ℕ) : shortMul D A B ≡ A*B [MOD 2^(D+D)] := by
  simp only [shortMul,Nat.shiftLeft_eq,one_mul,Nat.shiftRight_eq_div_pow,pow_add]
  let m := 2^D
  let a := A % m
  let b := A / m
  let c := B % m
  let d := B / m
  have ha : a+m*b=A := Nat.mod_add_div A m
  have hc : c+m*d=B := Nat.mod_add_div B m
  have he : A*B=a*c+m*(a*d+b*c)+(m*m)*(b*d) := by
    calc
      A*B = (a+m*b)*(c+m*d) := by rw [ha,hc]
      _ = _ := by ring
  rw [he]
  exact ((Nat.ModEq.refl (a*c)).add ((Nat.mod_modEq (a*d+b*c) m).mul_left' m)).trans
    (Nat.add_mul_mod_self_left _ _ _).symm

theorem short_digit (h : 7*n+7 ≤ D+D) (A B : ℕ) :
    coeff (shortMul D A B) n = coeff (A*B) n := by
  have he := (short_congr D A B).of_dvd (Nat.pow_dvd_pow 2 h)
  unfold Nat.ModEq at he
  rw [pow_add] at he
  unfold coeff
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self (A*B),he]

def validateShort (D L U X A : ℕ) :=
  let V := shortMul D (series 7 fourth X (Nat.log 2 X+1)) (present U A)
  let mask := unitSum 7 U-unitSum 7 L
  (join6 V &&& mask) = mask

theorem short_validated (hc : validateShort D L U X A) (hl : L≤n) (hu : n<U)
    (hx : X<128) (hm : 7*U≤D+D) : 2 ≤ (fiber X U A n).card := by
  obtain ⟨K,hk,he⟩ := compact_eq X U A
  unfold validateShort at hc
  have ht := congrArg (fun x : ℕ => x.testBit (7*n)) hc
  simp only [Nat.testBit_and,base_bit hl hu,Bool.and_true] at ht
  by_contra! hh
  have hd : coeff (shortMul D (series 7 fourth X (Nat.log 2 X+1)) (present U A)) n < 2 := by
    rw [short_digit (by omega),he,coeff,digits (hu.trans_le hk)
      (fun i => (fiber_card X U A i).trans_lt hx)]
    exact hh
  rw [join6_low hd] at ht
  contradiction

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
theorem checked146 : validateShort 513800000 1000001 146797889 111
    (binary 12900 8240 2914) := by
  unfold validateShort
  decide +kernel

theorem through146 {n : ℕ} (hn : 0<n) (hl : n≤146797888) : GoalAt n := by
  rcases le_or_gt n 1000000 with h|h
  · exact small hn h
  exact fiber_good checksum100
    (short_validated checked146 h (by omega) (by decide) (by decide))

end A262954.Pack

theorem A262954.reduce146 :
    OMA.R_oeis_a262954_R1.H2 ↔ ∀ n : ℕ, 146797888<n → A262954.GoalAt n := by
  refine ⟨fun h n hn => h n (by omega),fun h n hn => ?_⟩
  rcases le_or_gt n 146797888 with hl|hl
  · exact A262954.Pack.through146 (by omega) hl
  exact h n hl

theorem OMA.solution : OMA.R_oeis_a262954_R1.H2 := by
  apply A262954.reduce146.mpr
  intro n hn
