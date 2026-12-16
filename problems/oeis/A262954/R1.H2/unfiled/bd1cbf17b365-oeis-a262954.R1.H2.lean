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

namespace A262954.Octal
open Finset
open scoped Classical
open Pack (series unitSum tri fourth quad plus total series_eq encode encode_step digits initial
  Choice Box term position hits good encoded)
variable {s t i j n m d w k X Y Z r H L U K A R c D : ℕ} {f : ℕ → ℕ}
variable {xs ys zs : List ℕ}

/- Each digit of the binary product counts triangular and square summands.
Equality in the digit sum bound certifies that there were no carries.
The second product then counts distinct fourth powers. -/
def coeff (A i : ℕ) := A / 2^(8*i) % 2^8

def stripe (K A j : ℕ) := (A >>> (8*j)) &&& ((2^8-1)*unitSum 32 K)

def checksum (K A : ℕ) :=
  stripe K A 0 % (2^32-1) + stripe K A 1 % (2^32-1) +
  stripe K A 2 % (2^32-1) + stripe K A 3 % (2^32-1)

def binary (Y Z H : ℕ) :=
  series 8 tri Y (Nat.log 2 Y+1) *
    (series 8 quad Z (Nat.log 2 Z+1) + series 8 plus H (Nat.log 2 H+1))

def join7 (A : ℕ) :=
  let V := (A >>> 1) ||| (A >>> 2)
  let B := V ||| (V >>> 2)
  (B ||| (V >>> 4)) ||| (A >>> 7)

def present (U A : ℕ) := (A ||| join7 A) &&& unitSum 8 U

theorem coeff_next (A i : ℕ) : coeff A (i+1) = coeff (A/256) i := by
  rw [coeff,coeff,Nat.mul_succ,add_comm (8*i),pow_add,Nat.div_div_eq_div_mul]
  rfl

theorem carry (K c : ℕ) (f : ℕ → ℕ) (he : A=c+encode 8 K f) :
    (∑ i ∈ range K, coeff A i) ≤ c+∑ i ∈ range K, f i ∧
    ((∑ i ∈ range K, coeff A i) = c+∑ i ∈ range K, f i →
      ∀ i<K, coeff A i = (if i=0 then c else 0)+f i) := by
  induction K generalizing A c f with
  | zero => simp
  | succ K ih =>
    let g := fun i => f (i+1)
    have ha : A = (c+f 0)+256*encode 8 K g := by rw [he,encode_step,← add_assoc];rfl
    have hd : A/256 = (c+f 0)/256 + encode 8 K g := by
      rw [ha,Nat.add_mul_div_left _ _ (by decide)]
    have h₀ : coeff A 0 = (c+f 0)%256 := by simp [coeff,ha]
    obtain ⟨hl,hh⟩ := ih _ g hd
    rw [sum_range_succ',sum_range_succ']
    simp_rw [coeff_next]
    unfold g at hl hh
    refine ⟨by omega, fun h => ?_⟩
    have hc : (c+f 0)/256=0 := by omega
    specialize hh (by omega)
    rintro (_|i) hi
    · simp;omega
    simp [coeff_next,hh i (by omega),hc]

theorem total_digits (he : A=encode 8 K f)
    (h : (∑ i ∈ range K, f i) ≤ ∑ i ∈ range K, coeff A i) :
    ∀ i<K, coeff A i = f i := by
  obtain ⟨hl,hh⟩ := carry K 0 f (show A=0+encode 8 K f by rwa [zero_add])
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

theorem coeff_bit (hj : j<8) (A i : ℕ) :
    (coeff A i).testBit j = A.testBit (j+8*i) := by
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
    stripe K A r = encode 32 K (fun i => coeff A (4*i+r)) := by
  have hf (i : ℕ) : coeff A (4*i+r)<2^32 :=
    (Nat.mod_lt _ (by decide : 0<2^8)).trans (by decide)
  apply Nat.eq_of_testBit_eq
  intro j
  let a := j%32
  let b := j/32
  have ha : a<32 := Nat.mod_lt _ (by decide)
  rw [show j=a+32*b from (Nat.mod_add_div j 32).symm, stripe,Nat.testBit_and,
    Nat.testBit_shiftRight,region (by decide : 0<32) ha (by decide : 8≤32),
    extract ha hf]
  by_cases h : b<K
  · by_cases ht : a<8
    · rw [if_pos h,coeff_bit ht,decide_eq_true ht,decide_eq_true h,
        Bool.true_and,Bool.and_true,show 8*r+(a+32*b) = a+8*(4*b+r) by omega]
    have hn : coeff A (4*b+r)<2^a :=
      (Nat.mod_lt _ (by decide : 0<2^8)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [h,ht,Nat.testBit_eq_false_of_lt hn]
  simp [h]

theorem stripe_bound (K A j : ℕ) :
    stripe K A j % (2^32-1) ≤ ∑ i ∈ range K, coeff A (4*i+j) := by
  have h : stripe K A j ≡ ∑ i ∈ range K, coeff A (4*i+j) [MOD 2^32-1] := by
    rw [stripe_eq,encode]
    apply Nat.ModEq.sum
    intro i _
    simpa using ((Nat.modEq_sub (by decide : 1≤2^32)).pow i).mul_right (coeff A (4*i+j))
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

theorem bin_total (Y Z H : ℕ) : binary Y Z H = total 8 1 Y Z H := by
  have hx : Monotone fourth := by intro a b hab; unfold fourth;gcongr
  rw [total,series_eq hx]
  simp [binary,fourth]

theorem bin_bound (Y Z H K : ℕ) :
    (∑ i ∈ range K, (hits 1 Y Z H i).card) ≤ Y*(Z+H) := by
  unfold hits
  rw [sum_card_fiberwise_eq_card_filter]
  exact (card_filter_le ..).trans_eq (by simp [Box,Choice])

theorem join7_low (h : coeff A n < 2) : (join7 A).testBit (8*n) = false := by
  have hz (j : ℕ) (hj : 0<j) (hh : j<8) : A.testBit (j+8*n) = false := by
    rw [← coeff_bit hh]
    exact Nat.testBit_eq_false_of_lt (h.trans_le (by simpa using Nat.pow_le_pow_right (by decide : 0<2) hj))
  simp only [join7,Nat.testBit_or,Nat.testBit_shiftRight,← add_assoc]
  norm_num [hz]

theorem empty_low (h : coeff A n = 0) :
    (A ||| join7 A).testBit (8*n) = false := by
  have hh := coeff_bit (by decide : 0<8) A n
  rw [zero_add,h] at hh
  rw [Nat.testBit_or,join7_low (by omega),← hh];simp

def flag (A i : ℕ) := if (A ||| join7 A).testBit (8*i) then 1 else (0:ℕ)

theorem flag_le (A i : ℕ) : flag A i ≤ 1 := by unfold flag;split <;> omega

theorem single_bit (j i U : ℕ) (hj : j<8) :
    (unitSum 8 U).testBit (j+8*i) = (decide (i<U) && decide (j<1)) := by
  simpa only [pow_one,show 2-1=1 by rfl,one_mul] using
    region (by decide : 0<8) hj (by decide : 1≤8) U i

theorem pres_eq (U A : ℕ) : present U A = encode 8 U (flag A) := by
  have hf (i) : flag A i<2^8 := (flag_le A i).trans_lt (by decide)
  apply Nat.eq_of_testBit_eq
  intro n
  let j := n%8
  let i := n/8
  have hj : j<8 := Nat.mod_lt _ (by decide)
  rw [show n=j+8*i from (Nat.mod_add_div n 8).symm,present,Nat.testBit_and,single_bit _ _ _ hj,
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
    present U A = ∑ i ∈ active A U, (2^8)^i := by
  rw [pres_eq,encode,active,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  have := flag_le A i
  rcases (by omega : flag A i=0 ∨ flag A i=1) with h|h <;> simp [h]

theorem compact_sum (X U A : ℕ) :
    series 8 fourth X (Nat.log 2 X+1)*present U A =
    ∑ p ∈ cells X U A, (2^8)^addr p := by
  have hx : Monotone fourth := by intro a b hab; unfold fourth;gcongr
  rw [series_eq hx,sum_active,cells,sum_product,sum_mul]
  exact sum_congr rfl fun i _ => by simp [addr,pow_add,mul_sum]

theorem compact_eq (X U A : ℕ) : ∃ K, U ≤ K ∧
    series 8 fourth X (Nat.log 2 X+1)*present U A =
      encode 8 K (fun i => (fiber X U A i).card) := by
  let S := cells X U A
  let K := S.sup addr + 1 + U
  have he : ∀ p ∈ S, addr p ∈ range K := by
    intro p hp
    have hh : addr p ≤ S.sup addr := le_sup (f:=addr) hp
    rw [mem_range]
    unfold K;omega
  refine ⟨K,by unfold K;omega,?_⟩
  rw [compact_sum,encode,← sum_fiberwise_of_maps_to he (fun p => (2^8)^addr p)]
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

theorem base_bit (hl : L≤n) (hu : n<U) : (unitSum 8 U-unitSum 8 L).testBit (8*n) = true := by
  have he : unitSum 8 U-unitSum 8 L =
      encode 8 U (fun i => if i<L then 0 else 1) := by
    have hp := initial (by decide : 0<8) (hl.trans hu.le) 1
    have hk := initial (by decide : 0<8) (le_refl U) 1
    rw [one_mul] at hp hk
    rw [hk,hp,encode,encode,encode]
    symm
    apply Nat.eq_sub_of_add_eq
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi => by rw [if_pos (mem_range.mp hi)];split <;> simp
  rw [he,← zero_add (8*n),extract (by decide : 0<8) (by intro i;split <;> decide)
    U n,if_pos hu,if_neg hl.not_gt]
  rfl



def radix (K : ℕ) := (2^8:ℕ)^K

def value (K : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => x+radix K*value K xs

def overlay : List ℕ → List ℕ → List ℕ
  | [],ys => ys
  | x::xs,[] => x::xs
  | x::xs,y::ys => (x+y)::overlay xs ys

def convolve : List ℕ → List ℕ → List ℕ
  | [],_ => []
  | x::xs,ys => overlay (ys.map (fun y => x*y)) (0::convolve xs ys)

theorem value_add (K : ℕ) (xs ys : List ℕ) :
    value K (overlay xs ys)=value K xs+value K ys := by
  induction xs generalizing ys with
  | nil => simp [value,overlay]
  | cons x xs ih =>
    cases ys with
    | nil => simp [overlay,value]
    | cons y ys => rw [overlay,value,value,value,ih];ring

theorem value_scale (K x : ℕ) (xs : List ℕ) :
    value K (xs.map (fun y => x*y))=x*value K xs := by
  induction xs with
  | nil => simp [value]
  | cons y ys ih => rw [List.map_cons,value,value,ih];ring

theorem value_convolve (K : ℕ) (xs ys : List ℕ) :
    value K (convolve xs ys)=value K xs*value K ys := by
  induction xs with
  | nil => simp [convolve,value]
  | cons x xs ih =>
    rw [convolve,value_add,value_scale,value,value,ih]
    ring

def top (xs : List ℕ) (c : ℕ) := xs.headD 0 + c
def nextCarry (K : ℕ) (xs : List ℕ) (c : ℕ) := top xs c >>> (8*K)

theorem value_top (K c : ℕ) (xs : List ℕ) :
    value K xs+c=top xs c+radix K*value K xs.tail := by
  cases xs <;> simp [value,top] <;> omega

theorem coeff_shift (A K i : ℕ) :
    coeff A (K+i)=coeff (A >>> (8*K)) i := by
  rw [coeff,coeff,Nat.mul_add,pow_add,← Nat.div_div_eq_div_mul,Nat.shiftRight_eq_div_pow]

theorem coeff_low (h : i<K) (A t : ℕ) :
    coeff (A+radix K*t) i=coeff A i := by
  have hh : A+radix K*t ≡ A [MOD 2^(8*K)] := by
    rw [radix,← pow_mul]
    exact Nat.add_mul_mod_self_left ..
  have he := hh.of_dvd (Nat.pow_dvd_pow 2 (by omega : 8*i+8≤8*K))
  unfold Nat.ModEq at he
  rw [pow_add] at he
  unfold coeff
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self A,he]

theorem coeff_more (K i A t : ℕ) :
    coeff (A+radix K*t) (K+i)=coeff (t+(A >>> (8*K))) i := by
  rw [coeff_shift,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,radix,← pow_mul,
    Nat.add_mul_div_left _ _ (by positivity),add_comm]


theorem read_low (hi : i<K) (xs : List ℕ) (c : ℕ) :
    coeff (value K xs+c) i=coeff (top xs c) i := by
  rw [value_top,coeff_low hi]

theorem read_high (K i c : ℕ) (xs : List ℕ) :
    coeff (value K xs+c) (K+i)=coeff (value K xs.tail+nextCarry K xs c) i := by
  rw [value_top,coeff_more,nextCarry]

theorem flag_congr (h : coeff A i=coeff R j) : flag A i=flag R j := by
  have hh (k : ℕ) (hk : k<8) : A.testBit (k+8*i)=R.testBit (k+8*j) := by
    rw [← coeff_bit hk,← coeff_bit hk,h]
  unfold flag join7
  simp only [Nat.testBit_or,Nat.testBit_shiftRight,← add_assoc]
  have h₀ := hh 0 (by decide)
  rw [zero_add,zero_add] at h₀
  norm_num [h₀,hh]

theorem encode_more (K L : ℕ) (f : ℕ → ℕ) :
    encode 8 (K+L) f = encode 8 K f + radix K*encode 8 L (fun i => f (K+i)) := by
  rw [encode,encode,encode,sum_range_add,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [radix,pow_add,mul_assoc]

theorem head4 (h : ∀ i, i<K → coeff A (f i) = coeff R i) :
    encode 8 K (fun i => flag A (f i)) = present K R := by
  rw [pres_eq,encode,encode]
  exact sum_congr rfl fun i hi => by rw [flag_congr (h i (mem_range.mp hi))]




def tally (K : ℕ) : ℕ → List ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | b+1,xs,c => checksum (K/4) (top xs c)+tally K b xs.tail (nextCarry K xs c)

def masks (K : ℕ) : ℕ → List ℕ → ℕ → List ℕ
  | 0,_,_ => []
  | b+1,xs,c => present K (top xs c)::masks K b xs.tail (nextCarry K xs c)

def passed (K : ℕ) : ℕ → ℕ → List ℕ → ℕ → Bool
  | 0,_,_,_ => true
  | b+1,L,xs,c =>
    let mask := unitSum 8 K - unitSum 8 L
    (join7 (top xs c) &&& mask == mask) && passed K b 0 xs.tail (nextCarry K xs c)

theorem tally_le (hk : 4*(K/4)=K) (b c : ℕ) (xs : List ℕ) :
    tally K b xs c ≤ ∑ i∈range (b*K), coeff (value K xs+c) i := by
  induction b generalizing c xs with
  | zero => simp [tally]
  | succ b ih =>
    rw [tally,Nat.succ_mul,add_comm (b*K),sum_range_add]
    simp only [read_high]
    apply Nat.add_le_add _ (ih ..)
    have he := checksum_bound (K/4) (top xs c)
    rw [hk] at he
    exact he.trans_eq (sum_congr rfl fun i hi => (read_low (mem_range.mp hi) xs c).symm)

theorem masks_eq (K b c : ℕ) (xs : List ℕ) :
    value K (masks K b xs c)=present (b*K) (value K xs+c) := by
  induction b generalizing c xs with
  | zero => simp [masks,pres_eq,value,encode]
  | succ b ih =>
    rw [masks,value,ih,Nat.succ_mul,add_comm (b*K),pres_eq (K+b*K),encode_more]
    have hl : encode 8 K (flag (value K xs+c)) = present K (top xs c) :=
      head4 (f:=id) (fun i hi => read_low hi xs c)
    rw [hl,head4 (fun i _ => read_high K i c xs)]

def checkbit (L K V : ℕ) :=
  let mask := unitSum 8 K-unitSum 8 L
  join7 V &&& mask = mask


theorem checkbit_good (h : checkbit L K A) (hl : L≤ i) (hu : i<K) : 2≤coeff A i := by
  unfold checkbit at h
  have ht := congrArg (fun m : ℕ => m.testBit (8*i)) h
  simp only [Nat.testBit_and,base_bit hl hu,Bool.and_true] at ht
  by_contra! hh
  rw [join7_low hh] at ht
  contradiction


theorem pass_correct {b : ℕ} (he : passed K b L xs c=true) (hl : L≤n) (hn : n<b*K) :
    2≤coeff (value K xs+c) n := by
  induction b generalizing n L c xs with
  | zero => simp at hn
  | succ b ih =>
    rw [passed] at he
    simp only [Bool.and_eq_true,beq_iff_eq] at he
    by_cases hu : n<K
    · rw [read_low hu]
      exact checkbit_good (L:=L) he.1 hl hu
    rw [Nat.succ_mul] at hn
    rw [show n=K+(n-K) by omega,read_high]
    exact ih he.2 (Nat.zero_le _) (by omega)


theorem bin_correct8 (he : Y*(Z+H) ≤ ∑ i∈range K,coeff (binary Y Z H) i) (n : ℕ) :
    coeff (binary Y Z H) n = (hits 1 Y Z H n).card := by
  obtain ⟨R,hR,hA⟩ := encoded 8 (K+n+1) 1 Y Z H
  rw [← bin_total] at hA
  apply total_digits hA _ n (by omega)
  have ht := (bin_bound Y Z H R).trans (he)
  exact ht.trans (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.zero_le _))

theorem flag_hit8 (he : Y*(Z+H) ≤ ∑ i∈range K,coeff (binary Y Z H) i)
    (hf : flag (binary Y Z H) i = 1) : 0<(hits 1 Y Z H i).card := by
  by_contra! hl
  have hh := bin_correct8 he i
  simp [flag,empty_low (show coeff (binary Y Z H) i=0 by omega)] at hf

theorem addr_good8 (he : Y*(Z+H) ≤ ∑ i∈range K,coeff (binary Y Z H) i) {p : ℕ × ℕ}
    (h : p ∈ fiber X U (binary Y Z H) n) :
    ∃ y, OMA.S_oeis_a262954.P n p.1 y := by
  obtain ⟨hp,hn⟩ := mem_filter.mp h
  have ht := (mem_filter.mp (mem_product.mp hp).2).2
  obtain ⟨q,hq⟩ := card_pos.mp (flag_hit8 he ht)
  have hv := good q (mem_filter.mp hq).2
  have hz : q.1.val=0 := by have := q.1.isLt;omega
  change p.1^4+p.2 = n at hn
  obtain ⟨hy,z,hz'⟩ := hv
  rw [hz] at hz'
  refine ⟨_,hy,z,?_⟩
  norm_num at hz'
  omega

theorem fiber_good8 (he : Y*(Z+H) ≤ ∑ i∈range K,coeff (binary Y Z H) i)
    (hh : 2 ≤ (fiber X U (binary Y Z H) n).card) : GoalAt n := by
  obtain ⟨p,hp,q,hq,hh⟩ := one_lt_card.mp hh
  obtain ⟨y,hy⟩ := addr_good8 he hp
  obtain ⟨v,hv⟩ := addr_good8 he hq
  exact ofTwo hy hv (.inl (fun h => hh (fiber_inj _ _ _ _ hp hq h)))



theorem bound_of_tally {b : ℕ} (hk : 4*(K/4)=K)
    (ht : tally K b xs 0=L) (ha : value K xs=A) :
    L≤∑ i∈range (b*K),coeff A i := by
  have he := tally_le hk b 0 xs
  rw [ht,Nat.add_zero,ha] at he
  exact he

theorem read_pass {b : ℕ} (hp : passed K b L xs 0=true) (ha : value K xs=A)
    (hl : L≤n) (hu : n<b*K) : 2≤coeff A n := by
  have hh := pass_correct hp hl hu
  rw [Nat.add_zero,ha] at hh
  exact hh

theorem read_mask {b : ℕ} (ha : value K xs=A) :
    value K (masks K b xs 0) = present (b*K) A := by
  rw [masks_eq,Nat.add_zero,ha]

theorem finish_count (hx : X<256) (hu : n<K)
    (hh : 2≤coeff (series 8 fourth X (Nat.log 2 X+1)*present K A) n) :
    2≤(fiber X K A n).card := by
  obtain ⟨N,hN,hn⟩ := compact_eq X K A
  rw [hn,coeff,digits (hu.trans_le hN) (fun i => (fiber_card X K A i).trans_lt hx)] at hh
  exact hh

theorem octal_represent {b : ℕ}
    (ha : value K xs=series 8 tri Y (Nat.log 2 Y+1))
    (hb : value K ys=series 8 quad Z (Nat.log 2 Z+1)+series 8 plus H (Nat.log 2 H+1))
    (hc : value K zs=series 8 fourth X (Nat.log 2 X+1)) (hx : X<256)
    (hk : 4*(K/4)=K)
    (ht : tally K b (convolve xs ys) 0=Y*(Z+H))
    (hp : passed K b L (convolve zs (masks K b (convolve xs ys) 0)) 0=true)
    (hl : L≤n) (hu : n<b*K) : GoalAt n := by
  have h₁ : value K (convolve xs ys) = binary Y Z H := by
    rw [value_convolve,ha,hb,binary]
  have h₂ := bound_of_tally hk ht h₁
  have h₃ : value K (convolve zs (masks K b (convolve xs ys) 0)) =
      series 8 fourth X (Nat.log 2 X+1)*present (b*K) (binary Y Z H) := by
    rw [value_convolve,hc,read_mask h₁]
  exact fiber_good8 h₂ (finish_count hx hu (read_pass hp h₃ hl hu))


def piece (f : ℕ → ℕ) (a b c : ℕ) :=
  series 8 (fun i => f (a+i)-c) (b-a) (Nat.log 2 (b-a)+1)


def pieces (K : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | _,_,[] => []
  | s,u,t::ts => piece f s t u :: pieces K f t (K+u) ts

def triangles := pieces 65000000 tri 0 0 [11401,16124,19747,22803]
def squares := overlay (pieces 65000000 quad 0 0 [8063,11402,13965,16125])
  (pieces 65000000 plus 0 0 [2850,4031,4937,5700])
def powers := pieces 65000000 fourth 0 0 [90,107,119,127,135,141,147,152]

def first := convolve triangles squares
def second := convolve powers (masks 65000000 8 first 0)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 240000000 in
theorem certificate :
    tally 65000000 8 first 0 = 22803*(16125+5700) ∧
    passed 65000000 8 1000001 second 0 = true := by
  decide +kernel


def prefix8 (f : ℕ → ℕ) (K : ℕ) := ∑ i∈range K, (2^8:ℕ)^f i

theorem piece_eq (hf : Monotone f) (h : s≤t) (hh : K≤f s) :
    prefix8 f t = prefix8 f s+radix K*piece f s t K := by
  have hm : Monotone (fun i => f (s+i)-K) :=
    fun _ _ he => Nat.sub_le_sub_right (hf (Nat.add_le_add_left he _)) _
  rw [piece,series_eq hm,prefix8,prefix8,mul_sum]
  conv => lhs;rw [← Nat.add_sub_of_le h,sum_range_add]
  congr 1
  exact sum_congr rfl fun i _ => by
    rw [radix,← pow_add,Nat.add_sub_of_le (hh.trans (hf (Nat.le_add_right s i)))]


def cuts (K : ℕ) (f : ℕ → ℕ) (z : ℕ) : ℕ → ℕ → List ℕ → Bool
  | s,_,[] => s==z
  | s,u,t::ts => decide (s≤t) && decide (u≤f s) && cuts K f z t (K+u) ts

theorem pieces_add (hf : Monotone f) {z u : ℕ} (h : cuts K f z s u xs=true) :
    prefix8 f s + radix u * value K (pieces K f s u xs) = prefix8 f z := by
  induction xs generalizing u s with
  | nil =>
    simp only [cuts,beq_iff_eq] at h
    simp [h,pieces,value]
  | cons t ts ih =>
    simp only [cuts,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [← ih h.2, piece_eq hf h.1.1 h.1.2,pieces,value,
      show radix (K+u) = radix K*radix u by rw [radix,radix,radix,pow_add]]
    ring

theorem pieces_eq (hf : Monotone f) {z : ℕ} (h : cuts K f z 0 0 xs=true) :
    value K (pieces K f 0 0 xs) = series 8 f z (Nat.log 2 z+1) := by
  rw [series_eq hf]
  simpa [prefix8,radix] using pieces_add hf h

theorem triangles_eq : value 65000000 triangles = series 8 tri 22803 (Nat.log 2 22803+1) :=
  pieces_eq (show Monotone tri by intro a b h;unfold tri;gcongr)
    (by decide : cuts 65000000 tri 22803 0 0 [11401,16124,19747,22803]=true)

theorem squares_eq : value 65000000 squares =
    series 8 quad 16125 (Nat.log 2 16125+1)+series 8 plus 5700 (Nat.log 2 5700+1) := by
  rw [squares,value_add]
  exact congrArg₂ (·+·)
    (pieces_eq (show Monotone quad by intro a b h;unfold quad;gcongr)
      (by decide : cuts 65000000 quad 16125 0 0 [8063,11402,13965,16125]=true))
    (pieces_eq (show Monotone plus by intro a b h;unfold plus;gcongr)
      (by decide : cuts 65000000 plus 5700 0 0 [2850,4031,4937,5700]=true))

theorem powers_eq : value 65000000 powers = series 8 fourth 152 (Nat.log 2 152+1) :=
  pieces_eq (show Monotone fourth by intro a b h;unfold fourth;gcongr)
    (by decide : cuts 65000000 fourth 152 0 0 [90,107,119,127,135,141,147,152]=true)


theorem through520 (hn : 0<n) (hl : n≤519999999) : GoalAt n := by
  rcases le_or_gt n 1000000 with h|h
  · exact small hn h
  have he : tally 65000000 8 (convolve triangles squares) 0=22803*(16125+5700) :=
    certificate.1
  have hp : passed 65000000 8 1000001
      (convolve powers (masks 65000000 8 (convolve triangles squares) 0)) 0=true :=
    certificate.2
  exact octal_represent triangles_eq squares_eq powers_eq (by decide) (by decide) he hp h (by omega)

end A262954.Octal

namespace A262954

theorem reduce520 :
    (∀ n : ℕ, 3000<n → GoalAt n) ↔ ∀ n : ℕ, 519999999<n → GoalAt n := by
  refine ⟨fun h n hn => h n (by omega),fun h n hn => ?_⟩
  rcases le_or_gt n 519999999 with hl|hl
  · exact Octal.through520 (by omega) hl
  exact h n hl

end A262954

theorem OMA.solution : OMA.R_oeis_a262954_R1.H2 := by
  apply A262954.reduce520.mpr
  intro n hn
