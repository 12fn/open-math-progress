import OMAStatements.S_oeis_a262954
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

theorem sq_ne_eight {t : ℕ} (ht : 0 < t) (z : ℕ) : t^2 ≠ 8*z^2 := by
  intro h
  have h₀ : z ≠ 0 := by intro he; subst z; nlinarith
  have ha := congrArg (padicValNat 2) h
  rw [padicValNat.mul (by decide) (pow_ne_zero _ h₀), padicValNat.pow t 2,
    padicValNat.pow z 2, show padicValNat 2 8 = 3 from padicValNat.prime_pow 3] at ha
  omega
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
def marker (w : ℕ) := 2^(w-1)
def checkBits (w L U A : ℕ) :=
  let mask := marker w*(unitSum w U-unitSum w L)
  ((A+(marker w-2)*unitSum w U) &&& mask) = mask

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

end Pack

namespace Pack
open Finset
open scoped Classical
variable {s t i j n m d w k X Y Z r H L U K : ℕ} {f : ℕ → ℕ}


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

theorem bit (hw : 0 < w) (h : n < K) (hf : ∀ i, f i < 2^w) :
    (encode w K f).testBit (w-1+w*n) = (f n).testBit (w-1) := by
  rw [Nat.testBit_add,← digits h hf,Nat.testBit_mod_two_pow]
  simp [show w-1 < w by omega]

theorem encode_add (w K : ℕ) (f g : ℕ → ℕ) :
    encode w K (fun i => f i + g i) = encode w K f + encode w K g := by
  simp [encode,mul_add,sum_add_distrib]

theorem initial (hw : 0 < w) (h : U ≤ K) (c : ℕ) :
    c*unitSum w U = encode w K (fun i => if i < U then c else 0) := by
  rw [unit_eq hw,mul_sum,encode]
  apply sum_subset_zero_on_sdiff (range_mono h)
  · intro i hi
    rw [if_neg (fun hi' => (mem_sdiff.mp hi).2 (mem_range.mpr hi')),mul_zero]
  intro i hi
  rw [if_pos (mem_range.mp hi),mul_comm]


theorem marker_pos (hw : 2 ≤ w) : 2 ≤ marker w :=
  base_large (by omega : 0 < w-1)

theorem twice_marker (hw : 0 < w) : marker w + marker w = 2^w := by
  rw [marker,← mul_two,← pow_succ,Nat.sub_add_cancel hw]

theorem mask (hw : 0 < w) (hl : L ≤ n) (hu : n < U) :
    (marker w*(unitSum w U-unitSum w L)).testBit (w-1+w*n) = true := by
  have hh := twice_marker hw
  have hm : marker w < 2^w := by
    have : 0 < marker w := by unfold marker; positivity
    omega
  have he : marker w*(unitSum w U-unitSum w L) =
      encode w U (fun i => if i < L then 0 else marker w) := by
    have hp := initial hw (hl.trans hu.le) (marker w)
    have hk := initial hw (le_refl U) (marker w)
    rw [Nat.mul_sub, hp, hk, encode,encode,encode]
    symm
    apply Nat.eq_sub_of_add_eq
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi => by rw [if_pos (mem_range.mp hi)];split <;> simp
  rw [he,bit hw hu (fun i => by split <;> omega),if_neg hl.not_gt,marker,
    Nat.testBit_two_pow,decide_eq_true rfl]

theorem at_least (hw : 2 ≤ w) (hl : L ≤ n) (hu : n < U) (hh : U ≤ K)
    (hf : ∀ i, f i ≤ marker w) (hc : checkBits w L U (encode w K f)) : 2 ≤ f n := by
  have hw' : 0 < w := by omega
  unfold checkBits at hc
  have ht := congrArg (fun x : ℕ => x.testBit (w-1+w*n)) hc
  rw [Nat.testBit_and,mask hw' hl hu,Bool.and_true,initial hw' hh,← encode_add] at ht
  have ha := twice_marker hw'
  have hb := marker_pos hw
  rw [bit hw' (hu.trans_le hh) (fun i => by have := hf i; split <;> omega),if_pos hu] at ht
  by_contra! he
  rw [Nat.testBit_eq_false_of_lt (show f n + (marker w - 2) < marker w by omega)] at ht
  contradiction

end Pack

namespace Pack
open Finset
open scoped Classical
variable {s t i j n m d w k X Y Z r H L U K : ℕ} {f : ℕ → ℕ}


abbrev Choice (Z H : ℕ) := Fin Z ⊕ Fin H
abbrev Box (X Y Z H : ℕ) := Fin X × Fin Y × Choice Z H

def term : Choice Z H → ℕ
  | .inl z => quad z.val
  | .inr z => plus z.val

theorem separated (a b : ℕ) : quad a ≠ plus b := by
  rcases Nat.eq_zero_or_pos a with h|h
  · rw [h,quad,plus]
    exact ne_of_lt (by simp)
  exact sq_ne_eight h _

theorem term_inj : Function.Injective (term (Z := Z) (H := H)) := by
  rintro (a|a) (b|b) he
  · exact congrArg Sum.inl (Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) he))
  · exact (separated _ _ he).elim
  · exact (separated _ _ he.symm).elim
  · have ht : (a.val+1)^2 = (b.val+1)^2 :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) he
    exact congrArg Sum.inr (Fin.ext (Nat.succ.inj (Nat.pow_left_injective (by decide) ht)))

def position (p : Box X Y Z H) := fourth p.1.val + tri p.2.1.val + term p.2.2
def hits (X Y Z H n : ℕ) := {p ∈ (univ : Finset (Box X Y Z H)) | position p = n}

theorem good (p : Box X Y Z H) (he : position p = n) :
    P n (p.1.val) (p.2.1.val+1) := by
  rcases p with ⟨x,y,(z|z)⟩
  · exact ⟨Nat.succ_pos _,z.val,.inl he⟩
  exact ⟨Nat.succ_pos _,z.val+1,.inr he⟩

theorem fixed (p q : Box X Y Z H) (hp : position p = n) (hq : position q = n)
    (he : (p.1,p.2.1) = (q.1,q.2.1)) : p=q := by
  rcases p with ⟨x,y,z⟩
  rcases q with ⟨u,v,w⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  have h := term_inj (Nat.add_left_cancel (hp.trans hq.symm) : term z = term w)
  rw [h]


theorem hits_le (X Y Z H n : ℕ) : (hits X Y Z H n).card ≤ X*Y := by
  have ht : (hits X Y Z H n).card ≤ (univ : Finset (Fin X × Fin Y)).card := by
    refine card_le_card_of_injOn (fun p => (p.1,p.2.1)) (fun p _ => mem_univ _) ?_
    exact fun p hp q hq => fixed p q (mem_filter.mp hp).2 (mem_filter.mp hq).2
  simpa using ht

theorem enough (h : 2 ≤ (hits X Y Z H n).card) : GoalAt n := by
  obtain ⟨p,hp,q,hq,he⟩ := one_lt_card.mp h
  have hp' := (mem_filter.mp hp).2
  have hq' := (mem_filter.mp hq).2
  apply ofTwo (good p hp') (good q hq')
  apply or_iff_not_imp_left.mpr
  intro hh hf
  exact he (fixed p q hp' hq' (Prod.ext (Fin.ext (not_not.mp hh)) (Fin.ext (Nat.succ.inj hf))))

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

end Pack

namespace Pack
open Finset
open scoped Classical
variable {s t i j n m d w k X Y Z r H L U K : ℕ} {f : ℕ → ℕ}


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

theorem certified (hw : 2 ≤ w) (hc : X*Y ≤ marker w)
    (hb : checkBits w L U (total w X Y Z H)) (hl : L ≤ n) (hu : n < U) : GoalAt n := by
  obtain ⟨K,hK,ht⟩ := encoded w U X Y Z H
  rw [ht] at hb
  exact enough (at_least hw hl hu hK (fun i => (hits_le X Y Z H i).trans hc) hb)

end Pack
end A262954
