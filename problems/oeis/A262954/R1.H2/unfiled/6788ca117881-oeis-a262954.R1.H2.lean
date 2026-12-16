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
def tri (i : ℕ) := (i+1)*(i+2)/2
def fourth (x : ℕ) := x^4
def quad (x : ℕ) := x^2
def plus (x : ℕ) := 8*(x+1)^2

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

end Pack

namespace Pack
open Finset
open scoped Classical
variable {s t i j n m d w k X Y Z r H L U K : ℕ} {f : ℕ → ℕ}


abbrev Choice (Z H : ℕ) := Fin Z ⊕ Fin H
abbrev Box (X Y Z H : ℕ) := Fin X × Fin Y × Choice Z H

end Pack
end A262954
namespace A262954.Pack
open Finset
variable {A L n K : ℕ} {f : ℕ → ℕ}

def stripe (L : ℕ) := 1023 * unitSum 40 L
def slot (L A : ℕ) := (A &&& stripe L) % 1099511627775
def score (L A : ℕ) :=
  slot L A + slot L (A >>> 10) + slot L (A >>> 20) + slot L (A >>> 30)
end A262954.Pack
namespace A262954.Pack
open Finset
variable {A L n K : ℕ} {f : ℕ → ℕ}

theorem and_quot (a b : ℕ) :
    (a &&& b) / 1099511627776 = (a / 1099511627776) &&& (b / 1099511627776) := by
  change (a &&& b) / 2^40 = (a / 2^40) &&& (b / 2^40)
  simp only [← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and]

theorem stripe_step (L : ℕ) :
    stripe (L+1) = 1023 + 1099511627776 * stripe L := by
  rw [stripe,stripe,unit_eq (by decide),unit_eq (by decide),sum_range_succ']
  simp only [pow_succ',← mul_sum,pow_zero]
  ring

theorem stripe_join (A L : ℕ) :
    (A &&& stripe (L+1)) = A%1024 + 1099511627776 * ((A / 1099511627776) &&& stripe L) := by
  have h := Nat.mod_add_div (A &&& stripe (L+1)) 1099511627776
  rw [and_quot, stripe_step, Nat.add_mul_div_left _ _ (by decide)] at h
  have hr : (A &&& (1023 + 1099511627776 * stripe L)) % 1099511627776 = A % 1024 := by
    change (A &&& (1023 + 2^40 * stripe L)) % 2^40 = _
    rw [Nat.and_mod_two_pow,Nat.add_mul_mod_self_left]
    change (A % 2^40 &&& (2^10-1)) = A % 2^10
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ (by decide)]
  rw [hr,show 1023 / 1099511627776 = 0 by decide,zero_add] at h
  rw [stripe_step,h]

theorem slot_le (A L : ℕ) :
    slot (L+1) A ≤ A%1024 + slot L (A / 1099511627776) := by
  unfold slot
  rw [stripe_join]
  omega

end A262954.Pack

namespace A262954.Pack
open Finset
variable {A L n K : ℕ} {f : ℕ → ℕ}

def mass : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, a => a%1024 + mass k (a/1024)

theorem mass_le (k a : ℕ) : mass k a ≤ a := by
  induction k generalizing a with
  | zero => simp [mass]
  | succ k ih =>
    rw [mass]
    have := ih (a/1024)
    omega

theorem score_le (L A : ℕ) : score L A ≤ mass (4*L) A := by
  induction L generalizing A with
  | zero => simp [score,slot,stripe,unitSum,mass]
  | succ L ih =>
    specialize ih (A / 1099511627776)
    rw [Nat.mul_succ, mass, mass, mass, mass]
    simp only [score,Nat.shiftRight_eq_div_pow] at ih ⊢
    have h₀ := slot_le A L
    have h₁ := slot_le (A / 2^10) L
    have h₂ := slot_le (A / 2^20) L
    have h₃ := slot_le (A / 2^30) L
    simp only [Nat.div_div_eq_div_mul] at *
    norm_num at *
    omega

end A262954.Pack

namespace A262954.Pack
open Finset
variable {A L n K : ℕ} {f : ℕ → ℕ}

theorem carry (K L c : ℕ) (f : ℕ → ℕ) :
    mass L (c + encode 10 K f) ≤ c + ∑ i ∈ range K, f i ∧
    (c + (∑ i ∈ range K, f i) ≤ mass L (c + encode 10 K f) →
      ∀ i < K, f i < 1024) := by
  induction K generalizing L c f with
  | zero => simp [encode,mass_le]
  | succ K ih =>
    rw [sum_range_succ']
    cases L with
    | zero =>
      rw [mass]
      refine ⟨Nat.zero_le _,fun h i hi => ?_⟩
      rw [← sum_range_succ'] at h
      have : f i ≤ ∑ j ∈ range (K+1), f j :=
        single_le_sum (f := f) (fun j _ => Nat.zero_le _) (mem_range.mpr hi)
      omega
    | succ L =>
      rw [encode_step, ← add_assoc c, mass, show (2:ℕ)^10=1024 by decide, Nat.add_mul_mod_self_left,
        Nat.add_mul_div_left _ _ (by decide)]
      obtain ⟨h₁,h₂⟩ := ih L ((c+f 0)/1024) (fun i => f (i+1))
      refine ⟨by omega,fun h i hi => ?_⟩
      cases i with
      | zero => omega
      | succ i => exact h₂ (by omega) i (by omega)

theorem no_carry (hs : (∑ i ∈ range K, f i) ≤ score L (encode 10 K f)) :
    ∀ i < K, f i < 1024 := by
  have h := (carry K (4*L) 0 f).2
  simp only [zero_add] at h
  exact h (hs.trans (score_le L _))

end A262954.Pack

namespace A262954.Pack

def cut (D a b X Y Z H : ℕ) :=
  series 10 fourth X (Nat.log 2 X + 1) *
    (series 10 tri Y (Nat.log 2 Y + 1) *
      (series 10 (fun i => (i+a)^2-D) Z (Nat.log 2 Z + 1) +
       series 10 (fun i => 8*(i+b)^2-D) H (Nat.log 2 H + 1)))

def verify (D a b L U X Y Z H T : ℕ) : Prop :=
  let A := cut D a b X Y Z H + 510 * unitSum 10 U
  let M := 512 * (unitSum 10 U - unitSum 10 L)
  X*Y*(Z+H) + 510*U ≤ score T A ∧ A &&& M = M

end A262954.Pack

namespace A262954.Pack
open Finset
open OMA.S_oeis_a262954
variable {D a b L U X Y Z H T n K : ℕ}
def shifted (D a b : ℕ) : Choice Z H → ℕ
  | .inl i => (i.val+a)^2-D
  | .inr i => 8*(i.val+b)^2-D

def place (D a b : ℕ) (p : Box X Y Z H) :=
  fourth p.1.val + tri p.2.1.val + shifted D a b p.2.2

theorem shifted_inj (ha : D ≤ a^2) (hb : D ≤ 8*b^2) (hb' : 0 < b) :
    Function.Injective (shifted D a b (Z := Z) (H := H)) := by
  have h₁ (i : ℕ) : D ≤ (i+a)^2 := ha.trans (by gcongr; omega)
  have h₂ (i : ℕ) : D ≤ 8*(i+b)^2 := hb.trans (by gcongr; omega)
  have hn (i j : ℕ) : (i+a)^2-D ≠ 8*(j+b)^2-D := by
    intro h
    have he : (i+a)^2 = 8*(j+b)^2 := by have := h₁ i;have := h₂ j;omega
    apply sq_ne_eight (t:=i+a) _ (j+b) he
    by_contra! h
    rw [show i+a=0 by omega] at he
    have : 0 < 8*(j+b)^2 := by positivity
    omega
  rintro (i|i) (j|j) he <;> simp only [shifted] at he
  · have h : (i.val+a)^2 = (j.val+a)^2 := by have := h₁ i;have := h₁ j;omega
    exact congrArg Sum.inl (Fin.ext (Nat.add_right_cancel (Nat.pow_left_injective (by decide) h)))
  · exact (hn _ _ he).elim
  · exact (hn _ _ he.symm).elim
  · have h : (i.val+b)^2 = (j.val+b)^2 := by have := h₂ i;have := h₂ j;omega
    exact congrArg Sum.inr (Fin.ext (Nat.add_right_cancel (Nat.pow_left_injective (by decide) h)))

theorem as_pair (ha : D ≤ a^2) (hb : D ≤ 8*b^2)
    (p : Box X Y Z H) (he : place D a b p = n) :
    P (n+D) p.1.val (p.2.1.val+1) := by
  rcases p with ⟨x,y,(z|z)⟩
  · refine ⟨Nat.succ_pos _,z.val+a,.inl ?_⟩
    have hz : D ≤ (z.val+a)^2 := ha.trans (by gcongr;omega)
    change x.val^4 + (y.val+1)*(y.val+2)/2 + ((z.val+a)^2-D) = n at he
    dsimp;rw [show y.val+1+1=y.val+2 by omega];omega
  · refine ⟨Nat.succ_pos _,z.val+b,.inr ?_⟩
    have hz : D ≤ 8*(z.val+b)^2 := hb.trans (by gcongr;omega)
    change x.val^4 + (y.val+1)*(y.val+2)/2 + (8*(z.val+b)^2-D) = n at he
    dsimp;rw [show y.val+1+1=y.val+2 by omega];omega

def group (D a b X Y Z H n : ℕ) :=
  {p ∈ (univ : Finset (Box X Y Z H)) | place D a b p = n}

theorem group_ok (ha : D ≤ a^2) (hb : D ≤ 8*b^2) (hb' : 0 < b)
    (hc : 2 ≤ (group D a b X Y Z H n).card) : GoalAt (n+D) := by
  obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp hc
  have e := (mem_filter.mp hp).2
  have f := (mem_filter.mp hq).2
  apply ofTwo (as_pair ha hb p e) (as_pair ha hb q f)
  by_contra! h
  obtain ⟨x,y,z⟩ := p
  obtain ⟨u,v,w⟩ := q
  obtain rfl : x=u := Fin.ext h.1
  obtain rfl : y=v := Fin.ext (Nat.succ.inj h.2)
  have he : shifted D a b z = shifted D a b w := Nat.add_left_cancel (e.trans f.symm)
  exact hne (by rw [shifted_inj ha hb hb' he])

end A262954.Pack

namespace A262954.Pack
open Finset
variable {D a b L U X Y Z H T n K : ℕ}

theorem shifted_sum (D a b Z H : ℕ) :
    series 10 (fun i => (i+a)^2-D) Z (Nat.log 2 Z+1) +
    series 10 (fun i => 8*(i+b)^2-D) H (Nat.log 2 H+1) =
    ∑ u : Choice Z H, (2^10)^shifted D a b u := by
  have hq : Monotone (fun i : ℕ => (i+a)^2-D) := by intro i j hij;dsimp;gcongr
  have hp : Monotone (fun i : ℕ => 8*(i+b)^2-D) := by intro i j hij;dsimp;gcongr
  rw [series_eq hq,series_eq hp,Fintype.sum_sum_type]
  exact congrArg₂ (·+·) (Fin.sum_univ_eq_sum_range (fun i => (2^10)^((i+a)^2-D)) _).symm
    (Fin.sum_univ_eq_sum_range (fun i => (2^10)^(8*(i+b)^2-D)) _).symm

theorem cut_sum (D a b X Y Z H : ℕ) : cut D a b X Y Z H =
    ∑ p : Box X Y Z H, (2^10)^place D a b p := by
  have ht : Monotone tri := by intro i j hij; unfold tri;gcongr
  have hx : Monotone fourth := by intro i j hij; unfold fourth;gcongr
  rw [cut,series_eq hx,series_eq ht,shifted_sum,
      ← Fin.sum_univ_eq_sum_range (fun i => (2^10)^fourth i),
      ← Fin.sum_univ_eq_sum_range (fun i => (2^10)^tri i)]
  rw [sum_mul,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [sum_mul,mul_sum,Fintype.sum_prod_type]
  simp only [place,pow_add,mul_assoc,mul_sum]

theorem counted (D a b U X Y Z H : ℕ) : ∃ K, U ≤ K ∧
    cut D a b X Y Z H = encode 10 K (fun i => (group D a b X Y Z H i).card) ∧
    ∑ i ∈ range K, (group D a b X Y Z H i).card = X*Y*(Z+H) := by
  let S := (univ : Finset (Box X Y Z H))
  let K := S.sup (place D a b) + 1 + U
  have hl : ∀ p ∈ S, place D a b p ∈ range K := by
    intro p hp
    have hh := le_sup (f := place D a b) hp
    rw [mem_range]
    unfold K; omega
  refine ⟨K,by unfold K;omega,?_,?_⟩
  · rw [cut_sum,encode,← sum_fiberwise_of_maps_to hl (fun p => (2^10)^place D a b p)]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_comm,← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
  · have he := sum_fiberwise_of_maps_to hl (fun _ => (1:ℕ))
    simpa [group,S,Box,Choice,mul_assoc] using he

end A262954.Pack

namespace A262954.Pack
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem box1 : verify 0 0 1 1000001 65000001 62 9600 6800 2400 26600000 := by
  unfold verify
  decide +kernel
end A262954.Pack

namespace A262954.Pack
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem box2 : verify 47000000 6856 2424 18000001 56000001 63 9060 2994 1059 26600000 := by
  unfold verify
  decide +kernel
end A262954.Pack

namespace A262954.Pack
open Finset
variable {D a b L U X Y Z H T n K : ℕ}

theorem verify_ok (ha : D ≤ a^2) (hb : D ≤ 8*b^2) (hb' : 0 < b)
    (hc : verify D a b L U X Y Z H T) (hl : L ≤ n) (hu : n < U) : GoalAt (n+D) := by
  obtain ⟨K,hK,he,hm⟩ := counted D a b U X Y Z H
  obtain ⟨hs,ht⟩ := hc
  let f := fun i => (group D a b X Y Z H i).card + if i < U then 510 else 0
  have he' : cut D a b X Y Z H + 510 * unitSum 10 U = encode 10 K f := by
    rw [he,initial (by decide) hK,← encode_add]
  have hm' : ∑ i ∈ range K, f i = X*Y*(Z+H) + 510*U := by
    simp only [f,sum_add_distrib,hm]
    rw [← sum_filter,show (range K).filter (· < U) = range U by
      ext i; simp only [mem_filter,mem_range]; omega]
    simp [mul_comm]
  rw [he',← hm'] at hs
  have hd := no_carry hs
  have ht' := congrArg (fun x : ℕ => x.testBit (10-1+10*n)) ht
  rw [Nat.testBit_and,he',show (512:ℕ) = marker 10 by decide,mask (by decide) hl hu,
    Bool.and_true] at ht'
  let g := fun i => if i < K then f i else 0
  have hf : ∀ i, g i < 2^10 := by
    intro i
    unfold g
    split
    · exact hd i ‹_›
    · decide
  have eg : encode 10 K f = encode 10 K g := by
    unfold encode
    exact sum_congr rfl fun i hi => by simp only [g, if_pos (mem_range.mp hi)]
  rw [eg, bit (by decide) (hu.trans_le hK) hf, show g n = f n from if_pos (hu.trans_le hK)] at ht'
  apply group_ok (X:=X) (Y:=Y) (Z:=Z) (H:=H) ha hb hb'
  by_contra! h
  have hlt : f n < 2^(10-1) := by unfold f;rw [if_pos hu];norm_num;omega
  rw [Nat.testBit_eq_false_of_lt hlt] at ht'
  contradiction

theorem million103 (hn : 0 < n) (hm : n ≤ 103000000) : GoalAt n := by
  rcases le_or_gt n 1000000 with h|h
  · exact small hn h
  rcases le_or_gt n 65000000 with h'|h'
  · exact verify_ok (by decide) (by decide) (by decide) box1 h (by omega)
  have he := verify_ok (n:=n-47000000) (by decide) (by decide) (by decide) box2
    (by omega) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at he
end A262954.Pack

theorem OMA.solution : OMA.R_oeis_a262954_R1.H2 := by
  intro n hn
  change A262954.GoalAt n
  rcases le_or_gt n 103000000 with h|h
  · exact A262954.Pack.million103 (by omega) h
