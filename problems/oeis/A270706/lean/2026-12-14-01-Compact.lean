import Base
namespace A270706.Compact
open Pack (Qm Qp Ys Zs Idx val triple triple_rep triple_inj)
def R : ℕ := 512
def enc (f : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => enc f i k + (enc f (i+2^k) k <<< (9*(f (i+2^k)-f i)))
def ones (n : ℕ) := ((1 <<< (9*n))-1)/(R-1)
def spread (P : ℕ) :=
  let a := P >>> 1
  let b := a ||| a >>> 1
  let c := b ||| b >>> 2
  c ||| c >>> 4
def mask (H : ℕ) := ((1 <<< (36*H))-1)/68719476735*511
def col (P H : ℕ) := (P &&& mask H) % 68719476735
def audit (P H : ℕ) :=
  col P H + col (P >>> 9) H + col (P >>> 18) H + col (P >>> 27) H
def check (P N lo : ℕ) :=
  (((spread P ||| ((1 <<< (9*lo))-1)) &&& ones N) == ones N)

open Finset
noncomputable section
def dig (P n : ℕ) := P / R^n % R
def mass : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s+1, P => P%R + mass s (P/R)

lemma dig_zero (P : ℕ) : dig P 0 = P%R := by simp [dig]
lemma dig_step (P n : ℕ) : dig P (n+1) = dig (P/R) n := by
  rw [dig,dig,pow_succ',Nat.div_div_eq_div_mul]

lemma inc_bound (s P k : ℕ) : mass s (P + R^k) ≤ mass s P + 1 := by
  induction s generalizing k P with
  | zero => simp [mass]
  | succ s ih =>
    rw [mass,mass]
    cases k with
    | zero =>
      rw [pow_zero]
      have h := ih (P/R) 0
      rw [pow_zero] at h
      unfold R at *
      by_cases hc : (P+1)/512 = P/512
      · rw [hc]; omega
      · rw [show (P+1)/512 = P/512+1 by omega]; omega
    | succ k =>
      rw [pow_succ',Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide : 0 < R)]
      have := ih (P/R) k
      omega



lemma inc_exact (s P k : ℕ) (he : mass s P + 1 ≤ mass s (P+R^k)) (n : ℕ) :
    dig (P+R^k) n = dig P n + if k = n then 1 else 0 := by
  induction s generalizing k P n with
  | zero => simp [mass] at he
  | succ s ih =>
    rw [mass,mass] at he
    cases k with
    | zero =>
      rw [pow_zero] at he ⊢
      have h := inc_bound s (P/R) 0
      rw [pow_zero] at h
      have hc : (P+1)/R = P/R := by
        unfold R at *
        by_contra hn
        rw [show (P+1)/512 = P/512+1 by omega] at he
        omega
      cases n with
      | zero =>
        rw [dig_zero,dig_zero,if_pos rfl]
        unfold R at *
        omega
      | succ n => simp only [dig_step,hc,Nat.zero_ne_add_one,if_false,add_zero]
    | succ k =>
      rw [pow_succ',Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide : 0 < R)] at he
      cases n with
      | zero => simp [dig_zero,pow_succ']
      | succ n =>
        rw [dig_step,dig_step,pow_succ',Nat.add_mul_div_left _ _ (by decide : 0 < R),
          ih _ _ (by omega)]
        simp

lemma mass_zero (s : ℕ) : mass s 0 = 0 := by
  induction s <;> simp_all [mass]

lemma mass_le (s : ℕ) (S : Finset Idx) : mass s (∑ t ∈ S, R^val t) ≤ S.card := by
  induction S using Finset.induction_on with
  | empty => simp [mass_zero]
  | @insert a S ha ih =>
    rw [sum_insert ha,add_comm,card_insert_of_notMem ha]
    exact (inc_bound s _ _).trans (Nat.add_le_add_right ih _)

lemma mass_exact (s : ℕ) (S : Finset Idx)
    (h : S.card ≤ mass s (∑ t ∈ S, R^val t)) (n : ℕ) :
    dig (∑ t ∈ S, R^val t) n = (S.filter fun t => Pack.val t = n).card := by
  induction S using Finset.induction_on with
  | empty => simp [dig]
  | @insert a S ha ih =>
    rw [sum_insert ha,add_comm,card_insert_of_notMem ha] at h
    have := inc_bound s (∑ t ∈ S, R^val t) (val a)
    have := mass_le s S
    rw [sum_insert ha,add_comm,inc_exact s _ _ (by omega),ih (by omega),filter_insert]
    split
    · rw [card_insert_of_notMem (by simp [ha])]
    · simp


lemma mask_step (H : ℕ) : mask (H+1) = 2^36 * mask H + 511 := by
  have hg : ∀ n : ℕ, ∃ k : ℕ, 2^(36*n) = k*68719476735+1 := by
    intro n
    induction n with
    | zero => exact ⟨0,by decide⟩
    | succ n ih =>
      obtain ⟨k,hk⟩ := ih
      refine ⟨2^36*k+1,?_⟩
      rw [mul_add,mul_one,pow_add,hk]
      ring
  obtain ⟨k,hk⟩ := hg H
  have hl : 2^(36*(H+1)) = (2^36*k+1)*68719476735+1 := by
    rw [mul_add,mul_one,pow_add,hk]
    ring
  simp only [mask,Nat.shiftLeft_eq,one_mul,hl,hk,Nat.add_sub_cancel,Nat.mul_div_cancel _
    (by decide : 0 < 68719476735)]
  ring



lemma masked (H P : ℕ) :
    (P &&& mask (H+1)) = 2^36 * ((P / 2^36) &&& mask H) + P % R := by
  rw [mask_step]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_land, Nat.testBit_two_pow_mul_add _ (by decide : 511 < 2^36),
    Nat.testBit_two_pow_mul_add _ (show P % R < 2^36 from
      (Nat.mod_lt P (by decide : 0 < R)).trans (by decide))]
  by_cases hj : j < 36
  · rw [if_pos hj,if_pos hj,show 511 = 2^9-1 by decide,Nat.testBit_two_pow_sub_one,
      show R = 2^9 by decide,Nat.testBit_mod_two_pow,Bool.and_comm]
  · rw [if_neg hj,if_neg hj,Nat.testBit_land,←Nat.testBit_add,Nat.sub_add_cancel (by omega)]

lemma col_step (P H : ℕ) :
    col P (H+1) ≤ P % R + col (P / 2^36) H := by
  rw [col,masked,col]
  generalize ((P / 2^36) &&& mask H) = z
  rw [show 2^36*z + P%R = 68719476735*z + (z + P%R) by ring,
    add_comm (68719476735*z),Nat.add_mul_mod_self_left,add_comm z,
    ←Nat.add_mod_mod]
  exact Nat.mod_le _ _

lemma audit_mass (P H : ℕ) : audit P H ≤ mass (4*H) P := by
  induction H generalizing P with
  | zero => simp [audit,col,show mask 0 = 0 by decide,mass]
  | succ H ih =>
    rw [Nat.mul_succ]
    simp only [mass]
    unfold audit
    refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (col_step ..) (col_step ..))
      (col_step ..)) (col_step ..)).trans ?_
    specialize ih (P/2^36)
    simp only [audit,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,R] at ih ⊢
    norm_num at ih ⊢
    omega

lemma rp (d : ℕ) : 2^(9*d) = R^d := by rw [pow_mul]; rfl

lemma enc_eq {f : ℕ → ℕ} (hf : Monotone f) (k i : ℕ) :
    R^(f i) * enc f i k = ∑ j ∈ range (2^k), R^(f (i+j)) := by
  induction k generalizing i with
  | zero => simp [enc]
  | succ k ih =>
    rw [enc,Nat.shiftLeft_eq,rp,mul_add,ih,mul_comm (enc ..),←mul_assoc,←pow_add,
      Nat.add_sub_of_le (hf (Nat.le_add_right ..)),ih,pow_succ,mul_two,sum_range_add]
    simp only [add_assoc]

lemma enc_base {f : ℕ → ℕ} (hf : Monotone f) (k : ℕ) :
    (enc f 0 k <<< (9*f 0)) = ∑ j ∈ range (2^k), R^(f j) := by
  rw [Nat.shiftLeft_eq,rp,mul_comm,enc_eq hf]
  simp

lemma ones_eq (n : ℕ) : ones n * (R-1) + 1 = R^n := by
  have h : ∃ u : ℕ, u*(R-1)+1 = R^n := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨u,hu⟩ := ih
      refine ⟨u*R+1,?_⟩
      rw [pow_succ,←hu]
      unfold R; ring
  obtain ⟨u,hu⟩ := h
  rw [ones,Nat.shiftLeft_eq,one_mul,rp,←hu,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by decide : 0 < R-1)]

lemma ones_parts {n N : ℕ} (hn : n < N) :
    ∃ c : ℕ, ones N = ones n + R^n + R^(n+1)*c := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ N from hn)
  refine ⟨ones k,?_⟩
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < R-1)
  apply Nat.add_right_cancel (m := 1)
  rw [ones_eq,hk,pow_add,←ones_eq k]
  have := ones_eq n
  rw [pow_succ]
  unfold R at *
  ring_nf at this ⊢
  omega



lemma ones_bit {n N : ℕ} (hn : n < N) : (ones N).testBit (9*n) = true := by
  obtain ⟨c,hc⟩ := ones_parts hn
  have hs : ones n < R^n := by
    have := ones_eq n
    unfold R at *
    omega
  rw [Nat.testBit_eq_decide_div_mod_eq, rp,hc,pow_succ,add_assoc,mul_assoc,
    ←mul_one_add,Nat.add_mul_div_left _ _ (pow_pos (by decide : 0 < R) _),
    Nat.div_eq_of_lt hs]
  unfold R
  simp <;> omega
lemma detect (P n : ℕ) (h : (spread P).testBit (9*n) = true) : 1 < dig P n := by
  by_contra! hn
  have he (k : ℕ) (hk : 1 ≤ k) (hl : k < 9) : P.testBit (k+9*n) = false := by
    have ht : (dig P n).testBit k = false := Nat.testBit_lt_two_pow
      (lt_of_le_of_lt hn (Nat.one_lt_two_pow (by omega)))
    rw [Nat.testBit_add,rp]
    rw [dig,show R = 2^9 by decide,Nat.testBit_mod_two_pow,decide_eq_true hl,Bool.true_and] at ht
    exact ht
  simp only [spread,Nat.testBit_lor,Nat.testBit_shiftRight,←add_assoc] at h
  simp [he 1,he 2,he 3,he 4,he 5,he 6,he 7,he 8] at h


lemma sound {S : Finset Idx} {P N n lo H : ℕ}
    (he : P = ∑ t ∈ S, R^Pack.val t) (ha : S.card ≤ audit P H)
    (hc : check P N lo = true) (hlo : lo ≤ n) (hhi : n < N) : DoubleRep n := by
  unfold check at hc
  have h := congrArg (fun x : ℕ => x.testBit (9*n)) (eq_of_beq hc)
  have hh : ¬(9*n < 9*lo) := by omega
  simp only [Nat.testBit_land,Nat.testBit_lor,Nat.shiftLeft_eq,one_mul,
    Nat.testBit_two_pow_sub_one,decide_eq_false hh,ones_bit hhi,
    Bool.and_true,Bool.or_false] at h
  have hh' := detect P n h
  have hm := ha.trans (audit_mass ..)
  rw [he] at hm hh'
  rw [mass_exact _ S hm] at hh'
  obtain ⟨a,b,ha,hb,hn⟩ := one_lt_card_iff.mp hh'
  exact ⟨triple a,triple b,(mem_filter.mp ha).2 ▸ triple_rep a,
    (mem_filter.mp hb).2 ▸ triple_rep b,triple_inj.ne hn⟩

def blocks (f : ℕ → ℕ) (i : ℕ) : List ℕ → ℕ
  | [] => 0
  | k :: ks => (enc f i k <<< (9*f i)) + blocks f (i+2^k) ks

def size : List ℕ → ℕ
  | [] => 0
  | k :: ks => 2^k + size ks

lemma blocks_eq {f : ℕ → ℕ} (hf : Monotone f) (ks : List ℕ) (i : ℕ) :
    blocks f i ks = ∑ j ∈ range (size ks), R^(f (i+j)) := by
  induction ks generalizing i with
  | nil => simp [size,blocks]
  | cons k ks ih =>
    rw [size,blocks,Nat.shiftLeft_eq,rp,mul_comm,enc_eq hf,ih,sum_range_add]
    simp only [add_assoc]

def product (a b : List ℕ) :=
  (blocks Qm 0 [5] + blocks Qp 0 [5]) * (blocks Ys 0 a * blocks Zs 0 b)
def grid (a b : List ℕ) : Finset Idx :=
  univ ×ˢ range (size [5]) ×ˢ range (size a) ×ˢ range (size b)
lemma product_eq (a b : List ℕ) : product a b = ∑ t ∈ grid a b, R^Pack.val t := by
  have h1 : Monotone Qm := by intro i j h; unfold Qm; gcongr
  have h2 : Monotone Qp := by intro i j h; unfold Qp; gcongr
  have h3 : Monotone Ys := by intro i j h; unfold Ys; gcongr
  have h4 : Monotone Zs := by intro i j h; unfold Zs; gcongr
  rw [product,blocks_eq h1,blocks_eq h2,blocks_eq h3,blocks_eq h4]
  unfold grid
  rw [sum_product,Fintype.sum_bool,add_mul,add_comm (_ * _)]
  simp only [sum_product,Pack.val,if_true,Bool.false_eq_true,if_false,pow_add,zero_add]
  simp_rw [←mul_sum]
  simp_rw [←sum_mul]

lemma grid_size (a b : List ℕ) : (grid a b).card = 2*(size [5]*(size a*size b)) := by
  simp only [grid,card_product,card_range,card_univ,Fintype.card_bool]

end
end A270706.Compact
