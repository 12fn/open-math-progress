import Mathlib

/-!
# A prime count and a square count in two summand intervals

Source: https://oeis.org/A239430 (Zhi-Wei Sun)
Credit: @pyaf
-/

namespace OMA.S_oeis_a239430

/-- Number of primes in the interval (k, 2k]. -/
def intervalCount (k : ℕ) : ℕ := Nat.primeCounting (2 * k) - Nat.primeCounting k

/-- A239430, indexed from 1. The two summands have distinct roles. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Ico 1 n).filter fun k =>
    (intervalCount k).Prime ∧ IsSquare (intervalCount (n - k))).card

end OMA.S_oeis_a239430
open OMA.S_oeis_a239430
namespace A239430
open Nat Finset

def inc (u : ℕ) := if u.Prime then 1 else 0

lemma pi_step (n : ℕ) : primeCounting (n+1) = primeCounting n + inc (n+1) :=
  count_succ Nat.Prime (n+1)

lemma step (n : ℕ) :
    intervalCount (n+1) + inc (n+1) =
      intervalCount n + inc (2*n+1) + (if n = 0 then 1 else 0) := by
  by_cases hn : n = 0
  · subst n
    decide
  have h : inc (2*n+1+1) = 0 := by
    rw [show 2*n+1+1 = 2*(n+1) by omega, inc,
      if_neg (Nat.not_prime_mul (by decide) (by omega))]
  have hl := monotone_primeCounting (show n ≤ 2*n by omega)
  have hu := monotone_primeCounting (show n+1 ≤ 2*n+1+1 by omega)
  unfold intervalCount
  rw [show 2*(n+1) = 2*n+1+1 by omega, pi_step (2*n+1), pi_step (2*n),
      pi_step n, h, if_neg hn]
  rw [pi_step (2*n+1), pi_step (2*n), pi_step n, h] at hu
  omega


namespace Packed
def rep (d k : ℕ) := ((1 <<< (d*k)) - 1) / ((1 <<< d) - 1)
def sieve (M : ℕ) : ℕ → ℕ
  | 0 => 3
  | j+1 =>
    let d := j+2
    sieve M j ||| (rep d (M/d) <<< (2*d))

lemma rep_mul {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    rep d k * (2^d - 1) + 1 = 2^(d*k) := by
  have hp : 1 < 2^d := by exact lt_trans (by omega : 1 < d) Nat.lt_two_pow_self
  have he : 2^d-1 ∣ 2^(d*k)-1 := by
    rw [pow_mul]
    simpa using Nat.sub_dvd_pow_sub_pow (2^d) 1 k
  rw [rep,one_shiftLeft,one_shiftLeft, Nat.div_mul_cancel he, Nat.sub_add_cancel (by positivity : 0 < 2^(d*k))]

lemma rep_succ {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    rep d (k+1) = 1 + 2^d * rep d k := by
  have hp : 1 < 2^d := lt_trans (by omega : 1 < d) Nat.lt_two_pow_self
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^d - 1 by omega)
  have h := rep_mul hd (k+1)
  rw [mul_add,mul_one,pow_add] at h
  have hh := congrArg (fun z : ℕ => z * 2^d) (rep_mul hd k)
  nlinarith [Nat.sub_add_cancel hp.le]


lemma rep_bit {d : ℕ} (hd : 2 ≤ d) (k i : ℕ) (hi : i < d*k) :
    (rep d k).testBit i = true ↔ d ∣ i := by
  have hp : 1 < 2^d := lt_trans (by omega : 1 < d) Nat.lt_two_pow_self
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    rw [rep_succ hd]
    rw [mul_add,mul_one] at hi
    rcases lt_or_ge i d with h|h
    · have hlo : (1 + 2^d * rep d k) % 2^d = 1 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]
      have he := congrArg (fun m => m.testBit i) hlo
      change ((1 + 2^d * rep d k) % 2^d).testBit i = _ at he
      rw [Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and] at he
      rw [he]
      by_cases hz : i = 0
      · subst i; exact iff_of_true (by decide) (dvd_zero _)
      have hnd : ¬ d ∣ i := fun hh => h.not_ge (Nat.le_of_dvd (by omega) hh)
      rw [Nat.testBit_lt_two_pow (show 1 < 2^i by exact lt_of_le_of_lt (by omega : 1 ≤ i) Nat.lt_two_pow_self)]
      simp [hnd]
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [Nat.testBit_add,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hp,zero_add]
      simpa using ih j (by omega)



lemma strike {d M n : ℕ} (hd : 2 ≤ d) (hn : n ≤ M) :
    (rep d (M/d) <<< (2*d)).testBit n = true ↔ d ∣ n ∧ d < n := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  by_cases h : 2*d ≤ n
  · have hb := Nat.div_add_mod M d
    have hm := Nat.mod_lt M (show 0 < d by omega)
    have he := rep_bit hd (M/d) (n-2*d) (by omega)
    exact ⟨fun ha => ⟨(Nat.dvd_sub_iff_left h (dvd_mul_left d 2)).mp (he.mp ha.2),by omega⟩,
      fun ha => ⟨h,he.mpr (Nat.dvd_sub ha.1 (dvd_mul_left d 2))⟩⟩
  · have hno : ¬ (d ∣ n ∧ d < n) := by
      rintro ⟨⟨x,rfl⟩,hx⟩
      have h2 : 2 ≤ x := by
        by_contra! h'
        interval_cases x <;> simp at hx
      exact h (by rw [mul_comm 2]; exact Nat.mul_le_mul_left d h2)
    exact iff_of_false (fun hx => h hx.1) hno


lemma sieve_iff {M n : ℕ} (hn : n ≤ M) (k : ℕ) :
    (sieve M k).testBit n = true ↔
      n < 2 ∨ ∃ d, 2 ≤ d ∧ d ≤ k+1 ∧ d ∣ n ∧ d < n := by
  induction k with
  | zero =>
    rw [sieve,show (3:ℕ)=2^2-1 by decide,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact iff_of_eq (propext (by grind))
  | succ k ih =>
    rw [sieve,Nat.testBit_or,Bool.or_eq_true]
    have h := strike (show 2 ≤ k+2 by omega) hn
    constructor
    · rintro (h1|h1)
      · rcases ih.mp h1 with hl|⟨d,hd,hk,h2⟩
        · exact Or.inl hl
        · exact Or.inr ⟨d,hd,by omega,h2⟩
      · exact Or.inr ⟨k+2, by omega,le_rfl,h.mp h1⟩
    · rintro (hl|⟨d,hd,hk,h2⟩)
      · exact Or.inl (ih.mpr (Or.inl hl))
      · by_cases he : d = k+2
        · subst d; exact Or.inr (h.mpr h2)
        · exact Or.inl (ih.mpr (Or.inr ⟨d,hd,by omega,h2⟩))

lemma sieve_spec {M k n : ℕ} (hM : M < (k+2)^2) (hn : n ≤ M) :
    (sieve M k).testBit n = true ↔ ¬ n.Prime := by
  have h := sieve_iff hn k
  constructor
  · intro hx
    rcases h.mp hx with hl|⟨d,hd,_,hdn,hlt⟩
    · exact fun hp => hl.not_ge hp.two_le
    · exact Nat.not_prime_of_dvd_of_lt hdn hd hlt
  · intro hx
    apply h.mpr
    by_cases h2 : n < 2
    · exact Or.inl h2
    rw [Nat.prime_def_le_sqrt] at hx
    push Not at hx
    obtain ⟨d,hd,hs,hdiv⟩ := hx (by omega)
    have := Nat.sqrt_lt'.mpr (hn.trans_lt hM)
    exact Or.inr ⟨d,hd,by omega,hdiv, hs.trans_lt (Nat.sqrt_lt_self (by omega))⟩

def bit (s j : ℕ) : ℕ := Nat.land (Nat.shiftRight s j) 1
def cut (s b h : ℕ) := (s >>> b) % (1 <<< h)
noncomputable def sweep (p q r l v : ℕ) (n : ℕ) : ℕ × ℕ :=
  Nat.rec (motive:=fun _ => ℕ × ℕ) (v,0) (fun j a =>
    let f := Nat.sub (Nat.add a.1 (bit p j.succ)) (bit q (Nat.mul 2 j).succ)
    (f, Nat.lor a.2 (Nat.shiftLeft (Nat.sub 1 (bit r (Nat.sub f l))) j))) n
noncomputable def block (s h b v : ℕ) :=
  let l := v-h
  sweep (cut s b (h+1)) (cut s (2*b) (2*h+1)) (cut s l (2*h+1)) l v h
noncomputable def many (s h b v : ℕ) : ℕ → ℕ × ℕ
  | 0 => (v,0)
  | j+1 =>
    let a := many s h b v j
    let c := block s h (b+j*h) a.1
    (c.1, a.2 ||| (c.2 <<< (j*h)))

lemma bit_cut {s b h i : ℕ} (hi : i < h) :
    bit (cut s b h) i = 1 ↔ s.testBit (b+i) = true := by
  have aux (x : ℕ) : bit x i = 1 ↔ x.testBit i = true := by
    change (x >>> i) &&& 1 = 1 ↔ _
    rw [Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq,
      decide_eq_true_eq]
  rw [aux,cut,one_shiftLeft,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true hi,
    Bool.true_and]

lemma bit_inc {M k b h i : ℕ} (hM : M < (k+2)^2)
    (hi : i < h) (hb : b+i ≤ M) :
    bit (cut (sieve M k) b h) i + inc (b+i) = 1 := by
  have hiff := (bit_cut (s := sieve M k) (b := b) hi).trans (sieve_spec hM hb)
  have hbit (s : ℕ) : bit s i ≤ 1 := by
    change (s >>> i) &&& 1 ≤ 1
    rw [Nat.and_one_is_mod]
    omega
  have := hbit (cut (sieve M k) b h)
  rw [inc]
  split
  · rename_i hp
    have hh := mt hiff.mp (not_not.mpr hp)
    omega
  · rename_i hp
    rw [hiff.mpr hp]

lemma step_bounds (n : ℕ) :
    intervalCount (n+1) ≤ intervalCount n + 1 ∧
    intervalCount n ≤ intervalCount (n+1) + 1 := by
  by_cases hn : n = 0
  · subst n; decide
  have h := step n
  rw [if_neg hn] at h
  unfold inc at h
  split_ifs at h <;> omega

lemma lipschitz {x y : ℕ} (h : x ≤ y) :
    intervalCount y + x ≤ intervalCount x + y ∧
    intervalCount x + x ≤ intervalCount y + y := by
  induction y, h using Nat.le_induction with
  | base => omega
  | succ y _ ih =>
    have := step_bounds y
    omega


lemma sweep_step (p q r l v j : ℕ) :
    sweep p q r l v (j+1) =
      let a := sweep p q r l v j
      let f := a.1 + bit p (j+1) - bit q (2*j+1)
      (f, a.2 ||| ((1-bit r (f-l)) <<< j)) := rfl

lemma advance_packed {M k b h j : ℕ} (hM : M < (k+2)^2)
    (hb : 0 < b) (hmax : 2*(b+h) ≤ M) (hj : j < h) :
    intervalCount (b+j) + bit (cut (sieve M k) b (h+1)) (j+1)
      - bit (cut (sieve M k) (2*b) (2*h+1)) (2*j+1) = intervalCount (b+(j+1)) := by
  have h1 := bit_inc hM (show j+1 < h+1 by omega) (show b+(j+1) ≤ M by omega)
  have h2 := bit_inc hM (show 2*j+1 < 2*h+1 by omega) (show 2*b+(2*j+1) ≤ M by omega)
  have hh := step (b+j)
  rw [if_neg (by omega), show 2*(b+j)+1 = 2*b+(2*j+1) by omega,add_assoc b j 1] at hh
  omega


lemma packed_prime {M k b h j : ℕ} (hM : M < (k+2)^2)
    (hmax : 2*(b+h) ≤ M) (hj : j < h) :
    let f := intervalCount (b+(j+1))
    let l := intervalCount b - h
    1 - bit (cut (sieve M k) l (2*h+1)) (f-l) = inc f := by
  intro f l
  have h1 := lipschitz (show b ≤ b+(j+1) by omega)
  have h2 := lipschitz (Nat.zero_le (b+(j+1)))
  have hz : intervalCount 0 = 0 := by decide
  have he : l + (f-l) = f := by unfold l f; omega
  have hh := bit_inc hM (show f-l < 2*h+1 by unfold f l; omega)
    (show l + (f-l) ≤ M by rw [he]; unfold f; omega)
  rw [he] at hh
  omega


def ValidBlock (b j : ℕ) (a : ℕ × ℕ) : Prop :=
  a.1 = intervalCount (b+j) ∧ ∀ i, a.2.testBit i = true →
    i < j ∧ (intervalCount (b+(i+1))).Prime

lemma sweep_spec {M k b h j : ℕ} (hM : M < (k+2)^2)
    (hb : 0 < b) (hmax : 2*(b+h) ≤ M) (hj : j ≤ h) :
    let s := sieve M k
    let l := intervalCount b - h
    ValidBlock b j (sweep (cut s b (h+1)) (cut s (2*b) (2*h+1)) (cut s l (2*h+1))
        l (intervalCount b) j) := by
  let s := sieve M k
  let l := intervalCount b - h
  let row := sweep (cut s b (h+1)) (cut s (2*b) (2*h+1)) (cut s l (2*h+1)) l (intervalCount b)
  change ValidBlock b j (row j)
  induction j with
  | zero =>
    change ValidBlock b 0 (intervalCount b,0)
    simp [ValidBlock]
  | succ j ih =>
    obtain ⟨he,hi⟩ := ih (by omega)
    have hr : row (j+1) = (intervalCount (b+(j+1)),(row j).2 |||
        (inc (intervalCount (b+(j+1))) <<< j)) := by
      unfold row at he ⊢
      rw [sweep_step]
      simp only [he,s,l,advance_packed hM hb hmax (show j < h by omega),
        packed_prime hM hmax (show j < h by omega)]
    rw [hr]
    refine ⟨rfl,?_⟩
    intro i hx
    rw [Nat.testBit_or,Bool.or_eq_true] at hx
    rcases hx with h0|h0
    · exact ⟨(hi i h0).1.trans j.lt_succ_self, (hi i h0).2⟩
    · unfold inc at h0
      split at h0
      · rename_i hp
        rw [one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at h0
        subst i
        exact ⟨j.lt_succ_self,hp⟩
      · simp at h0


lemma many_spec {M k b h j : ℕ} (hM : M < (k+2)^2)
    (hb : 0 < b) (hmax : 2*(b+j*h) ≤ M) :
    ValidBlock b (j*h) (many (sieve M k) h b (intervalCount b) j) := by
  induction j with
  | zero => simp [ValidBlock,many]
  | succ j ih =>
    rw [Nat.succ_mul j h] at hmax
    have hi := ih (by omega)
    have hs : ValidBlock (b+j*h) h
        (block (sieve M k) h (b+j*h) (intervalCount (b+j*h))) :=
      sweep_spec hM (by omega) (by omega) le_rfl
    rw [many,Nat.succ_mul j h]
    simp only [ValidBlock,hi.1,hs.1]
    refine ⟨by rw [add_assoc], ?_⟩
    intro i hx
    rw [Nat.testBit_or,Bool.or_eq_true] at hx
    rcases hx with hl|hr
    · obtain ⟨hlt,hp⟩ := hi.2 i hl
      exact ⟨by omega,hp⟩
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hr
      obtain ⟨hlt,hp⟩ := hs.2 _ hr.2
      rw [show b+j*h+(i-j*h+1)=b+(i+1) by omega] at hp
      exact ⟨by omega,hp⟩



lemma valid_mask {M j k h : ℕ} (hM : M < (k+2)^2)
    (hmax : 2*(1+j*h) ≤ M) (n : ℕ)
    (hn : ((many (sieve M k) h 1 1 j).2 <<< 2).testBit n = true) :
    0 < n ∧ (intervalCount n).Prime := by
  have hm := many_spec (by exact hM) (by decide : 0 < 1) hmax
  rw [show intervalCount 1 = 1 by decide] at hm
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hn
  obtain ⟨_,hp⟩ := hm.2 _ hn.2
  rw [show 1+(n-2+1)=n by omega] at hp
  exact ⟨by omega,hp⟩


def sqB : ℕ → ℕ
  | 0 => 0
  | k+1 => sqB k ||| (1 <<< ((k+1)*(k+1)))

noncomputable def rows (X s Q : ℕ) (n : ℕ) : ℕ × ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (1,X <<< 1,0) (fun j a =>
    let f := Nat.sub (Nat.add a.1 (bit s (j+2))) (bit s (2*j+3))
    let y := Nat.shiftLeft X (j+2)
    (f, if bit Q f == 1 then
      (Nat.lor a.2.1 y, Nat.lor a.2.2 (Nat.land a.2.1 y)) else a.2)) n

noncomputable def Pmask (M k h j : ℕ) :=
  (many (sieve M k) h 1 1 j).2 <<< 2

noncomputable def full (M k h j : ℕ) :=
  (rows (Pmask M k h j) (sieve 80000 282) (sqB 200) 39999).2.2

lemma bit_iff (s i : ℕ) : bit s i = 1 ↔ s.testBit i = true := by
  change (s >>> i) &&& 1 = 1 ↔ _
  rw [Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_true_eq]

lemma sieve_inc {M k i : ℕ} (hM : M < (k+2)^2) (hi : i ≤ M) :
    bit (sieve M k) i + inc i = 1 := by
  have he := (bit_iff _ _).trans (sieve_spec hM hi)
  have hbit : bit (sieve M k) i ≤ 1 := by
    change (sieve M k >>> i) &&& 1 ≤ 1
    rw [Nat.and_one_is_mod]
    omega
  rw [inc]
  split
  · rename_i hp
    have hh := mt he.mp (not_not.mpr hp)
    omega
  · rename_i hp
    rw [he.mpr hp]

lemma sqB_spec {r i : ℕ} (hi : bit (sqB r) i = 1) : IsSquare i := by
  rw [bit_iff] at hi
  induction r with
  | zero => simp [sqB] at hi
  | succ r ih =>
    rw [sqB,Nat.testBit_or,Bool.or_eq_true,one_shiftLeft,Nat.testBit_two_pow,
      decide_eq_true_eq] at hi
    exact hi.elim ih (fun e => ⟨_,e.symm⟩)

lemma nextF {M k j : ℕ} (hM : M < (k+2)^2) (hj : 2*j+3 ≤ M) :
    intervalCount (j+1) + bit (sieve M k) (j+2) - bit (sieve M k) (2*j+3) =
      intervalCount (j+2) := by
  have h1 := sieve_inc hM (show j+2 ≤ M by omega)
  have h2 := sieve_inc hM hj
  have hs := step (j+1)
  rw [if_neg (by omega),show 2*(j+1)+1=2*j+3 by omega] at hs
  change intervalCount (j+2) + inc (j+2) = _ at hs
  omega

def pairAt (n t k : ℕ) : Prop :=
  (0 < k ∧ k < n) ∧ (intervalCount k).Prime ∧ IsSquare (intervalCount (n-k)) ∧ n-k ≤ t

lemma two_of_pairs {n t u k l : ℕ} (hk : pairAt n t k) (hl : pairAt n u l) (hne : k ≠ l) :
    2 ≤ a n := by
  exact Finset.one_lt_card.mpr
    ⟨k, mem_filter.mpr ⟨mem_Ico.mpr hk.1, hk.2.1, hk.2.2.1⟩, l,
        mem_filter.mpr ⟨mem_Ico.mpr hl.1, hl.2.1, hl.2.2.1⟩, hne⟩


lemma one_row {X n m : ℕ} (hX : ∀ k, X.testBit k = true → 0 < k ∧ (intervalCount k).Prime)
    (hm : 0 < m) (hs : IsSquare (intervalCount m)) (h : (X <<< m).testBit n = true) :
    ∃ k, pairAt n m k ∧ n-k = m := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨h1,h2⟩ := hX _ h.2
  have he : n-(n-m)=m := by omega
  refine ⟨n-m,⟨⟨h1,by omega⟩,h2,?_,he.le⟩,he⟩
  rwa [he]

lemma rows_step (X s Q j : ℕ) :
    rows X s Q (j+1) =
      let a := rows X s Q j
      let f := a.1 + bit s (j+2) - bit s (2*j+3)
      let y := X <<< (j+2)
      (f, if bit Q f == 1 then (a.2.1 ||| y,a.2.2 ||| (a.2.1 &&& y)) else a.2) := rfl

lemma rows_spec {M k r X j : ℕ} (hM : M < (k+2)^2) (hj : 2*j+1 ≤ M)
    (hX : ∀ i, X.testBit i = true → 0 < i ∧ (intervalCount i).Prime) :
    let z := rows X (sieve M k) (sqB r) j
    z.1 = intervalCount (j+1) ∧ (∀ n, z.2.1.testBit n = true → ∃ i, pairAt n (j+1) i) ∧
      (∀ n, z.2.2.testBit n = true → 2 ≤ a n) := by
  induction j with
  | zero =>
    change 1 = intervalCount 1 ∧ (∀ n, (X <<< 1).testBit n = true → ∃ i, pairAt n 1 i) ∧
      (∀ n, (0:ℕ).testBit n = true → 2 ≤ a n)
    refine ⟨by decide,?_,by simp⟩
    intro n hn
    obtain ⟨i,h,_⟩ := one_row hX (by decide : 0 < 1) (by decide) hn
    exact ⟨i,h⟩
  | succ j ih =>
    have hi := ih (by omega)
    simp only [rows_step,hi.1,nextF hM (by omega : 2*j+3 ≤ M)]
    have lift (n i : ℕ) (h : pairAt n (j+1) i) : pairAt n (j+2) i :=
      ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans (Nat.le_succ _)⟩
    split
    · rename_i hq
      have hs := sqB_spec (beq_iff_eq.mp hq)
      simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true]
      refine ⟨trivial,?_,?_⟩
      · rintro n (h|h)
        · obtain ⟨i,h⟩ := hi.2.1 n h
          exact ⟨i,lift n i h⟩
        · obtain ⟨i,h,_⟩ := one_row hX (by omega : 0 < j+2) hs h
          exact ⟨i,h⟩
      · rintro n (h|⟨h₁,h₂⟩)
        · exact hi.2.2 n h
        · obtain ⟨i,h⟩ := hi.2.1 n h₁
          obtain ⟨l,hl,he⟩ := one_row hX (by omega : 0 < j+2) hs h₂
          exact two_of_pairs h hl (by have := h.2.2.2; omega)
    · refine ⟨trivial,?_,hi.2.2⟩
      intro n hn
      obtain ⟨i,h⟩ := hi.2.1 n hn
      exact ⟨i,lift n i h⟩


lemma full_spec {M k h j : ℕ} (hm : M < (k+2)^2) (hmax : 2*(1+j*h) ≤ M)
    (n : ℕ) (hn : (full M k h j).testBit n = true) : 2 ≤ a n :=
  (rows_spec (M:=80000) (k:=282) (r:=200) (X:=Pmask M k h j) (j:=39999)
    (by decide) (by decide) (valid_mask hm hmax)).2.2 n hn

lemma getMask {z n b : ℕ} (hl : 21 ≤ n) (hu : n-21 < b)
    (eq : (z >>> 21) % 2 ^ b = 2 ^ b - 1) : z.testBit n = true := by
  have h := congrArg (fun x : ℕ => x.testBit (n-21)) eq
  change ((z >>> 21) % 2 ^ b).testBit (n-21) = (2 ^ b - 1 : ℕ).testBit (n-21) at h
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.add_sub_of_le hl,
      Nat.testBit_two_pow_sub_one, decide_eq_true (show n-21 < b by omega), Bool.true_and] at h
  exact h

lemma certify {M k h j b n : ℕ} (hm : M < (k+2)^2) (hmax : 2*(1+j*h) ≤ M)
    (hc : (full M k h j >>> 21) % (1 <<< b) = (1 <<< b) - 1)
    (hl : 21 ≤ n) (hu : n-21 < b) : 2 ≤ a n := by
  rw [Nat.one_shiftLeft] at hc
  exact full_spec hm hmax n (getMask hl hu hc)

lemma certifiedPrime {M k h j n : ℕ} (hm : M < (k+2)^2) (hmax : 2*(1+j*h) ≤ M)
    (hc : (Pmask M k h j).testBit n = true) : (intervalCount n).Prime :=
  (valid_mask hm hmax n hc).2

set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem huge :
    ((full 2000010 1414 1000 1000 >>> 21) % (1 <<< 999980)) = (1 <<< 999980) - 1 ∧
    (Pmask 2000010 1414 1000 1000).testBit 999865 = true ∧
    (Pmask 2000010 1414 1000 1000).testBit 999860 = true := by
  decide +kernel

theorem million {n : ℕ} (hl : 21 ≤ n) (hu : n ≤ 1000000) : 2 ≤ a n :=
  certify (M:=2000010) (k:=1414) (h:=1000) (j:=1000) (b:=999980)
    (by decide) (by decide) huge.1 hl (by omega)

lemma basePrime {n : ℕ} (hc : (Pmask 2000010 1414 1000 1000).testBit n = true) :
    (intervalCount n).Prime :=
  certifiedPrime (M:=2000010) (k:=1414) (h:=1000) (j:=1000) (by decide) (by decide) hc
end Packed

