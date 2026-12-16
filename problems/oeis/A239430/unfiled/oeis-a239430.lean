import OMAStatements.S_oeis_a239430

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
/-- A pattern with a set bit every d places. -/
def rep (d k : ℕ) := ((1 <<< (d*k)) - 1) / ((1 <<< d) - 1)
/-- Bit i indicates that i is not prime after striking factors up to k+1. -/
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

/-- The value of F, the mask of sums covered once or more, and the mask covered twice or more. -/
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma small : ∀ n : Fin 21, (4 < n.val → 0 < a n.val) ∧
    (1 ≤ n.val → (a n.val = 1 ↔ n.val ∈ ([5, 6, 20] : List ℕ))) := by
  decide +kernel

theorem through_million (n : ℕ) (hn : n ≤ 1000000) :
    (4 < n → 0 < a n) ∧ (1 ≤ n → (a n = 1 ↔ n ∈ ([5, 6, 20] : List ℕ))) := by
  by_cases h : n < 21
  · exact small ⟨n,h⟩
  have := Packed.million (by omega : 21 ≤ n) hn
  simp
  omega

theorem reduce_million (tail : ∀ n, 1000000 < n → 2 ≤ a n) :
    (∀ n : ℕ, 4 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([5, 6, 20] : List ℕ))) := by
  constructor
  · intro n hn
    rcases le_or_gt n 1000000 with h|h
    · exact (through_million n h).1 hn
    · exact lt_of_lt_of_le (by decide) (tail n h)
  · intro n hn
    rcases le_or_gt n 1000000 with h|h
    · exact (through_million n h).2 hn
    · have := tail n h
      simp
      omega

def P (k : ℕ) := if (intervalCount k).Prime then 1 else 0
def S (m : ℕ) := if 0 < m ∧ IsSquare (intervalCount m) then 1 else 0

def conv (f g : ℕ → ℕ) (n : ℕ) :=
  ∑ k ∈ range (n+1), f k * g (n-k)

lemma a_eq (n : ℕ) : a n = conv P S n := by
  have he : ((Ico 1 n).filter fun k =>
        (intervalCount k).Prime ∧ IsSquare (intervalCount (n-k))) =
      ((range (n+1)).filter fun k => (intervalCount k).Prime ∧
        (0 < n-k ∧ IsSquare (intervalCount (n-k)))) := by
    ext k
    simp only [mem_filter, mem_range, mem_Ico]
    by_cases h : k = 0
    · subst k
      simp [intervalCount,Nat.not_prime_zero]
    · grind
  rw [a, he, card_filter, conv]
  refine sum_congr rfl fun k _ => ?_
  unfold P S
  split_ifs <;> simp_all only [mul_one,mul_zero]
  tauto

def shift (f : ℕ → ℕ) (n : ℕ) := f (n+1)
def interiorAt (f : ℕ → ℕ) (n : ℕ) := min (f n) (f (n+1))
def leftAt (f : ℕ → ℕ) (n : ℕ) := f (n+1) - f n
def rightAt (f : ℕ → ℕ) (n : ℕ) := f n - f (n+1)

lemma conv_left {f : ℕ → ℕ} (hf : f 0 = 0) (g : ℕ → ℕ) (n : ℕ) :
    conv f g (n+1) = conv (shift f) g n := by
  simp only [conv, sum_range_succ' (n := n+1), hf, zero_mul, add_zero,
    Nat.add_sub_add_right, shift]

lemma conv_right {g : ℕ → ℕ} (hg : g 0 = 0) (f : ℕ → ℕ) (n : ℕ) :
    conv f g (n+1) = conv f (shift g) n := by
  rw [conv, sum_range_succ, Nat.sub_self, hg, mul_zero, add_zero, conv]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [show n+1-k = n-k+1 by omega, shift]

lemma split_left (f g : ℕ → ℕ) (n : ℕ) :
    conv f g n = conv (interiorAt f) g n + conv (rightAt f) g n := by
  simp only [conv, ← sum_add_distrib, ← add_mul]
  apply sum_congr rfl
  intro i _
  congr 1
  unfold interiorAt rightAt
  omega

lemma split_right (f g : ℕ → ℕ) (n : ℕ) :
    conv f g n = conv f (interiorAt g) n + conv f (rightAt g) n := by
  simp only [conv, ← sum_add_distrib, ← mul_add]
  apply sum_congr rfl
  intro i _
  congr 1
  unfold interiorAt rightAt
  omega

lemma shift_left (f g : ℕ → ℕ) (n : ℕ) :
    conv (shift f) g n = conv (interiorAt f) g n + conv (leftAt f) g n := by
  simp only [conv, ← sum_add_distrib, ← add_mul]
  apply sum_congr rfl
  intro i _
  congr 1
  unfold shift interiorAt leftAt
  omega

lemma shift_right (f g : ℕ → ℕ) (n : ℕ) :
    conv f (shift g) n = conv f (interiorAt g) n + conv f (leftAt g) n := by
  simp only [conv, ← sum_add_distrib, ← mul_add]
  apply sum_congr rfl
  intro i _
  congr 1
  unfold shift interiorAt leftAt
  omega

/-- Number of runs along the diagonal of sum n+1. -/
def runs (n : ℕ) := conv (leftAt P) S n + conv (interiorAt P) (rightAt S) n
def joins := conv (interiorAt P) (interiorAt S)
def starts := conv (leftAt P) (leftAt S)
def ends (n : ℕ) := conv (rightAt P) (rightAt S) (n+1)

lemma runs_count (n : ℕ) : a (n+1) = runs n + joins n := by
  rw [a_eq, conv_left (show P 0 = 0 by decide), shift_left,
    split_right (interiorAt P) S, runs, joins]
  omega

lemma runs_step (n : ℕ) : runs (n+1) + ends n = runs n + starts n := by
  unfold runs ends starts
  rw [add_assoc, ← split_left P (rightAt S), conv_left (show P 0 = 0 by decide),
      conv_right (show S 0 = 0 by decide), shift_right, shift_left,
      split_right (leftAt P) S]
  omega

lemma runs_sum (n : ℕ) :
    runs n + ∑ i ∈ range n, ends i = ∑ i ∈ range n, starts i := by
  induction n with
  | zero => rw [sum_range_zero, sum_range_zero]; decide
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    have := runs_step n
    omega

theorem endpoint_criterion (n : ℕ) : 2 ≤ a (n+1) ↔
    2 + ∑ i ∈ range n, ends i ≤ joins n + ∑ i ∈ range n, starts i := by
  rw [runs_count, ← runs_sum]
  omega

def together (n : ℕ) := conv (rightAt P) (rightAt S) n
def mixed (n : ℕ) :=
  conv (leftAt P) (rightAt S) n + conv (rightAt P) (leftAt S) n

theorem curvature (n : ℕ) :
    a n + a (n+2) + mixed n = 2 * a (n+1) + together n + starts n := by
  have hp : P 0 = 0 := by decide
  have hs : S 0 = 0 := by decide
  have h0 := a_eq n
  rw [split_left,split_right,split_right (rightAt P)] at h0
  have h1 := a_eq (n+1)
  rw [conv_left hp, shift_left, split_right, split_right (leftAt P)] at h1
  have h1' := a_eq (n+1)
  rw [conv_right hs, split_left, shift_right, shift_right (rightAt P)] at h1'
  have h2 := a_eq (n+2)
  rw [conv_left hp, conv_right hs, shift_left, shift_right, shift_right (leftAt P)] at h2
  unfold together starts mixed
  omega

lemma continuations (n : ℕ) (h : 3 + together n + starts n ≤ a n + a (n+2)) :
    2 ≤ a (n+1) := by
  have hc := curvature n
  omega

lemma conv_pos_of {f g : ℕ → ℕ} {n k : ℕ} (hk : k ≤ n)
    (hf : 0 < f k) (hg : 0 < g (n-k)) : 0 < conv f g n := by
  exact (Nat.mul_pos hf hg).trans_le
    (single_le_sum (f := fun j => f j * g (n-j)) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_of_le hk)))

lemma runs_pos {n : ℕ} (ha : 0 < a (n+1)) : 0 < runs n := by
  rw [a_eq,conv_left (show P 0 = 0 by decide),conv] at ha
  have hex : ∃ k, k ≤ n ∧ 0 < P (k+1) ∧ 0 < S (n-k) := by
    by_contra! h
    have hz : ∑ k ∈ range (n+1), shift P k * S (n-k) = 0 := by
      apply sum_eq_zero
      intro k hk
      rw [mem_range] at hk
      by_cases hp : 0 < P (k+1)
      · rw [Nat.eq_zero_of_le_zero (h k (by omega) hp), mul_zero]
      · rw [shift, Nat.eq_zero_of_le_zero (not_lt.mp hp), zero_mul]
    omega
  let k := Nat.find hex
  obtain ⟨hk,hp,hs⟩ := Nat.find_spec hex
  change k ≤ n at hk
  change 0 < P (k+1) at hp
  change 0 < S (n-k) at hs
  unfold runs
  by_cases h0 : P k = 0
  · have : 0 < leftAt P k := by unfold leftAt; omega
    have := conv_pos_of hk this hs
    omega
  · have hk0 : k ≠ 0 := by intro h; rw [h] at h0; exact h0 (by decide)
    have hn : S (n-k+1) = 0 := by
      by_contra hc
      apply Nat.find_min hex (show k-1 < k by omega)
      rw [Nat.sub_add_cancel (by omega),show n-(k-1) = n-k+1 by omega]
      exact ⟨by omega,by omega,by omega⟩
    have h1 : 0 < interiorAt P k := by unfold interiorAt; omega
    have h2 : 0 < rightAt S (n-k) := by unfold rightAt; omega
    have := conv_pos_of hk h1 h2
    omega

theorem failure_at_end {n : ℕ} (h : 2 ≤ a n) (hf : a (n+1) < 2) :
    0 < together n ∨ 0 < together (n+1) := by
  have hc := curvature n
  have hr := runs_step n
  change runs (n+1) + together (n+1) = runs n + starts n at hr
  have ha := runs_count (n+1)
  change a (n+2) = runs (n+1) + joins (n+1) at ha
  by_contra! hneg
  have hpos : 0 < a (n+1) := by omega
  have := runs_pos hpos
  omega

theorem propagate_end {b : ℕ} (base : 2 ≤ a b)
    (h : ∀ n ≥ b, 0 < together n ∨ 0 < together (n+1) → 2 ≤ a (n+1)) :
    ∀ n ≥ b, 2 ≤ a n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ n hn ih =>
    by_contra! hf
    exact hf.not_ge (h n hn (failure_at_end ih hf))

lemma right_pair {n : ℕ} (h : 0 < together n) :
    ∃ k m : ℕ, k+m=n ∧ 0 < k ∧ 0 < m ∧
      (intervalCount k).Prime ∧ ¬ (intervalCount (k+1)).Prime ∧
      IsSquare (intervalCount m) ∧ ¬ IsSquare (intervalCount (m+1)) := by
  have he : ∃ k ∈ range (n+1), 0 < rightAt P k ∧ 0 < rightAt S (n-k) := by
    by_contra! hf
    have hz : together n = 0 := by
      unfold together conv
      apply sum_eq_zero
      intro k hk
      rcases Nat.eq_zero_or_pos (rightAt P k) with h0|h0
      · exact mul_eq_zero_of_left h0 _
      · exact mul_eq_zero_of_right _ (Nat.eq_zero_of_le_zero (hf k hk h0))
    omega
  obtain ⟨k,hk,hp,hs⟩ := he
  rw [mem_range] at hk
  have hk' : 0 < k := by
    by_contra! hc
    rw [show k=0 by omega] at hp
    exact (by decide : ¬ 0 < rightAt P 0) hp
  refine ⟨k,n-k,by omega,hk',?_⟩
  unfold rightAt P at hp
  unfold rightAt S at hs
  split_ifs at hp hs <;> simp_all

def edgePrime (k : ℕ) : Prop :=
  ((k+1).Prime ∧ ¬ (2*k+1).Prime) ∨ (¬ (k+1).Prime ∧ (2*k+1).Prime)

lemma changes {k : ℕ} (hk : 0 < k) (h : intervalCount k ≠ intervalCount (k+1)) :
    edgePrime k := by
  have he := step k
  rw [if_neg hk.ne'] at he
  unfold edgePrime
  unfold inc at he
  split_ifs at he <;> first | omega | tauto

def edgePair (k m : ℕ) : Prop :=
  0 < k ∧ 0 < m ∧ edgePrime k ∧ edgePrime m ∧
  (intervalCount k).Prime ∧ ¬ (intervalCount (k+1)).Prime ∧
  IsSquare (intervalCount m) ∧ ¬ IsSquare (intervalCount (m+1))

theorem edge_of_together {n : ℕ} (h : 0 < together n) :
    ∃ k m, k+m = n ∧ edgePair k m := by
  obtain ⟨k,m,he,hk,hm,hp,hnp,hs,hns⟩ := right_pair h
  exact ⟨k,m,he,hk,hm,changes hk (fun h => hnp (h ▸ hp)),
    changes hm (fun h => hns (h ▸ hs)),hp,hnp,hs,hns⟩

theorem reduce_to_edges {b : ℕ} (h0 : 2 ≤ a b)
    (h : ∀ k m, edgePair k m → b < k+m → 2 ≤ a (k+m))
    (h' : ∀ k m, edgePair k m → b ≤ k+m → 2 ≤ a (k+m+1)) :
    ∀ n ≥ b, 2 ≤ a n := by
  apply propagate_end h0
  rintro n hn (h₁|h₂)
  · obtain ⟨k,m,he,he'⟩ := edge_of_together h₁
    rw [← he]
    exact h' k m he' (by omega)
  · obtain ⟨k,m,he,he'⟩ := edge_of_together h₂
    rw [← he]
    exact h k m he' (by omega)

lemma two_run_starts {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hne : i ≠ j)
    (hpi : (intervalCount (i+1)).Prime) (hpj : (intervalCount (j+1)).Prime)
    (hsi : rightAt S (n-i) = 1) (hsj : rightAt S (n-j) = 1) :
    2 ≤ runs n := by
  have aux : conv (shift P) (rightAt S) n ≤ runs n := by
    rw [runs,shift_left,split_right (leftAt P) S]
    omega
  apply le_trans _ aux
  let f := fun k => shift P k * rightAt S (n-k)
  have sub : ({i,j} : Finset ℕ) ⊆ range (n+1) := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rw [mem_range]
    omega
  have hle := sum_le_sum_of_subset_of_nonneg (f := f) sub (fun _ _ _ => Nat.zero_le _)
  apply le_trans _ hle
  rw [sum_pair hne]
  simp [f,shift,P,hpi,hpj,hsi,hsj]

lemma preserve_runs {b : ℕ} (h0 : 2 ≤ runs b)
    (h : ∀ n ≥ b, starts n < ends n → 2 ≤ runs n → runs n ≤ 2 * ends n →
       ends n + 2 ≤ runs n + starts n) :
    ∀ n ≥ b, 2 ≤ runs n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h0
  | succ n hn ih =>
    have := runs_step n
    by_contra! hlt
    have := h n hn (by omega) ih (by omega)
    omega

theorem reduced_loss {b : ℕ} (h0 : 2 ≤ runs b)
    (loss : ∀ n ≥ b, starts n < ends n → 2 ≤ runs n → runs n ≤ 2 * ends n →
      ends n + 2 ≤ runs n + starts n) : ∀ n > b, 2 ≤ a n := by
  rintro (_|n) hn
  · omega
  · rw [runs_count]
    exact Nat.le_add_right_of_le (preserve_runs h0 loss n (by omega))

lemma ends_le (n : ℕ) : ends n ≤ runs n := by
  have h := split_left P (rightAt S) (n+1)
  rw [conv_left (show P 0 = 0 by decide), shift_left] at h
  rw [ends,runs,split_right (leftAt P) S]
  omega

lemma starts_le (n : ℕ) : starts n ≤ runs (n+1) := by
  have := runs_step n
  have := ends_le n
  omega

/-- Starts of prime runs with at least two indices. -/
def firstLong (k : ℕ) := min (leftAt P (k-1)) (interiorAt P k)

/-- Runs at sum n+1 which start in their P-coordinate and reach sum n+2. -/
def persistent (n : ℕ) :=
  conv (leftAt P) (interiorAt S) n + conv firstLong (rightAt S) (n+1)

lemma overlap (n : ℕ) :
    runs n = ends n + conv (leftAt P) (interiorAt S) n +
      conv (interiorAt P) (rightAt S) (n+1) := by
  have h := split_left P (rightAt S) (n+1)
  rw [conv_left (show P 0 = 0 by decide), shift_left] at h
  rw [ends,runs,split_right (leftAt P) S]
  omega

lemma persistent_le (n : ℕ) : persistent n + ends n ≤ runs n := by
  have h : conv firstLong (rightAt S) (n+1) ≤
      conv (interiorAt P) (rightAt S) (n+1) :=
    sum_le_sum (fun k _ => Nat.mul_le_mul_right _ (min_le_right _ _))
  rw [persistent, overlap]
  omega

lemma transfer (n : ℕ) (h : 2 ≤ persistent n + starts n) : 2 ≤ a (n+2) := by
  have := persistent_le n
  have := runs_step n
  rw [runs_count (n+1)]
  omega

set_option maxRecDepth 10000 in
lemma million_base_aux (hi : (intervalCount 999865).Prime) (hj : (intervalCount 999860).Prime) :
    2 ≤ runs 999999 := by
  apply two_run_starts (i := 999864) (j := 999859) (by decide) (by decide) (by decide) hi hj
  · decide +kernel
  · decide +kernel

lemma million_base : 2 ≤ runs 999999 :=
  million_base_aux (Packed.basePrime Packed.huge.2.1) (Packed.basePrime Packed.huge.2.2)

theorem million_loss (h : ∀ n ≥ 999999, starts n < ends n → 2 ≤ runs n →
    runs n ≤ 2 * ends n → ends n + 2 ≤ runs n + starts n) :
    (∀ n : ℕ, 4 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([5, 6, 20] : List ℕ))) :=
  reduce_million (fun n hn => reduced_loss million_base h n (by omega))

end A239430

open OMA.S_oeis_a239430
namespace A239430.Record
open Finset Filter

def fresh (x : ℕ) : Prop := ∀ t < x, intervalCount t < intervalCount x

instance (x : ℕ) : Decidable (fresh x) := by unfold fresh; infer_instance

open Nat
lemma growth24 {s : ℕ} (hs : 256 ≤ s) : (s+1)^24 ≤ 2^s := by
  induction s,hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 64^24 by decide)
    calc
      64^24 * (s+1+1)^24 = (64*(s+1+1))^24 := (mul_pow _ _ _).symm
      _ ≤ (65*(s+1))^24 := by exact Nat.pow_le_pow_left (by omega) 24
      _ = 65^24 * (s+1)^24 := mul_pow _ _ _
      _ ≤ (64^24*2) * 2^s := Nat.mul_le_mul (by decide) ih
      _ = 64^24 * 2^(s+1) := by ring

lemma central_on_primes (n : ℕ) :
    n.centralBinom = ∏ p ∈ (2*n).primesLE, p ^ n.centralBinom.factorization p := by
  rw [Nat.primesLE_eq_filter_range]
  apply n.prod_pow_factorization_centralBinom.symm.trans
  symm
  apply prod_filter_of_ne
  intro p _ h
  by_contra hp
  rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom hp,pow_zero] at h
  exact h rfl

lemma factor_bound {n p : ℕ} (hn : 2 < n) (hp : p ∈ (2*n).primesLE) :
    p ^ n.centralBinom.factorization p ≤
      (if p ≤ sqrt (2*n) then 2*n else 1) * (if p ≤ 2*n/3 then p else 1) *
      (if n < p then 2*n else 1) := by
  obtain ⟨h,ppr⟩ := Nat.mem_primesLE.mp hp
  have hpos := ppr.pos
  have h2 : 0 < 2*n := by omega
  have hp2 : p ^ n.centralBinom.factorization p ≤ 2*n :=
    Nat.pow_factorization_choose_le h2
  by_cases h1 : p ≤ sqrt (2*n)
  · rw [if_pos h1]
    split_ifs <;> first | omega | nlinarith
  rw [if_neg h1,one_mul]
  by_cases h3 : n < p
  · rwa [if_pos h3, if_neg (by omega : ¬p ≤ 2*n/3),one_mul]
  rw [if_neg h3,mul_one]
  split
  · exact (pow_right_mono₀ ppr.one_lt.le
      (Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp h1)))).trans (pow_one p).le
  · rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn (by omega) (by omega),
      pow_zero]

lemma central_upper {n : ℕ} (hn : 2 < n) :
    n.centralBinom ≤ (2*n)^(sqrt (2*n) + intervalCount n) * 4^(2*n/3) := by
  have hsmall : ((2*n).primesLE.filter (fun p => p ≤ sqrt (2*n))).card ≤ sqrt (2*n) := by
    apply le_trans _ (show (Icc 1 (sqrt (2*n))).card ≤ sqrt (2*n) by simp)
    apply card_le_card
    intro p hp
    obtain ⟨hp1,hp2⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp1).2.pos,hp2⟩
  have hmid : (2*n).primesLE.filter (fun p => p ≤ 2*n/3) = (2*n/3).primesLE := by
    ext p
    simp only [mem_filter,Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (by omega),h.2⟩,h.1⟩⟩
  have hbig : (2*n).primesLE.filter (fun p => n < p) = (2*n).primesLE \ n.primesLE := by
    ext p
    simp only [Finset.mem_sdiff,mem_filter,Nat.mem_primesLE]
    constructor
    · rintro ⟨h,hh⟩
      exact ⟨h,fun hp => hh.not_ge hp.1⟩
    · rintro ⟨h,hh⟩
      exact ⟨h,lt_of_not_ge (fun hp => hh ⟨hp,h.2⟩)⟩
  rw [central_on_primes]
  apply (prod_le_prod' (fun p hp => factor_bound hn hp)).trans
  rw [prod_mul_distrib,prod_mul_distrib,← prod_filter,← prod_filter,← prod_filter,
    hmid,hbig,prod_const,prod_const,card_sdiff_of_subset (Nat.primesLE_mono (by omega)),
    Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting,
    pow_add, mul_right_comm]
  apply Nat.mul_le_mul
  · apply Nat.mul_le_mul_right
    exact pow_right_mono₀ (by omega) hsmall
  · exact primorial_le_four_pow _

theorem explicit_lower {n : ℕ} (hn : 32768 ≤ n) :
    2 * sqrt (2*n) < intervalCount n := by
  let s := sqrt (2*n)
  have hlo : 256 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hbase : (2*n)^12 ≤ 2^s := calc
    _ ≤ ((s+1)^2)^12 := Nat.pow_le_pow_left (Nat.lt_succ_sqrt' _).le _
    _ = (s+1)^24 := by rw [← pow_mul]
    _ ≤ _ := growth24 hlo
  by_contra! hb
  change intervalCount n ≤ 2*s at hb
  have hsub : (n * (2*n)^(s + intervalCount n))^3 ≤ 4^n := calc
    _ ≤ ((2*n)*(2*n)^(s + intervalCount n))^3 := by gcongr; omega
    _ = (2*n)^((s+intervalCount n+1)*3) := by rw [mul_comm (2*n),← pow_succ,← pow_mul]
    _ ≤ (2*n)^(12*s) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = ((2*n)^12)^s := pow_mul _ _ _
    _ ≤ (2^s)^s := Nat.pow_le_pow_left hbase _
    _ = 2^(s*s) := (pow_mul _ _ _).symm
    _ ≤ 2^(2*n) := Nat.pow_le_pow_right (by decide) (Nat.sqrt_le _)
    _ = 4^n := by rw [pow_mul]; rfl
  have hc := (Nat.four_pow_lt_mul_centralBinom n (by omega)).trans_le
    (Nat.mul_le_mul_left n (central_upper (by omega : 2 < n)))
  rw [← mul_assoc] at hc
  have ht := Nat.pow_lt_pow_left hc (show 3 ≠ 0 by decide)
  rw [mul_pow,← pow_mul,← pow_mul] at ht
  apply ht.not_ge
  apply (Nat.mul_le_mul_right _ hsub).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

open A239430.Packed
lemma first_step {x : ℕ} (hx : 1 < x) (hf : fresh x) :
    (2*x-1).Prime ∧ ¬x.Prime := by
  obtain _|x := x
  · omega
  have h1 := step x
  have h2 := hf x (by omega)
  rw [if_neg (by omega : x ≠ 0)] at h1
  rw [show 2*(x+1)-1=2*x+1 by omega]
  unfold inc at h1
  split_ifs at h1 <;> first | omega | exact ⟨by assumption,by assumption⟩

def both (n : ℕ) := (Ico 1 n).filter fun k =>
  (intervalCount k).Prime ∧ IsSquare (intervalCount (n-k)) ∧ fresh k ∧ fresh (n-k)

lemma ge_level (v : ℕ) : ∃ i, v ≤ intervalCount i := by
  let i := 32768 + v*v
  have hl : v ≤ (2*i).sqrt := Nat.le_sqrt.mpr (by unfold i; omega)
  have hu := explicit_lower (by unfold i; omega : 32768 ≤ i)
  exact ⟨i,by omega⟩

def visit (v : ℕ) := Nat.find (ge_level v)

lemma visit_le {v i : ℕ} (h : v ≤ intervalCount i) : visit v ≤ i :=
  Nat.find_min' (ge_level v) h

lemma visit_spec (v : ℕ) : intervalCount (visit v) = v ∧ fresh (visit v) := by
  have h : v ≤ intervalCount (visit v) := Nat.find_spec (ge_level v)
  have h' : ∀ i < visit v, intervalCount i < v :=
    fun _ hi => lt_of_not_ge (Nat.find_min (ge_level v) hi)
  refine ⟨?_,fun i hi => (h' i hi).trans_le h⟩
  by_cases hz : visit v = 0
  · rw [hz,show intervalCount 0 = 0 by decide] at h ⊢
    omega
  have hi := h' (visit v-1) (by omega)
  have hs := step_bounds (visit v-1)
  rw [Nat.sub_add_cancel (by omega)] at hs
  omega

lemma visit_space {u v : ℕ} (h : u ≤ v) :
    visit u + (v-u) ≤ visit v := by
  have hi := visit_le (h.trans (visit_spec v).1.ge)
  have hb := (lipschitz hi).1
  rw [(visit_spec v).1,(visit_spec u).1] at hb
  omega

def rs (j : ℕ) := visit (j*j)

lemma rs_space (j : ℕ) : rs j + (2*j+1) ≤ rs (j+1) := by
  have h := visit_space (Nat.mul_le_mul (Nat.le_succ j) (Nat.le_succ j))
  rwa [show (j+1)*(j+1)-j*j=2*j+1 from Nat.sub_eq_of_eq_add (by ring)] at h

lemma rs_mono : StrictMono rs := strictMono_nat_of_lt_succ fun j => by
  have := rs_space j
  omega

lemma rs_level (j : ℕ) : intervalCount (rs j) = j*j := (visit_spec _).1

lemma rs_pos {j : ℕ} (hj : 0 < j) : 0 < rs j :=
  (Nat.zero_le _).trans_lt (rs_mono hj)

/-- One partner per square level reached by index n/2. -/
def probes (n : ℕ) := Ioc 0 (intervalCount (n/2)).sqrt
def hits (n : ℕ) := (probes n).filter fun j => (intervalCount (n-rs j)).Prime

lemma probe_range {n j : ℕ} (hj : j ∈ probes n) : 0 < rs j ∧ rs j ≤ n/2 := by
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hj
  exact ⟨rs_pos h1,visit_le (Nat.le_sqrt.mp h2)⟩

theorem hits_le (n : ℕ) : (hits n).card ≤ a n := by
  apply card_le_card_of_injOn (fun j => n-rs j)
  · intro j hj
    obtain ⟨h,hp⟩ := mem_filter.mp hj
    have := probe_range h
    dsimp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hp,⟨j,by
      rw [show n-(n-rs j)=rs j by omega,rs_level]⟩⟩
  · intro i hi j hj he
    dsimp at he
    have := probe_range (mem_filter.mp hi).1
    have := probe_range (mem_filter.mp hj).1
    exact rs_mono.injective (by omega)

def passes (x d : ℕ) : Prop := ∀ p ≤ d, 2 ≤ p → p ∣ x → x ≤ p

instance (x d : ℕ) : Decidable (passes x d) := by unfold passes; infer_instance

def stage (n d : ℕ) := (probes n).filter fun j => passes (intervalCount (n-rs j)) d

lemma pass_start (n : ℕ) : stage n 1 = probes n := by
  apply filter_true_of_mem
  intro j _ p hp hp'
  omega

lemma probe_count (n : ℕ) : (probes n).card = (intervalCount (n/2)).sqrt := by
  simp [probes]

lemma start_count {n : ℕ} (hn : 1000000 < n) : 30 ≤ (stage n 1).card := by
  rw [pass_start,probe_count,Nat.le_sqrt]
  have h1 := explicit_lower (by omega : 32768 ≤ n/2)
  have h2 : 450 ≤ (2*(n/2)).sqrt := Nat.le_sqrt.mpr (by omega)
  omega

lemma interval_upper {t k : ℕ} (h : 2^t ≤ k) : t * intervalCount k ≤ 2*k := by
  let D := (2*k).primesLE \ k.primesLE
  have card : D.card = intervalCount k := by
    rw [card_sdiff_of_subset (Nat.primesLE_mono (by omega)),Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting]
    rfl
  have hg (p : ℕ) (hp : p ∈ D) : p.Prime ∧ k < p ∧ p ≤ 2*k := by
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨h1,h3⟩ := Nat.mem_primesLE.mp h1
    exact ⟨h3,lt_of_not_ge (fun h4 => h2 (Nat.mem_primesLE.mpr ⟨h4,h3⟩)),h1⟩
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [← card,pow_mul,pow_mul,← prod_const]
  calc
    _ ≤ ∏ p ∈ D, p := prod_le_prod' fun p hp => h.trans (hg p hp).2.1.le
    _ ≤ k.centralBinom := by
      apply Nat.le_of_dvd (Nat.centralBinom_pos k)
      change _ ∣ (2*k).choose k
      rw [two_mul]
      apply prod_primes_dvd _ (fun p hp => (hg p hp).1.prime)
      intro p hp
      obtain ⟨hpr,h1,h2⟩ := hg p hp
      exact hpr.dvd_choose_add h1 h1 (by omega)
    _ ≤ (2^2)^k := Nat.centralBinom_le_four_pow _

lemma value_bounds {n j : ℕ} (hn : 1000000 < n) (hj : j ∈ probes n) :
    2 ≤ intervalCount (n-rs j) ∧ 9 * intervalCount (n-rs j) ≤ n := by
  have h1 := probe_range hj
  have h2 := explicit_lower (by omega : 32768 ≤ n-rs j)
  have h3 : 1 ≤ (2*(n-rs j)).sqrt := Nat.le_sqrt.mpr (by omega)
  have h4 := interval_upper (by omega : 2^18 ≤ n-rs j)
  omega

lemma passes_iff {x d : ℕ} (hx : 2 ≤ x) :
    passes x d ↔ x.Prime ∨ d < x.minFac := by
  constructor
  · intro h
    by_cases he : d < x.minFac
    · exact .inr he
    have hp := Nat.minFac_prime (show x ≠ 1 by omega)
    have hl := h _ (le_of_not_gt he) hp.two_le (Nat.minFac_dvd x)
    have hle := Nat.minFac_le (show 0 < x by omega)
    exact .inl ((show x.minFac=x by omega) ▸ hp)
  · rintro (h|h) p hpd hp hd
    · exact le_of_eq ((Nat.dvd_prime h).mp hd |>.resolve_left (by omega)).symm
    · have := Nat.minFac_le_of_dvd hp hd
      omega

lemma stage_sharp {n d : ℕ} (hn : 1000000 < n) (hd : n ≤ 9*(d*d)) :
    stage n d = hits n := by
  ext j
  simp only [stage,hits,mem_filter]
  by_cases hj : j ∈ probes n
  · obtain ⟨h1,h2⟩ := value_bounds hn hj
    simp only [hj,true_and,passes_iff h1]
    apply or_iff_left_iff_imp.mpr
    intro hh
    by_contra hnp
    have := Nat.minFac_sq_le_self (by omega) hnp
    nlinarith
  · simp [hj]

def removed (n d : ℕ) := (probes n).filter fun j =>
  ¬ (intervalCount (n-rs j)).Prime ∧ (intervalCount (n-rs j)).minFac ∈ Ioc d (2*d)

lemma decomposition {n : ℕ} (hn : 1000000 < n) (d : ℕ) :
    (stage n d).card = (stage n (2*d)).card + (removed n d).card := by
  have h1 : stage n (2*d) ⊆ stage n d := by
    intro j hj
    obtain ⟨hj,hp⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj,fun p h => hp p (by omega)⟩
  have h2 : removed n d = stage n d \ stage n (2*d) := by
    ext j
    simp only [removed,stage,Finset.mem_sdiff,mem_filter,mem_Ioc]
    by_cases hj : j ∈ probes n
    · simp only [hj,true_and,passes_iff (value_bounds hn hj).1,not_or,not_lt]
      tauto
    · simp [hj]
  rw [h2,card_sdiff_of_subset h1]
  have := card_le_card h1
  omega

def Quarter (n : ℕ) : Prop :=
  ∀ b : ℕ, 9*(2^b*2^b) < n →
    (removed n (2^b)).card + 3 ≤ 3 * (stage n (2^(b+1))).card

lemma retain_quarter {n : ℕ} (hn : 1000000 < n) (h : Quarter n) (b : ℕ) :
    2 ≤ (stage n (2^b)).card := by
  induction b with
  | zero =>
    rw [pow_zero]
    have := start_count hn
    omega
  | succ b ih =>
    rcases lt_or_ge (9*(2^b*2^b)) n with hlt|hle
    · have h1 := h b hlt
      have h2 := decomposition hn (2^b)
      rw [pow_succ' 2 b] at h1 ⊢
      omega
    · have h2 : n ≤ 9*(2^(b+1)*2^(b+1)) := by rw [pow_succ]; nlinarith
      rwa [stage_sharp hn h2, ← stage_sharp hn hle]

theorem two_of_quarter {n : ℕ} (hn : 1000000 < n) (h : Quarter n) : 2 ≤ a n := by
  have hh := retain_quarter hn h n
  have hg : n ≤ (2^n)*(2^n) :=
    Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (by positivity))
  rw [stage_sharp hn (show n ≤ 9*(2^n*2^n) by omega)] at hh
  exact hh.trans (hits_le n)

theorem band_loss {n : ℕ} (hn : 1000000 < n) (h : a n < 2) :
    ∃ b : ℕ, 9*(2^b*2^b) < n ∧
      3 * (stage n (2^(b+1))).card < (removed n (2^b)).card + 3 := by
  have : ¬Quarter n := fun hq => h.not_ge (two_of_quarter hn hq)
  unfold Quarter at this
  push Not at this
  exact this

def before (n : ℕ) := a n - together n
def after (n : ℕ) := a (n+2) - starts n

lemma together_le (n : ℕ) : together n ≤ a n := by
  rw [a_eq,together]
  apply sum_le_sum
  intro i _
  exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)

lemma split_counts (n : ℕ) :
    before n + after n + mixed n = 2*a (n+1) := by
  have he := together_le n
  have hs := starts_le n
  have hc := curvature n
  have hr := runs_count (n+1)
  change a (n+2) = _ at hr
  unfold before after
  omega

lemma no_join {n : ℕ} (hf : a (n+1) < 2) : joins n = 0 := by
  have h := runs_count n
  by_contra hc
  have := runs_pos (by omega : 0 < a (n+1))
  omega

theorem first_shape {n : ℕ} (hp : 2 ≤ a n) (hf : a (n+1) < 2) :
    joins n = 0 ∧
    ((a (n+1) = 0 ∧ a n = together n ∧ a (n+2) = starts n ∧ mixed n = 0) ∨
      (a (n+1) = 1 ∧ before n + after n + mixed n = 2 ∧
        (0 < together n ∨
          (a n = 2 ∧ before n = 2 ∧ mixed n = 0 ∧ a (n+2) = starts n ∧
            together (n+1) = 1)))) := by
  have he := together_le n
  have he' := together_le (n+1)
  have hs := starts_le n
  have hr := runs_count (n+1)
  change a (n+2) = _ at hr
  have h := split_counts n
  have hh := failure_at_end hp hf
  refine ⟨no_join hf,?_⟩
  unfold before after at *
  omega

theorem first_constraints {n : ℕ} (hn : 1000000 ≤ n) (hp : 2 ≤ a n) (hf : a (n+1) < 2) :
    (∃ k m, edgePair k m ∧ (k+m = n ∨ k+m = n+1)) ∧
    (∃ b : ℕ, 9*(2^b*2^b) < n+1 ∧
      3 * (stage (n+1) (2^(b+1))).card < (removed (n+1) (2^b)).card + 3) ∧
    before n + after n + mixed n ≤ 2 ∧ persistent (n-1) + starts (n-1) ≤ 1 := by
  have h1 := split_counts n
  have h2 : persistent (n-1) + starts (n-1) ≤ 1 := by
    by_contra! h
    have he := transfer (n-1) h
    rw [show n-1+2=n+1 by omega] at he
    omega
  refine ⟨?_,band_loss (by omega) hf,by omega,h2⟩
  rcases failure_at_end hp hf with h|h
  · obtain ⟨k,m,he,hp⟩ := edge_of_together h
    exact ⟨k,m,hp,Or.inl he⟩
  · obtain ⟨k,m,he,hp⟩ := edge_of_together h
    exact ⟨k,m,hp,Or.inr he⟩

/-- A family of candidate indices whose interval counts are pairwise coprime. -/
def Sample (n X : ℕ) (K : Finset ℕ) : Prop :=
  (∀ k ∈ K, k ∈ Ico 1 n ∧ IsSquare (intervalCount (n-k)) ∧
      2 ≤ intervalCount k ∧ intervalCount k ≤ X) ∧
  (∀ i ∈ K, ∀ j ∈ K, i ≠ j → (intervalCount i).Coprime (intervalCount j))

def available (K : Finset ℕ) (X : ℕ) :=
  X.sqrt.primesLE.filter fun p => ∃ k ∈ K, p ∣ intervalCount k

lemma small_injective {n X : ℕ} {K : Finset ℕ} (h : Sample n X K) :
    (K.filter fun k => ¬ (intervalCount k).Prime).card ≤ (available K X).card := by
  apply card_le_card_of_injOn (fun k => (intervalCount k).minFac)
  · intro k hk
    obtain ⟨hk,hn⟩ := mem_filter.mp hk
    obtain ⟨_,_,hl,hu⟩ := h.1 k hk
    have hm := Nat.minFac_sq_le_self (by omega) hn
    rw [sq] at hm
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨Nat.le_sqrt.mpr (hm.trans hu),Nat.minFac_prime (by omega)⟩,
      k,hk,Nat.minFac_dvd _⟩
  · intro i hi j hj he
    have h1 := (mem_filter.mp hi).1
    have h2 := (mem_filter.mp hj).1
    have hl := (h.1 i h1).2.2.1
    dsimp at he
    by_contra hn
    have hg : (intervalCount i).minFac ∣ (intervalCount i).gcd (intervalCount j) :=
      Nat.dvd_gcd (Nat.minFac_dvd _) (by rw [he]; exact Nat.minFac_dvd _)
    rw [(h.2 i h1 j h2 hn).gcd_eq_one] at hg
    exact (Nat.minFac_prime (by omega : intervalCount i ≠ 1)).ne_one (Nat.eq_one_of_dvd_one hg)

theorem packing {n X : ℕ} {K : Finset ℕ} (h : Sample n X K) :
    K.card ≤ (available K X).card + a n := by
  have hp : (K.filter fun k => (intervalCount k).Prime).card ≤ a n := by
    apply card_le_card
    intro k hk
    obtain ⟨hk,hp⟩ := mem_filter.mp hk
    obtain ⟨hi,hs,_⟩ := h.1 k hk
    exact mem_filter.mpr ⟨hi,hp,hs⟩
  have := small_injective h
  have := card_filter_add_card_filter_not (s:=K) (fun k => (intervalCount k).Prime)
  omega

theorem packing_bound {n X : ℕ} {K : Finset ℕ} (h : Sample n X K) :
    K.card ≤ Nat.primeCounting X.sqrt + a n := by
  apply (packing h).trans
  rw [← Nat.primesLE_card_eq_primeCounting]
  exact Nat.add_le_add_right (card_le_card (filter_subset _ _)) _

theorem packing_rough {n X B : ℕ} {K : Finset ℕ} (h : Sample n X K)
    (hr : ∀ k ∈ K, B < (intervalCount k).minFac) :
    K.card ≤ (Nat.primeCounting X.sqrt - Nat.primeCounting B) + a n := by
  have h1 : available K X ⊆ X.sqrt.primesLE \ B.primesLE := by
    intro p hp
    obtain ⟨hp,k,hk,hf⟩ := mem_filter.mp hp
    have := (hr k hk).trans_le (Nat.minFac_le_of_dvd (Nat.mem_primesLE.mp hp).2.two_le hf)
    exact Finset.mem_sdiff.mpr ⟨hp,fun h => this.not_ge (Nat.mem_primesLE.mp h).1⟩
  apply (packing h).trans
  apply Nat.add_le_add_right
  apply (card_le_card h1).trans
  rw [← Nat.primesLE_card_eq_primeCounting,← Nat.primesLE_card_eq_primeCounting]
  rcases le_total B X.sqrt with h|h
  · exact (card_sdiff_of_subset (Nat.primesLE_mono h)).le
  · rw [sdiff_eq_empty_iff_subset.mpr (Nat.primesLE_mono h)]
    simp

def blocked (k : ℕ) : Prop :=
  2 < k ∧ (2*k-1).Prime ∧ ((2*k+1).Prime ∨ (k+1).Prime)

instance (k : ℕ) : Decidable (blocked k) := by unfold blocked; infer_instance

lemma blocked_of_change {k : ℕ} (hk : 0 < k) (hr : fresh k)
    (h : intervalCount (k+1) ≠ intervalCount k) : blocked k := by
  have h2 : 2 < k := by
    by_contra! hx
    interval_cases k <;> exact (h (by decide)).elim
  refine ⟨h2, (first_step (by omega) hr).1,?_⟩
  exact (changes hk (Ne.symm h)).elim (fun h => .inr h.1) (fun h => .inl h.2)

lemma blocked_residue {k : ℕ} (h : blocked k) : k%6 = 0 ∨ k%6 = 3 ∨ k%6 = 4 := by
  have aux (n : ℕ) (hn : 3 < n) (hp : n.Prime) : n%3 ≠ 0 := by
    intro he
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he)
    omega
  obtain ⟨hk,h1,h2⟩ := h
  have := aux _ (by omega) h1
  rcases h2 with h2|h2
  · have := aux _ (by omega) h2
    have hk6 : k%6 < 6 := Nat.mod_lt k (by decide)
    interval_cases hv : k%6 <;> omega
  · have := h2.eq_two_or_odd
    omega

def stopped (s : ℕ) := (both s).filter fun k => blocked k ∧ blocked (s-k)

lemma no_stopped {s : ℕ} (hs : s%6 = 5) : stopped s = ∅ := by
  apply eq_empty_of_forall_notMem
  intro k hk
  obtain ⟨hi,h1,h2⟩ := mem_filter.mp hk
  have := mem_Ico.mp (mem_filter.mp hi).1
  have := blocked_residue h1
  have := blocked_residue h2
  omega

def send (k : ℕ) := if intervalCount (k+1) = intervalCount k then k+1 else k

lemma send_inj {i j : ℕ} (hi : fresh i) (hj : fresh j) (he : send i = send j) : i = j := by
  unfold send at he
  split_ifs at he
  · omega
  · have h : i < j := by omega
    have := hj i h
    rw [← he] at this
    omega
  · have h : j < i := by omega
    have := hi j h
    rw [he] at this
    omega
  · exact he

theorem send_bound (s : ℕ) : (both s).card ≤ a (s+1) + (stopped s).card := by
  have h : (both s \ stopped s).card ≤ a (s+1) := by
    apply card_le_card_of_injOn send
    · intro k hk
      obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hk
      have hn' : ¬(blocked k ∧ blocked (s-k)) := fun h => hn (mem_filter.mpr ⟨hi,h⟩)
      obtain ⟨hi,hp,hs,h1,h2⟩ := mem_filter.mp hi
      rw [mem_Ico] at hi
      unfold send
      split
      · rename_i he
        refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by rwa [he],?_⟩
        rwa [Nat.add_sub_add_right]
      · rename_i he
        have hm : intervalCount (s-k+1) = intervalCount (s-k) := by
          by_contra h
          exact hn' ⟨blocked_of_change hi.1 h1 he,blocked_of_change (by omega) h2 h⟩
        refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hp,?_⟩
        rwa [show s+1-k=s-k+1 by omega,hm]
    · intro i hi j hj he
      exact send_inj (mem_filter.mp (Finset.mem_sdiff.mp hi).1).2.2.2.1
        (mem_filter.mp (Finset.mem_sdiff.mp hj).1).2.2.2.1 he
  rw [card_sdiff_of_subset (by exact filter_subset _ _ : stopped s ⊆ both s)] at h
  omega

theorem shift_five {s : ℕ} (hs : s%6 = 5) : (both s).card ≤ a (s+1) := by
  simpa [no_stopped hs] using send_bound s

end A239430.Record

open OMA.S_oeis_a239430
namespace A239430.Record

/-- Each first failure would violate this bound on the two neighboring sums
and the two mixed endpoint counts. -/
def NeighborBound : Prop :=
  ∀ n ≥ 1000000,
    (∀ u, 21 ≤ u → u ≤ n → 2 ≤ a u) →
    (∃ k m, edgePair k m ∧ (k+m = n ∨ k+m = n+1)) →
    (∃ b : ℕ, 9*(2^b*2^b) < n+1 ∧
      3 * (stage (n+1) (2^(b+1))).card < (removed (n+1) (2^b)).card + 3) →
    persistent (n-1) + starts (n-1) ≤ 1 →
    joins n = 0 →
    (∀ X K, Sample (n+1) X K → K.card ≤ (available K X).card + 1) →
    (both n).card ≤ 1 + (stopped n).card →
    3 ≤ before n + after n + mixed n

lemma bound_of_target
    (ht : (∀ n : ℕ, 4 < n → 0 < a n) ∧
      (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([5, 6, 20] : List ℕ)))) :
    NeighborBound := by
  intro n hn _ _ _ _ _ _ _
  have hp := ht.1 (n+1) (by omega)
  have hs := ht.2 (n+1) (by omega)
  simp at hs
  rw [split_counts]
  omega

theorem all_of_bound
    (h0 : ∀ t, 21 ≤ t → t ≤ 1000000 → 2 ≤ a t)
    (h : NeighborBound) : ∀ t, 21 ≤ t → 2 ≤ a t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    by_cases hsmall : t ≤ 1000000
    · exact h0 t ht hsmall
    obtain _|n := t
    · omega
    have hprev : ∀ u, 21 ≤ u → u ≤ n → 2 ≤ a u :=
      fun u hl hu => ih u (by omega) hl
    by_contra! hf
    have hp := hprev n (by omega) le_rfl
    obtain ⟨hedge,hband,hs,hcont⟩ := first_constraints (by omega) hp hf
    have hpack : ∀ X K, Sample (n+1) X K → K.card ≤ (available K X).card + 1 :=
      fun _ _ h => (packing h).trans (Nat.add_le_add_left (show a (n+1) ≤ 1 by omega) _)
    have hrec := send_bound n
    have := h n (by omega) hprev hedge hband hcont (no_join hf) hpack (by omega)
    omega

theorem exact_reduction :
    ((∀ n : ℕ, 4 < n → 0 < a n) ∧
      (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([5, 6, 20] : List ℕ)))) ↔ NeighborBound := by
  refine ⟨bound_of_target, fun h => reduce_million ?_⟩
  intro t ht
  exact all_of_bound (fun _ hl hu => Packed.million hl hu) h t (by omega)

end A239430.Record

open OMA.S_oeis_a239430 A239430 A239430.Record

theorem OMA.solution : type_of% @OMA.S_oeis_a239430.main := by
  apply exact_reduction.mpr
  intro n hn hprev hedge hband hcont hjoin hpack hrec
  obtain ⟨k,m,hkm,hsum⟩ := hedge
  obtain ⟨b,hb,hremoved⟩ := hband
