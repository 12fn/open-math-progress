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

/-- Use a common factorial for all the large primality tests in the finite scan. -/
def cutoff (u : ℕ) := if 450 < u ∧ u < 451 * 451 then 450 else u.sqrt

def isp (u : ℕ) : Bool :=
  (2 ≤ u) && (Nat.gcd u (cutoff u).factorial == 1)

lemma isp_iff (u : ℕ) : isp u = true ↔ u.Prime := by
  simp only [isp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ← Nat.coprime_iff_gcd_eq_one]
  by_cases h : 2 ≤ u
  · have hcut : u.sqrt ≤ cutoff u ∧ cutoff u < u := by
      unfold cutoff
      split
      · rename_i hp
        exact ⟨by have := Nat.sqrt_lt.mpr hp.2; omega, hp.1⟩
      · exact ⟨le_rfl, Nat.sqrt_lt_self h⟩
    rw [and_iff_right h, Nat.coprime_factorial_iff (by omega)]
    constructor
    · intro hl
      by_contra hnp
      have hh : u.minFac ≤ u.sqrt := le_sqrt.mpr
        ((Nat.le_div_iff_mul_le (Nat.minFac_pos u)).mp (Nat.minFac_le_div (by omega) hnp))
      omega
    · intro hp
      rw [hp.minFac_eq]; exact hcut.2
  · simp [h, show ¬ u.Prime from fun hp => h hp.two_le]

def advance (t v : ℕ) :=
  if t = 0 then 1 else v + (isp (2*t+1)).toNat - (isp (t+1)).toNat

lemma isp_inc (n : ℕ) : (isp n).toNat = inc n := by
  unfold inc
  split
  · rename_i h
    rw [(isp_iff n).mpr h]; rfl
  · rename_i h
    rw [Bool.eq_false_iff.mpr (mt (isp_iff n).mp h)]; rfl

lemma advance_correct (t : ℕ) : advance t (intervalCount t) = intervalCount (t+1) := by
  by_cases ht : t = 0
  · subst t; decide
  have h := step t
  rw [if_neg ht] at h
  rw [advance, if_neg ht, isp_inc, isp_inc]
  omega

def primeBits : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | t+1 =>
    let s := primeBits t
    let v := advance t s.1
    (v, if isp v then s.2 ||| (1 <<< (t+1)) else s.2)

lemma primeBits_spec (t : ℕ) : (primeBits t).1 = intervalCount t ∧
    ∀ k, (primeBits t).2.testBit k = true →
      0 < k ∧ k ≤ t ∧ (intervalCount k).Prime := by
  induction t with
  | zero => exact ⟨by decide, by simp [primeBits]⟩
  | succ t ih =>
    simp only [primeBits, ih.1, advance_correct]
    refine ⟨trivial, ?_⟩
    intro k
    split
    · rename_i h
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft]
      rintro (hk | hk)
      · exact (ih.2 k hk).imp_right fun hl => ⟨hl.1.trans t.le_succ, hl.2⟩
      · simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hk
        subst k
        exact ⟨by omega, le_rfl, (isp_iff _).mp h⟩
    · intro hk
      obtain ⟨h1,h2,h3⟩ := ih.2 k hk
      exact ⟨h1, by omega,h3⟩

/-- The state stores F(t), then masks of sums covered at least once and at least twice. -/
def cover (P : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0,0,0)
  | t+1 =>
    let s := cover P t
    let v := advance t s.1
    let row := if v.sqrt * v.sqrt == v then P <<< (t+1) else 0
    (v, s.2.1 ||| row, s.2.2 ||| (s.2.1 &&& row))

def pairAt (n t k : ℕ) : Prop :=
  (0 < k ∧ k < n) ∧ (intervalCount k).Prime ∧ IsSquare (intervalCount (n-k)) ∧ n-k ≤ t

lemma row_spec (p t n : ℕ)
    (h : (if (intervalCount (t+1)).sqrt * (intervalCount (t+1)).sqrt == intervalCount (t+1)
      then (primeBits p).2 <<< (t+1) else 0).testBit n = true) :
    ∃ k, pairAt n (t+1) k ∧ n-k = t+1 := by
  split at h
  · rename_i hs
    simp only [beq_iff_eq] at hs
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hl,_,hp⟩ := (primeBits_spec p).2 _ h.2
    have heq : n - (n - (t+1)) = t+1 := by omega
    refine ⟨n-(t+1), ⟨⟨hl, by omega⟩, hp, ?_, heq.le⟩, heq⟩
    rw [heq]
    exact ⟨_, hs.symm⟩
  · simp at h

lemma two_of_pairs {n t u k l : ℕ} (hk : pairAt n t k) (hl : pairAt n u l) (hne : k ≠ l) :
    2 ≤ a n := by
  exact Finset.one_lt_card.mpr
    ⟨k, mem_filter.mpr ⟨mem_Ico.mpr hk.1, hk.2.1, hk.2.2.1⟩, l,
        mem_filter.mpr ⟨mem_Ico.mpr hl.1, hl.2.1, hl.2.2.1⟩, hne⟩

lemma cover_spec (p t : ℕ) :
    let s := cover (primeBits p).2 t
    s.1 = intervalCount t ∧ (∀ n, s.2.1.testBit n = true → ∃ k, pairAt n t k) ∧
    (∀ n, s.2.2.testBit n = true → 2 ≤ a n) := by
  induction t with
  | zero => exact ⟨by simp [cover, intervalCount], by simp [cover], by simp [cover]⟩
  | succ t ih =>
    simp only [cover, ih.1, advance_correct, Nat.testBit_or, Bool.or_eq_true,
      Nat.testBit_and, Bool.and_eq_true]
    refine ⟨trivial, ?_, ?_⟩
    · rintro n (hold|hnew)
      · obtain ⟨k,hk,hp,hs,ht⟩ := ih.2.1 n hold
        exact ⟨k,hk,hp,hs, ht.trans t.le_succ⟩
      · obtain ⟨k,hk,_⟩ := row_spec p t n hnew
        exact ⟨k,hk⟩
    · rintro n (hold|⟨h1,h2⟩)
      · exact ih.2.2 n hold
      · obtain ⟨k,hk⟩ := ih.2.1 n h1
        obtain ⟨l,hl,he⟩ := row_spec p t n h2
        exact two_of_pairs hk hl (by have := hk.2.2.2; omega)

set_option maxRecDepth 500000 in
set_option maxHeartbeats 100000000 in
theorem prefix_mask :
    ((cover (primeBits 100000).2 11919).2.2 >>> 21) % 2 ^ 99980 = 2 ^ 99980 - 1 ∧
    (primeBits 100000).2.testBit 99952 = true ∧
    (primeBits 100000).2.testBit 99918 = true := by
  decide +kernel

lemma getMask {z n b : ℕ} (hl : 21 ≤ n) (hu : n-21 < b)
    (eq : (z >>> 21) % 2 ^ b = 2 ^ b - 1) : z.testBit n = true := by
  have h := congrArg (fun x : ℕ => x.testBit (n-21)) eq
  change ((z >>> 21) % 2 ^ b).testBit (n-21) = (2 ^ b - 1 : ℕ).testBit (n-21) at h
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.add_sub_of_le hl,
      Nat.testBit_two_pow_sub_one, decide_eq_true (show n-21 < b by omega), Bool.true_and] at h
  exact h

theorem prefix_two {n : ℕ} (hl : 21 ≤ n) (hu : n ≤ 100000) : 2 ≤ a n :=
  (cover_spec 100000 11919).2.2 n (getMask (b := 99980) hl (by omega) prefix_mask.1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma small : ∀ n : Fin 21, (4 < n.val → 0 < a n.val) ∧
    (1 ≤ n.val → (a n.val = 1 ↔ n.val ∈ ([5, 6, 20] : List ℕ))) := by
  decide +kernel

theorem initial_range (n : ℕ) (hn : n ≤ 100000) :
    (4 < n → 0 < a n) ∧ (1 ≤ n → (a n = 1 ↔ n ∈ ([5, 6, 20] : List ℕ))) := by
  by_cases h : n < 21
  · exact small ⟨n,h⟩
  have := prefix_two (by omega : 21 ≤ n) hn
  simp
  omega

theorem reduce_tail (tail : ∀ n, 100000 < n → 2 ≤ a n) :
    (∀ n : ℕ, 4 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([5, 6, 20] : List ℕ))) := by
  constructor
  · intro n hn
    rcases le_or_gt n 100000 with h|h
    · exact (initial_range n h).1 hn
    · exact lt_of_lt_of_le (by decide) (tail n h)
  · intro n hn
    rcases le_or_gt n 100000 with h|h
    · exact (initial_range n h).2 hn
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

set_option maxRecDepth 10000 in
lemma runs_base_aux (hi : (intervalCount 99952).Prime) (hj : (intervalCount 99918).Prime) :
    2 ≤ runs 99999 := by
  apply two_run_starts (i := 99951) (j := 99917) (by decide) (by decide) (by decide) hi hj
  · decide +kernel
  · decide +kernel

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

lemma runs_base : 2 ≤ runs 99999 :=
  runs_base_aux ((primeBits_spec 100000).2 _ prefix_mask.2.1).2.2
    ((primeBits_spec 100000).2 _ prefix_mask.2.2).2.2

theorem reduce_loss (h : ∀ n ≥ 99999, starts n < ends n → 2 ≤ runs n →
    runs n ≤ 2 * ends n → ends n + 2 ≤ runs n + starts n) :
    (∀ n : ℕ, 4 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([5, 6, 20] : List ℕ))) :=
  reduce_tail (fun n hn => reduced_loss runs_base h n (by omega))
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

lemma level {l r v : ℕ} (hlr : l ≤ r) (lo : intervalCount l < v) (hi : v ≤ intervalCount r) :
    ∃ t ∈ Ioc l r, intervalCount t = v := by
  induction r, hlr using Nat.le_induction with
  | base => omega
  | succ r _ ih =>
    by_cases hv : v ≤ intervalCount r
    · obtain ⟨t,ht,he⟩ := ih hv
      exact ⟨t,mem_Ioc.mpr ⟨(mem_Ioc.mp ht).1, (mem_Ioc.mp ht).2.trans r.le_succ⟩,he⟩
    · have := step_bounds r
      exact ⟨r+1,mem_Ioc.mpr ⟨by omega,le_rfl⟩,by omega⟩

lemma pi_bound {x s : ℕ} (hs : 0 < s) (hx : x ≤ 2^s) :
    x ≤ s * (primeCounting x + 2) := by
  by_cases hz : x = 0
  · omega
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.log (x : ℝ) ≤ s * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hx)
  have h2 : Real.log ((x : ℝ)+1) ≤ (s+1 : ℕ) * Real.log 2 := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show x+1 ≤ 2^(s+1) by rw [pow_succ]; omega)
  have h3 := (Chebyshev.psi_ge x).trans (Chebyshev.psi_le_primeCounting_mul_log x)
  have h4 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (primeCounting x))
  have h5 : (1:ℝ) ≤ s := by exact_mod_cast hs
  push_cast at h2
  apply Nat.cast_le (α := ℝ) |>.mp
  apply (mul_le_mul_iff_left₀ hl).mp
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right h5 hl.le]

lemma pi_small (x : ℕ) : primeCounting x ≤ x := by
  rw [← primesLE_card_eq_primeCounting]
  have h : primesLE x ⊆ Ioc 0 x :=
    fun _ hp => mem_Ioc.mpr ⟨(prime_of_mem_primesLE hp).pos, le_of_mem_primesLE hp⟩
  simpa using card_le_card h

lemma pi_strip {t x : ℕ} (hx : 2^t ≤ x) :
    t * (primeCounting x - primeCounting (2^t)) ≤ 2*x := by
  let D := primesLE x \ primesLE (2^t)
  have hcard : D.card = primeCounting x - primeCounting (2^t) := by
    rw [card_sdiff_of_subset (primesLE_mono hx),
      primesLE_card_eq_primeCounting, primesLE_card_eq_primeCounting]
  apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
  rw [← hcard, pow_mul, pow_mul, ← prod_const]
  calc
    _ ≤ ∏ p ∈ D, p := by
      apply prod_le_prod'
      intro p hp
      obtain ⟨hm,hn⟩ := mem_sdiff.mp hp
      by_contra! h
      exact hn (mem_primesLE.mpr ⟨h.le,prime_of_mem_primesLE hm⟩)
    _ ≤ ∏ p ∈ primesLE x, p := by
      apply prod_le_prod_of_subset_of_one_le' sdiff_subset
      exact fun p hp _ => (prime_of_mem_primesLE hp).one_le
    _ ≤ _ := primorial_le_four_pow x

lemma pi_four_pow (t : ℕ) : t * primeCounting (4^t) ≤ 3 * 4^t := by
  have h := pi_strip (t := t) (x := 4^t) (by gcongr; decide)
  have hh := Nat.mul_le_mul (@Nat.lt_two_pow_self t).le (pi_small (2^t))
  rw [← mul_pow] at hh
  rw [Nat.mul_sub] at h
  norm_num at hh
  omega

lemma count_four_pow (t : ℕ) : t * intervalCount (4^t) ≤ 2 * 4^t := by
  have he : 2^(2*t) = 4^t := by rw [pow_mul]; rfl
  have h := pi_strip (t := 2*t) (x := 2*4^t) (by rw [he]; omega)
  rw [he, mul_assoc] at h
  unfold intervalCount
  omega

lemma pi_iterate {N t b : ℕ} (j : ℕ)
    (h : ∀ y, N ≤ y → y < 2^j * N → t * intervalCount y ≤ b) :
    t * primeCounting (2^j * N) ≤ t * primeCounting N + j * b := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hn : N = 0
    · simp [hn]
    have hl : N ≤ 2^j * N := Nat.le_mul_of_pos_left _ (by positivity)
    have hu : 2^j * N < 2^(j+1) * N := by rw [_root_.pow_succ', mul_assoc]; omega
    have hs := h _ hl hu
    have hi := ih (fun y hy hz => h y hy (hz.trans hu))
    unfold intervalCount at hs
    rw [Nat.mul_sub] at hs
    rw [_root_.pow_succ', mul_assoc, Nat.succ_mul j b]
    omega

theorem large_level {t : ℕ} (ht : 32 ≤ t) :
    ∃ y, 4^t ≤ y ∧ y < 256 * 4^t ∧ 8 * 4^t ≤ t * intervalCount y := by
  by_contra! hf
  have h := pi_iterate (N := 4^t) (t := t) (b := 8 * 4^t) 8
    (fun y hy hz => (hf y hy hz).le)
  have hp := pi_four_pow t
  have he : 256 * 4^t = 2^(2*t+8) := by
    rw [pow_add, pow_mul, mul_comm]; rfl
  have hq := pi_bound (by omega : 0 < 2*t+8) he.le
  have hl : t ≤ 4^t := le_trans (@Nat.lt_two_pow_self t).le (by gcongr; decide)
  have hu := Nat.mul_le_mul_right (primeCounting (256 * 4^t)+2) (show 2*t+8 ≤ 3*t by omega)
  rw [mul_assoc, Nat.mul_add t] at hu
  norm_num at h
  omega

lemma all_levels (v : ℕ) : ∃ k, intervalCount k = v := by
  by_cases hv : v = 0
  · exact ⟨0, by subst v; decide⟩
  let t := v+32
  obtain ⟨y,_,_,hy⟩ := large_level (t := t) (by unfold t; omega)
  have ht := @Nat.lt_two_pow_self t
  have hh := Nat.mul_le_mul ht.le ht.le
  rw [← mul_pow] at hh
  norm_num at hh
  have hv' : v ≤ intervalCount y := by
    by_contra! hc
    have hlt := Nat.mul_le_mul_left t (show intervalCount y ≤ t by unfold t; omega)
    omega
  obtain ⟨k,_,he⟩ := level (Nat.zero_le y) (by simp [intervalCount]; omega : intervalCount 0 < v) hv'
  exact ⟨k,he⟩

lemma factorial_gap {r d : ℕ} (hl : 2 ≤ d) (hu : d ≤ r) :
    ¬ (r.factorial * r.factorial + d).Prime ∧
    ¬ IsSquare (r.factorial * r.factorial + d) := by
  have hf := Nat.self_le_factorial r
  constructor
  · have hd := Nat.dvd_factorial (show 0 < d by omega) hu
    exact Nat.not_prime_of_dvd_of_lt (dvd_add (dvd_mul_of_dvd_left hd _) dvd_rfl)
      hl (by nlinarith)
  · rintro ⟨u,he⟩
    rcases le_or_gt u r.factorial with h|h
    · have := Nat.mul_le_mul h h
      omega
    · have := Nat.mul_le_mul (Nat.succ_le_of_lt h) (Nat.succ_le_of_lt h)
      nlinarith

theorem no_short_partners (L : ℕ) :
    ∃ n, L < n ∧ ∀ j ≤ L,
      ¬ (intervalCount (n-j)).Prime ∧ ¬ IsSquare (intervalCount (n-j)) := by
  let r := 2*L+2
  obtain ⟨n,hn⟩ := all_levels (r.factorial * r.factorial + L + 2)
  have h0 := (lipschitz (Nat.zero_le n)).1
  have hz : intervalCount 0 = 0 := by decide
  refine ⟨n, by omega, ?_⟩
  intro j hj
  obtain ⟨hl,hu⟩ := lipschitz (Nat.sub_le n j)
  let d := intervalCount (n-j) - r.factorial * r.factorial
  have hd : intervalCount (n-j) = r.factorial * r.factorial + d := by unfold d; omega
  rw [hd]
  apply factorial_gap (by unfold d; omega)
  change d ≤ 2*L+2
  unfold d
  omega

theorem long_blocks (L : ℕ) :
    ∃ b, L < b ∧ ∀ n ∈ Icc b (b+L), ∀ k m : ℕ,
      k + m = n → (intervalCount k).Prime → IsSquare (intervalCount m) → L < k ∧ L < m := by
  obtain ⟨x,hx,h⟩ := no_short_partners (2*L)
  refine ⟨x-L,by omega,?_⟩
  intro n hn k m hsum hp hs
  rw [mem_Icc] at hn
  constructor
  · by_contra! hk
    have := (h (x-m) (by omega)).2
    rw [show x-(x-m) = m by omega] at this
    contradiction
  · by_contra! hm
    have := (h (x-k) (by omega)).1
    rw [show x-(x-k) = k by omega] at this
    contradiction

def primesTo (y : ℕ) := (Ioc 0 y).filter fun k => (intervalCount k).Prime
def squaresFrom (N y : ℕ) := (Ioc N y).filter fun m => IsSquare (intervalCount m)

lemma many_primes (y : ℕ) :
    primeCounting (intervalCount y) ≤ (primesTo y).card := by
  rw [← primesLE_card_eq_primeCounting]
  apply Finset.card_le_card_of_surjOn intervalCount
  intro v hv
  obtain ⟨hvy,hp⟩ := mem_primesLE.mp hv
  have hz : intervalCount 0 = 0 := by decide
  obtain ⟨t,ht,he⟩ := level (Nat.zero_le y) (by rw [hz]; exact hp.pos : intervalCount 0 < v) hvy
  exact ⟨t, mem_filter.mpr ⟨ht,he.symm ▸ hp⟩, he⟩

lemma many_squares {N y : ℕ} (h : N ≤ y) :
    (intervalCount y).sqrt - (intervalCount N).sqrt ≤ (squaresFrom N y).card := by
  rw [← Nat.card_Ioc]
  apply Finset.card_le_card_of_surjOn (fun m => (intervalCount m).sqrt)
  intro u hu
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hu
  obtain ⟨t,ht,he⟩ := level h (Nat.sqrt_lt.mp hl) (Nat.le_sqrt.mp hh)
  refine ⟨t, mem_filter.mpr ⟨ht, ⟨u,he⟩⟩, ?_⟩
  simp only [he, Nat.sqrt_eq]

theorem sum_lower {N y B : ℕ} (h : N ≤ y) (hb : 2*y ≤ B) :
    primeCounting (intervalCount y) *
     ((intervalCount y).sqrt - (intervalCount N).sqrt) ≤ ∑ n ∈ Ioc N B, a n := by
  let W (n : ℕ) := (Ico 1 n).filter fun k =>
    (intervalCount k).Prime ∧ IsSquare (intervalCount (n-k))
  apply (Nat.mul_le_mul (many_primes y) (many_squares h)).trans
  change (primesTo y).card * (squaresFrom N y).card ≤ ∑ n ∈ Ioc N B, (W n).card
  rw [← card_product, ← card_sigma]
  apply card_le_card_of_injOn (fun p : ℕ × ℕ => (⟨p.1+p.2,p.1⟩ : Σ _ : ℕ, ℕ))
  · rintro ⟨k,m⟩ hp
    obtain ⟨hk,hm⟩ := mem_product.mp hp
    obtain ⟨hk,hpk⟩ := mem_filter.mp hk
    obtain ⟨hm,hsm⟩ := mem_filter.mp hm
    rw [mem_Ioc] at hk hm
    apply mem_sigma.mpr
    refine ⟨mem_Ioc.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
      mem_filter.mpr ⟨mem_Ico.mpr ⟨by dsimp; omega, by dsimp; omega⟩,hpk,?_⟩⟩
    simpa using hsm
  · rintro ⟨k,m⟩ _ ⟨l,j⟩ _ he
    have hsum := congrArg Sigma.fst he
    have hk := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) he
    simp only at hsum hk
    exact Prod.ext hk (by dsimp; omega)

lemma prime_quantity {t y : ℕ} (ht : 32 ≤ t) (hy : y < 256 * 4^t)
    (h : 8 * 4^t ≤ t * intervalCount y) :
    2 * 4^t ≤ 3 * t^2 * primeCounting (intervalCount y) := by
  have hu : intervalCount y ≤ 2^(2*t+9) := by
    rw [pow_add, pow_mul, show (2:ℕ)^2=4 by decide, show (2:ℕ)^9=512 by decide]
    unfold intervalCount
    have := pi_small (2*y)
    omega
  have hlo := pi_bound (by omega : 0 < 2*t+9) hu
  have hb := Nat.mul_le_mul_right (primeCounting (intervalCount y)+2)
    (show 2*t+9 ≤ 3*t by omega)
  have hh := Nat.mul_le_mul_left t (hlo.trans hb)
  have ht2 := Nat.mul_le_mul (@Nat.lt_two_pow_self t).le (@Nat.lt_two_pow_self t).le
  rw [← mul_pow] at ht2
  norm_num at ht2
  nlinarith

lemma square_quantity {t y : ℕ} (ht : 32 ≤ t) (h : 8 * 4^t ≤ t * intervalCount y) :
    2^t ≤ t * ((intervalCount y).sqrt - (intervalCount (4^t)).sqrt) := by
  have hp : 0 < 4^t := by positivity
  have h0 : 0 < intervalCount y := by
    by_contra! ho
    rw [show intervalCount y = 0 by omega, mul_zero] at h
    omega
  have hs : 1 ≤ (intervalCount y).sqrt := Nat.le_sqrt.mpr h0
  have h1 := Nat.lt_succ_sqrt (intervalCount y)
  let r := (intervalCount y).sqrt
  have he : intervalCount y ≤ 4*(r*r) := by unfold r; nlinarith
  have hr : 2 * 4^t ≤ t*(r*r) := by nlinarith [Nat.mul_le_mul_left t he]
  have hr' : 2 * 2^t ≤ t * r := by
    rw [← Nat.sqrt_eq (t * r), Nat.le_sqrt]
    have h2 := Nat.mul_le_mul (show 2 ≤ t by omega) hr
    have ee : 2^t * 2^t = 4^t := by rw [← mul_pow]; rfl
    nlinarith
  have hd : 2 * (intervalCount (4^t)).sqrt ≤ r := by
    apply Nat.le_sqrt.mpr
    have h2 := count_four_pow t
    have h3 : 4 * intervalCount (4^t) ≤ intervalCount y := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < t)
      nlinarith
    nlinarith [Nat.sqrt_le (intervalCount (4^t))]
  rw [Nat.mul_sub]
  change 2^t ≤ t*r - _
  have hh := Nat.mul_le_mul_left t hd
  rw [mul_left_comm t] at hh
  omega

theorem average_lower {t : ℕ} (ht : 32 ≤ t) :
    2 * 4^t * 2^t ≤ 3*t^3 * ∑ n ∈ Ioc (4^t) (512*4^t), a n := by
  obtain ⟨y,hl,hu,h⟩ := large_level ht
  have hs := sum_lower (B := 512*4^t) hl (by omega)
  apply (Nat.mul_le_mul (prime_quantity ht hu h) (square_quantity ht h)).trans
  apply le_trans _ (Nat.mul_le_mul_left _ hs)
  exact le_of_eq (by ring)

theorem large_count {t : ℕ} (ht : 32 ≤ t) :
    ∃ n ∈ Ioc (4^t) (512*4^t), 2^t ≤ 768*t^3 * a n := by
  have hp : 0 < 4^t := by positivity
  have hne : (Ioc (4^t) (512*4^t)).Nonempty :=
    ⟨4^t+1, mem_Ioc.mpr ⟨by omega,by omega⟩⟩
  apply Finset.exists_le_of_sum_le (f := fun _ => 2^t) (g := fun n => 768*t^3*a n) hne
  rw [sum_const, smul_eq_mul, Nat.card_Ioc, ← Finset.mul_sum]
  calc
    _ ≤ 512 * 4^t * 2^t := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ = 256 * (2 * 4^t * 2^t) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left 256 (average_lower ht)).trans (le_of_eq (by ring))

lemma poly_le_exp {t : ℕ} (ht : 16 ≤ t) : t^4 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    have hb := Nat.pow_le_pow_left (show 16*(t+1) ≤ 17*t by omega) 4
    rw [mul_pow, mul_pow (17:ℕ)] at hb
    rw [_root_.pow_succ 2 t]
    norm_num at hb
    omega

theorem arbitrarily_large (M : ℕ) : ∃ n, M < n ∧ M < a n := by
  let t := 768*(M+1)
  have ht : 32 ≤ t := by unfold t; omega
  obtain ⟨n,hn,ha⟩ := large_count ht
  have hmt : M < t := by unfold t; omega
  have ht4 : 2^t ≤ 4^t := by gcongr; decide
  refine ⟨n, hmt.trans ((Nat.lt_two_pow_self.trans_le ht4).trans (mem_Ioc.mp hn).1),?_⟩
  have hh := (poly_le_exp (by omega : 16 ≤ t)).trans ha
  rw [show t^4 = (768*t^3)*(M+1) by
    rw [_root_.pow_succ t 3, mul_assoc 768, mul_left_comm 768]
    ] at hh
  have ht0 : 0 < t := by omega
  exact Nat.le_of_mul_le_mul_left hh (Nat.mul_pos (by decide : 0 < 768) (pow_pos ht0 3))

lemma rise {n : ℕ} (hn : 0 < n) (h : intervalCount n < intervalCount (n+1)) :
    (2*n+1).Prime := by
  have he := step n
  rw [if_neg hn.ne'] at he
  by_contra hp
  rw [show inc (2*n+1) = 0 from if_neg hp] at he
  omega

lemma reaches (v : ℕ) : ∃ t, v+1 ≤ intervalCount t := by
  obtain ⟨t,h⟩ := all_levels (v+1)
  exact ⟨t,h.ge⟩

def exitAt (v : ℕ) := Nat.find (reaches v) - 1

theorem exitAt_spec (v : ℕ) (hv : 2 ≤ v) :
    2 ≤ exitAt v ∧ intervalCount (exitAt v) = v ∧
    (intervalCount (exitAt v - 1) = v ∨
       ((2 * exitAt v - 1).Prime ∧ (2 * exitAt v + 1).Prime)) := by
  let q := Nat.find (reaches v)
  have hq : v+1 ≤ intervalCount q := Nat.find_spec (reaches v)
  have hz : intervalCount 0 = 0 := by decide
  have hh := (lipschitz (Nat.zero_le q)).1
  let k := exitAt v
  have hdef : k = q-1 := rfl
  have hk : 2 ≤ k := by omega
  have hb : ¬v+1 ≤ intervalCount k := Nat.find_min (reaches v) (show k < q by omega)
  have hc : ¬v+1 ≤ intervalCount (k-1) :=
    Nat.find_min (reaches v) (show k-1 < q by omega)
  rw [show q = k+1 by omega] at hq
  have he : intervalCount k = v := by have := step_bounds k; omega
  refine ⟨hk,he,?_⟩
  change intervalCount (k-1) = v ∨ ((2*k-1).Prime ∧ (2*k+1).Prime)
  by_cases hvk : intervalCount (k-1) = v
  · exact Or.inl hvk
  right
  rw [show 2*k-1 = 2*(k-1)+1 by omega]
  refine ⟨rise (by omega) ?_, rise (by omega) (by omega)⟩
  rw [Nat.sub_add_cancel (by omega)]
  omega

theorem exit_pair {u v : ℕ} (hu : u.Prime) (hv : 2 ≤ v) (hs : IsSquare v)
    (pu : ¬ ((2 * exitAt u - 1).Prime ∧ (2 * exitAt u + 1).Prime))
    (pv : ¬ ((2 * exitAt v - 1).Prime ∧ (2 * exitAt v + 1).Prime)) :
    2 ≤ a (exitAt u + exitAt v - 1) := by
  obtain ⟨hu2,hu0,hu1⟩ := exitAt_spec u hu.two_le
  obtain ⟨hv2,hv0,hv1⟩ := exitAt_spec v hv
  replace hu1 := hu1.resolve_right pu
  replace hv1 := hv1.resolve_right pv
  apply Finset.one_lt_card.mpr
  refine ⟨exitAt u, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_,?_⟩,
      exitAt u-1, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩,?_,?_⟩, by omega⟩
  · rwa [hu0]
  · rwa [show exitAt u + exitAt v - 1 - exitAt u = exitAt v - 1 by omega, hv1]
  · rwa [hu1]
  · rwa [show exitAt u + exitAt v - 1 - (exitAt u - 1) = exitAt v by omega, hv0]

def rich (N B T : ℕ) := (Ioc N B).filter fun n => T ≤ a n

lemma partition_bound {N B y : ℕ} (hb : 2*y ≤ B) (T : ℕ) :
    (primesTo y).card * (squaresFrom N y).card ≤
      (rich N B T).card * (squaresFrom N y).card + B * T := by
  let pairs := primesTo y ×ˢ squaresFrom N y
  let fiber := fun n => pairs.filter fun p => p.1+p.2 = n
  have total : ∑ n ∈ Ioc N B, (fiber n).card = pairs.card := by
    unfold fiber
    rw [sum_card_fiberwise_eq_card_filter pairs _ (fun p => p.1 + p.2)]
    congr 1
    apply filter_true_of_mem
    intro p hp
    obtain ⟨hk, hm⟩ := mem_product.mp hp
    obtain ⟨_,h1⟩ := mem_Ioc.mp (mem_filter.mp hk).1
    obtain ⟨h2,h3⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have bound (n : ℕ) : (fiber n).card ≤
      (if T ≤ a n then (squaresFrom N y).card else 0) + T := by
    split
    · apply Nat.le_add_right_of_le
      apply card_le_card_of_injOn Prod.snd
      · exact fun p hp => (mem_product.mp (mem_filter.mp hp).1).2
      · intro p hp q hq he
        have h1 := (mem_filter.mp hp).2
        have h2 := (mem_filter.mp hq).2
        exact Prod.ext (by omega) he
    · rename_i h
      apply le_trans _ (show a n ≤ 0 + T by omega)
      apply card_le_card_of_injOn Prod.fst
      · intro p hp
        obtain ⟨hh,hs⟩ := mem_filter.mp hp
        obtain ⟨h1,h2⟩ := mem_product.mp hh
        obtain ⟨hk,hp'⟩ := mem_filter.mp h1
        obtain ⟨hm,hs'⟩ := mem_filter.mp h2
        rw [mem_Ioc] at hk hm
        refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hk.1,by omega⟩,hp',?_⟩
        rwa [show n-p.1 = p.2 by omega]
      · intro p hp q hq he
        have h1 := (mem_filter.mp hp).2
        have h2 := (mem_filter.mp hq).2
        exact Prod.ext he (by omega)
  rw [← card_product, ← total]
  apply (sum_le_sum (fun n _ => bound n)).trans
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, Nat.card_Ioc, smul_eq_mul, smul_eq_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right T (Nat.sub_le _ _)) _

lemma counts_to_rich {N t K M H T : ℕ} (ht : 0 < t) (hm : 0 < M)
    (h₁ : 2*N ≤ 3*t^2*K) (h₂ : 1536*t^3*T ≤ t*M)
    (h₃ : K*M ≤ H*M + 512*N*T) : N ≤ 3*t^2*H := by
  have h : 1536*t^2*T ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ ht
    exact (le_of_eq (by ring : t * (1536*t^2*T) = 1536*t^3*T)).trans h₂
  apply Nat.le_of_mul_le_mul_right _ hm
  nlinarith only [Nat.mul_le_mul_right M h₁, Nat.mul_le_mul_left N h,
                  Nat.mul_le_mul_left (3*t^2) h₃]

theorem many_large_counts {t T : ℕ} (ht : 32 ≤ t) (hT : 1536*t^3*T ≤ 2^t) :
    4^t ≤ 3*t^2 * (rich (4^t) (512*4^t) T).card := by
  obtain ⟨y,hl,hu,h⟩ := large_level ht
  have h1 := (prime_quantity ht hu h).trans (Nat.mul_le_mul_left _ (many_primes y))
  have h2 := (square_quantity ht h).trans (Nat.mul_le_mul_left _ (many_squares hl))
  have h3 := partition_bound (N := 4^t) (B := 512*4^t) (y := y) (by omega) T
  have hm : 0 < (squaresFrom (4^t) y).card := by
    have := lt_of_lt_of_le (by positivity : 0 < 2^t) h2
    exact Nat.pos_of_mul_pos_left this
  exact counts_to_rich (by omega) hm h1 (hT.trans h2) h3

lemma far_level (B : ℕ) : ∃ k m, B < k ∧ B < m ∧
    (intervalCount k).Prime ∧ IsSquare (intervalCount m) := by
  obtain ⟨p,hp,hpp⟩ := Nat.exists_infinite_primes (B+1)
  obtain ⟨k,hk⟩ := all_levels p
  obtain ⟨m,hm⟩ := all_levels ((B+1)*(B+1))
  have h1 := (lipschitz (Nat.zero_le k)).1
  have h2 := (lipschitz (Nat.zero_le m)).1
  have hz : intervalCount 0 = 0 := by decide
  have h3 : B+1 ≤ (B+1)*(B+1) := Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨k,m,by omega,by omega,hk.symm ▸ hpp,B+1,hm⟩

lemma last_gap {X : ℕ → Prop} {x s L : ℕ}
    (hs : X s) (hle : s ≤ x) (h : ∀ j ≤ L, ¬ X (x-j)) :
    ∃ k, s ≤ k ∧ X k ∧ ∀ i, k < i → i ≤ k+L+1 → ¬ X i := by
  classical
  let V := (Icc s x).filter X
  have hne : V.Nonempty := ⟨s,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hle⟩,hs⟩⟩
  let k := V.max' hne
  have hk : k ∈ V := max'_mem _ _
  obtain ⟨hh,hx⟩ := mem_filter.mp hk
  rw [mem_Icc] at hh
  have hgap : L < x-k := by
    by_contra! hc
    have hn := h _ hc
    rw [show x-(x-k)=k by omega] at hn
    contradiction
  refine ⟨k,hh.1,hx,?_⟩
  intro i hi hi' hc
  have hm : i ∈ V := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hc⟩
  exact hi.not_ge (le_max' V i hm)

theorem simultaneous_gaps (B L : ℕ) :
    ∃ k m, B < k ∧ B < m ∧ (intervalCount k).Prime ∧ IsSquare (intervalCount m) ∧
      (∀ i, k < i → i ≤ k+L+1 → ¬ (intervalCount i).Prime) ∧
      (∀ j, m < j → j ≤ m+L+1 → ¬ IsSquare (intervalCount j)) := by
  obtain ⟨s,t,hs,ht,hp,hq⟩ := far_level B
  obtain ⟨x,hx,h⟩ := no_short_partners (s+t+L)
  obtain ⟨k,hk,h₁,h₂⟩ := last_gap (X := fun i => (intervalCount i).Prime)
    (L := L) hp (show s ≤ x by omega) (fun i hi => (h i (by omega)).1)
  obtain ⟨m,hm,h₃,h₄⟩ := last_gap (X := fun i => IsSquare (intervalCount i))
    (L := L) hq (show t ≤ x by omega) (fun i hi => (h i (by omega)).2)
  exact ⟨k,m,by omega,by omega,h₁,h₃,h₂,h₄⟩

theorem no_bounded_adjustment (B L : ℕ) :
    ∃ k m, B < k ∧ B < m ∧ edgePair k m ∧
      ∀ x y : ℕ, k+m ≤ x+y → x+y ≤ k+m+1 →
        (intervalCount x).Prime → IsSquare (intervalCount y) →
        (x = k ∧ y = m) ∨ (k+L < x ∧ y+L < m) ∨ (x+L < k ∧ m+L < y) := by
  obtain ⟨k,m,hk,hm,hp,hs,hk',hm'⟩ := simultaneous_gaps B L
  have hnp := hk' (k+1) (by omega) (by omega)
  have hns := hm' (m+1) (by omega) (by omega)
  have hk0 : 0 < k := by omega
  have hm0 : 0 < m := by omega
  refine ⟨k,m,hk,hm,⟨hk0,hm0,changes hk0 (fun h => hnp (h ▸ hp)),
      changes hm0 (fun h => hns (h ▸ hs)),hp,hnp,hs,hns⟩,?_⟩
  intro x y hlo hhi hx hy
  have hx' : x ≤ k ∨ k+L+1 < x := by
    by_contra! h
    exact hk' x h.1 h.2 hx
  have hy' : y ≤ m ∨ m+L+1 < y := by
    by_contra! h
    exact hm' y h.1 h.2 hy
  omega

namespace Approximation

def quiet (u : ℕ) := 12*(u/12)+6

lemma quiet_dist (u : ℕ) : quiet u ≤ u + 6 ∧ u ≤ quiet u + 6 := by
  unfold quiet
  omega

lemma quiet_spec (u : ℕ) : ¬(quiet u).Prime ∧ ¬IsSquare (quiet u) := by
  unfold quiet
  constructor
  · exact Nat.not_prime_of_dvd_of_lt (show 2 ∣ 12*(u/12)+6 by omega) le_rfl (by omega)
  · rintro ⟨v,hv⟩
    have h : (v*v)%4 = 2 := by omega
    rw [Nat.mul_mod] at h
    have h' : v%4 = 0 ∨ v%4 = 1 ∨ v%4 = 2 ∨ v%4 = 3 := by omega
    rcases h' with h'|h'|h'|h' <;> rw [h'] at h <;> contradiction

lemma interval_bound {x : ℕ} (h : 1680 ≤ x) :
    intervalCount (x+1680) ≤ intervalCount x + 816 ∧
    intervalCount x ≤ intervalCount (x+1680) + 816 := by
  have hphi : Nat.totient 210 = 48 := by decide +kernel
  have h1 := Nat.primeCounting_add_le (by decide : 210 ≠ 0) (show 210 ≤ 2*x by omega) 3360
  have h2 := Nat.primeCounting_add_le (by decide : 210 ≠ 0) (show 210 ≤ x by omega) 1680
  rw [hphi] at h1 h2
  have h3 := monotone_primeCounting (show 2*x ≤ 2*x+3360 by omega)
  have h4 := monotone_primeCounting (show x ≤ x+1680 by omega)
  unfold intervalCount
  rw [show 2*(x+1680) = 2*x+3360 by omega]
  omega

def ramp (u v j : ℕ) := min (u+j) (max (u-j) v)
def base (x : ℕ) := 1680*(x/1680)
def start (b x : ℕ) :=
  if x = 1680*(b+1) then intervalCount x else quiet (intervalCount x)
def target (x : ℕ) := quiet (intervalCount (x+1680))

def model (b x : ℕ) :=
  if x < 1680*(b+1) then intervalCount x
  else ramp (start b (base x)) (target (base x)) (x%1680)

lemma start_dist (b x : ℕ) :
    start b x ≤ intervalCount x + 6 ∧ intervalCount x ≤ start b x + 6 := by
  unfold start
  split
  · omega
  · exact quiet_dist _

lemma ramp_late (b : ℕ) {x : ℕ} (hx : 1680 ≤ x) {j : ℕ} (hj : 840 ≤ j) :
    ramp (start b x) (target x) j = target x := by
  have h1 := start_dist b x
  have h2 := interval_bound hx
  have h3 := quiet_dist (intervalCount (x+1680))
  unfold ramp target
  omega

lemma late {b x : ℕ} (hx : 1680*(b+1) ≤ x) (hj : 840 ≤ x % 1680) :
    model b x = target (base x) := by
  rw [model,if_neg (by omega)]
  exact ramp_late b (by unfold base; omega) hj

lemma boundary (b x : ℕ) (hx : 1680*(b+1) ≤ x) (hd : x%1680 = 0) :
    model b x = start b x := by
  rw [model,if_neg (by omega),hd,show base x = x by unfold base; omega]
  unfold ramp
  omega

lemma agrees {b x : ℕ} (hx : x ≤ 1680*(b+1)) : model b x = intervalCount x := by
  rcases hx.eq_or_lt with h|h
  · rw [boundary b x h.ge (by omega),start,if_pos h]
  · rw [model,if_pos h]

theorem model_step (b x : ℕ) :
    model b (x+1) ≤ model b x + 1 ∧ model b x ≤ model b (x+1) + 1 := by
  rcases lt_or_ge x (1680*(b+1)) with h|h
  · rw [agrees (by omega : x+1 ≤ 1680*(b+1)), agrees h.le]
    exact step_bounds x
  by_cases hd : (x+1)%1680 = 0
  · have he : x+1 = base x + 1680 := by unfold base; omega
    rw [late h (by omega),boundary b (x+1) (by omega) hd, start, if_neg (by omega),
        target, ← he]
    omega
  · have he : base (x+1) = base x := by unfold base; omega
    rw [model,model,if_neg (by omega),if_neg (by omega),he]
    unfold ramp
    omega

theorem model_close (b x : ℕ) :
    model b x ≤ intervalCount x + 1686 ∧ intervalCount x ≤ model b x + 1686 := by
  by_cases h : x < 1680*(b+1)
  · rw [agrees h.le]; omega
  have h1 := lipschitz (show base x ≤ x by unfold base; omega)
  have h2 := lipschitz (show x ≤ base x + 1680 by unfold base; omega)
  have h3 := start_dist b (base x)
  have h4 := quiet_dist (intervalCount (base x+1680))
  have h5 : base x ≤ x ∧ x ≤ base x+1680 := by unfold base; omega
  rw [model,if_neg h]
  unfold ramp target
  omega

theorem protected_window (L : ℕ) : ∃ x, L < x ∧ ∀ i, i ≤ x → x ≤ i+L →
    ∀ v, v ≤ intervalCount i + 1686 → intervalCount i ≤ v + 1686 →
      ¬ v.Prime ∧ ¬ IsSquare v := by
  let r := 2*L+3374
  obtain ⟨x,hx⟩ := all_levels (r.factorial * r.factorial + L + 1688)
  have h0 := (lipschitz (Nat.zero_le x)).1
  have hz : intervalCount 0 = 0 := by decide
  refine ⟨x,by omega,?_⟩
  intro i hix hxi v hv hi
  have h := lipschitz hix
  let d := v - r.factorial * r.factorial
  have hd : v = r.factorial * r.factorial + d := by unfold d; omega
  rw [hd]
  apply factorial_gap (by unfold d; omega)
  change d ≤ 2*L+3374
  unfold d
  omega

theorem model_misses (b B : ℕ) :
    ∃ n, B < n ∧ ∀ k m, k+m=n → ¬ ((model b k).Prime ∧ IsSquare (model b m)) := by
  obtain ⟨x,hx,h⟩ := protected_window (1680*(b+1) + B + 1680)
  let n := base x - 1
  have hn : B < n ∧ n ≤ x ∧ x ≤ n+1680 ∧ n%1680 = 1679 := by
    unfold n base
    omega
  have hbad : ∀ i ≤ n, n ≤ i+1680*(b+1) →
      ¬(model b i).Prime ∧ ¬IsSquare (model b i) := by
    intro i hi hn'
    exact h i (by omega) (by omega) _ (model_close b i).1 (model_close b i).2
  refine ⟨n,hn.1,?_⟩
  rintro k m he ⟨hp,hs⟩
  by_cases hk : k ≤ 1680*(b+1)
  · exact (hbad m (by omega) (by omega)).2 hs
  by_cases hm : m ≤ 1680*(b+1)
  · exact (hbad k (by omega) (by omega)).1 hp
  rcases (show 840 ≤ k%1680 ∨ 840 ≤ m%1680 by omega) with h1|h2
  · rw [late (by omega : 1680*(b+1) ≤ k) h1] at hp
    exact (quiet_spec _).1 hp
  · rw [late (by omega : 1680*(b+1) ≤ m) h2] at hs
    exact (quiet_spec _).2 hs

end Approximation

lemma partition_rect {N B y z : ℕ} (hb : z+y ≤ B) (T : ℕ) :
    (primesTo z).card * (squaresFrom N y).card ≤
      (rich N B T).card * (squaresFrom N y).card + B * T := by
  let pairs := primesTo z ×ˢ squaresFrom N y
  let fiber := fun n => pairs.filter fun p => p.1+p.2 = n
  have total : ∑ n ∈ Ioc N B, (fiber n).card = pairs.card := by
    unfold fiber
    rw [sum_card_fiberwise_eq_card_filter pairs _ (fun p => p.1 + p.2)]
    congr 1
    apply filter_true_of_mem
    intro p hp
    obtain ⟨hk, hm⟩ := mem_product.mp hp
    obtain ⟨_,h1⟩ := mem_Ioc.mp (mem_filter.mp hk).1
    obtain ⟨h2,h3⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have bound (n : ℕ) : (fiber n).card ≤
      (if T ≤ a n then (squaresFrom N y).card else 0) + T := by
    split
    · apply Nat.le_add_right_of_le
      apply card_le_card_of_injOn Prod.snd
      · exact fun p hp => (mem_product.mp (mem_filter.mp hp).1).2
      · intro p hp q hq he
        have h1 := (mem_filter.mp hp).2
        have h2 := (mem_filter.mp hq).2
        exact Prod.ext (by omega) he
    · rename_i h
      apply le_trans _ (show a n ≤ 0 + T by omega)
      apply card_le_card_of_injOn Prod.fst
      · intro p hp
        obtain ⟨hh,hs⟩ := mem_filter.mp hp
        obtain ⟨h1,h2⟩ := mem_product.mp hh
        obtain ⟨hk,hp'⟩ := mem_filter.mp h1
        obtain ⟨hm,hs'⟩ := mem_filter.mp h2
        rw [mem_Ioc] at hk hm
        refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hk.1,by omega⟩,hp',?_⟩
        rwa [show n-p.1 = p.2 by omega]
      · intro p hp q hq he
        have h1 := (mem_filter.mp hp).2
        have h2 := (mem_filter.mp hq).2
        exact Prod.ext he (by omega)
  rw [← card_product, ← total]
  apply (sum_le_sum (fun n _ => bound n)).trans
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, Nat.card_Ioc, smul_eq_mul, smul_eq_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right T (Nat.sub_le _ _)) _

end A239430
open OMA.S_oeis_a239430
namespace A239430
namespace Local
noncomputable section
open Finset Filter Real ArithmeticFunction
open scoped ArithmeticFunction

def lf (n : ℕ) := Real.log (n.factorial : ℝ)
def V (n : ℕ) := lf n - lf (n/2) - lf (n/3) - lf (n/5) + lf (n/30)

lemma lf_eq {n N : ℕ} (h : n ≤ N) :
    lf n = ∑ d ∈ Icc 0 N, (↑(n/d) : ℝ) * Λ d := by
  induction n with
  | zero => simp [lf]
  | succ n ih =>
    have hd : ((Icc 0 N).filter fun d => d ∣ n+1) = (n+1).divisors := by
      ext d
      simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      exact ⟨fun x => ⟨x.2, by omega⟩,fun x =>
        ⟨⟨Nat.zero_le _, (Nat.le_of_dvd (Nat.succ_pos n) x.1).trans h⟩, x.1⟩⟩
    have hl : lf (n+1) = lf n + Real.log (↑(n+1) : ℝ) := by
      rw [lf,lf,Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
        add_comm]
    rw [hl,ih (by omega), ← vonMangoldt_sum, ← hd, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl (fun d _ => ?_)
    rw [Nat.succ_div]
    split <;> push_cast <;> ring

def wt (u : ℕ) : ℝ :=
  (u:ℝ) - ↑(u/2 : ℕ) - ↑(u/3 : ℕ) - ↑(u/5 : ℕ) + ↑(u/30 : ℕ)

lemma wt_bounds (u : ℕ) : (wt u = 0 ∨ wt u = 1) ∧ (1 ≤ u → u ≤ 5 → wt u = 1) := by
  have he : u + u/30 = u/2 + u/3 + u/5 ∨ u + u/30 = u/2 + u/3 + u/5 + 1 := by omega
  unfold wt
  constructor
  · rcases he with h|h
    · left
      have hh := congrArg (Nat.cast : ℕ → ℝ) h
      push_cast at hh
      linarith
    · right
      have hh := congrArg (Nat.cast : ℕ → ℝ) h
      push_cast at hh
      linarith
  · intro hl hu
    interval_cases u <;> norm_num

lemma V_eq (n : ℕ) : V n = ∑ d ∈ Icc 0 n, wt (n/d) * Λ d := by
  rw [V, lf_eq (le_refl n), lf_eq (Nat.div_le_self n 2), lf_eq (Nat.div_le_self n 3),
    lf_eq (Nat.div_le_self n 5),lf_eq (Nat.div_le_self n 30)]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl (fun d _ => ?_)
  have div (b : ℕ) : n/b/d = n/d/b := by rw [Nat.div_div_eq_div_mul,mul_comm,← Nat.div_div_eq_div_mul]
  rw [div 2,div 3,div 5,div 30, wt]
  ring

lemma psi_V (n : ℕ) :
    V n ≤ Chebyshev.psi n ∧ Chebyshev.psi n ≤ V n + Chebyshev.psi ↑(n/6 : ℕ) := by
  have sub : ((Icc 0 n).filter fun x => x ≤ n/6) = Icc 0 (n/6) := by
    ext x
    simp only [mem_filter, mem_Icc]
    omega
  rw [V_eq, Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc,
    Nat.floor_natCast,Nat.floor_natCast, ← sub, sum_filter]
  constructor
  · apply sum_le_sum
    intro d _
    rcases (wt_bounds (n/d)).1 with h|h <;> simp [h]
  · rw [← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    by_cases h : d ≤ n/6
    · rcases (wt_bounds (n/d)).1 with e|e <;> simp [h,e]
    have hn := (mem_Icc.mp hd).2
    have hp : 0 < d := by omega
    have hlo : 1 ≤ n/d := Nat.le_div_iff_mul_le hp |>.mpr (by simpa)
    have hhi : n/d < 6 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
    simp [(wt_bounds (n/d)).2 hlo (by omega),h]

lemma log_diff {x : ℝ} (hx : 0 < x) :
    x * (Real.log (x+1) - Real.log x) ≤ 1 ∧
    1 ≤ (x+1) * (Real.log (x+1) - Real.log x) := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h1 h2
  rw [le_sub_iff_add_le, le_div_iff₀ hx] at h1
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)] at h2
  constructor <;> nlinarith

lemma lf_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ lf n - n * Real.log n + n ∧ lf n - n * Real.log n + n ≤ 1 + Real.log n := by
  induction n,hn using Nat.le_induction with
  | base => simp [lf]
  | succ n hn ih =>
    have he : lf (n+1) = lf n + Real.log (↑n + 1) := by
      rw [lf,lf,Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
          Nat.cast_succ,add_comm]
    have := log_diff (show 0 < (n:ℝ) by exact_mod_cast hn)
    rw [he,Nat.cast_succ]
    constructor <;> linarith

lemma scaled_lf {s n : ℕ} (hs : 0 < s) (hn : 0 < n) :
    1 ≤ lf (s*n) - s*n*(Real.log s + Real.log n) + (s:ℝ)*n ∧
    lf (s*n) - s*n*(Real.log s + Real.log n) + (s:ℝ)*n ≤
      1 + Real.log s + Real.log n := by
  have h := lf_bounds (Nat.mul_pos hs hn)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at h
  simpa only [add_assoc] using h

def C := (14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5)

lemma C_bounds : 27.63 < C ∧ C < 27.66 := by
  unfold C
  constructor
  · linarith [Real.log_two_gt_d9,Real.log_three_gt_d9,Real.log_five_gt_d9]
  · linarith [Real.log_two_lt_d9,Real.log_three_lt_d9,Real.log_five_lt_d9]

lemma V_approx {n : ℕ} (hn : 0 < n) :
    C*n - 20 - 3*Real.log n ≤ V (30*n) ∧ V (30*n) ≤ C*n + 20 + 2*Real.log n := by
  have h1 := scaled_lf (show 0 < 1 by decide) hn
  have h6 := scaled_lf (show 0 < 6 by decide) hn
  have h10 := scaled_lf (show 0 < 10 by decide) hn
  have h15 := scaled_lf (show 0 < 15 by decide) hn
  have h30 := scaled_lf (show 0 < 30 by decide) hn
  have e6 : Real.log 6 = Real.log 2 + Real.log 3 := by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have e10 : Real.log 10 = Real.log 2 + Real.log 5 := by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have e15 : Real.log 15 = Real.log 3 + Real.log 5 := by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have e30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [← e6,← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  norm_num only [Nat.cast_ofNat, Nat.cast_one, one_mul, Real.log_one, e6, e10, e15, e30]
    at h1 h6 h10 h15 h30
  rw [V, show 30*n/2 = 15*n by omega, show 30*n/3 = 10*n by omega,
      show 30*n/5 = 6*n by omega, show 30*n/30 = n by omega, C]
  constructor <;> linarith [Real.log_two_lt_d9,Real.log_three_lt_d9,Real.log_five_lt_d9]

lemma log_small {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.log n ≤ ε * (n : ℝ)^r := by
  have h := (isLittleO_log_rpow_atTop hr).bound he
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) r)] at hn
  exact (le_abs_self _).trans hn

lemma V_bounds :
    ∀ᶠ n : ℕ in atTop,
      0.9209 * (30*n:ℕ) ≤ V (30*n) ∧ V (30*n) ≤ 0.9221 * (30*n:ℕ) := by
  filter_upwards [eventually_ge_atTop 10000,
    log_small (r := 1) (ε := 0.0001) (by norm_num) (by norm_num)] with n hn hl
  rw [Real.rpow_one] at hl
  have h : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have hc := V_approx (show 0 < n by omega)
  obtain ⟨h₁,h₂⟩ := C_bounds
  push_cast
  constructor <;> nlinarith

lemma mult_top {m : ℕ} (hm : 0 < m) : Tendsto (fun n : ℕ => m*n) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ hm) tendsto_id

lemma psi_bounds :
    ∀ᶠ n : ℕ in atTop, 0.9209 * (6480*n:ℕ) ≤ Chebyshev.psi (6480*n:ℕ) ∧
      Chebyshev.psi (6480*n:ℕ) ≤ 1.111 * (6480*n:ℕ) := by
  filter_upwards [V_bounds, (mult_top (by decide : 0 < 6)).eventually V_bounds,
    (mult_top (by decide : 0 < 36)).eventually V_bounds,
    (mult_top (by decide : 0 < 216)).eventually V_bounds] with n h1 h6 h36 h216
  norm_num only [← mul_assoc, show 30*216 = 6480 by decide,show 30*36=1080 by decide,
    show 30*6=180 by decide] at h216 h36 h6
  have h0 := psi_V (6480*n)
  have h2 := psi_V (1080*n)
  have h3 := psi_V (180*n)
  have h4 := psi_V (30*n)
  rw [show 6480*n/6 = 1080*n by omega] at h0
  rw [show 1080*n/6 = 180*n by omega] at h2
  rw [show 180*n/6 = 30*n by omega] at h3
  rw [show 30*n/6 = 5*n by omega] at h4
  have h5 := Chebyshev.psi_le_const_mul_self (by positivity : (0:ℝ) ≤ (↑(5*n:ℕ) : ℝ))
  have hlog : Real.log 4 ≤ 1.4 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  push_cast at *
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) n]

lemma psi_all :
    ∀ᶠ n : ℕ in atTop, 0.9205 * n ≤ Chebyshev.psi n ∧ Chebyshev.psi n ≤ 1.112 * n := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 psi_bounds
  filter_upwards [eventually_ge_atTop (6480*B+20000000)] with n hn
  let q := n/6480
  have hq : B ≤ q := by unfold q; omega
  have hl : 6480*q ≤ n := by unfold q; omega
  have hu : n ≤ 6480*(q+1) := by unfold q; omega
  have h1 := (hB q hq).1.trans (Chebyshev.psi_mono (Nat.cast_le.mpr hl))
  have h2 := (Chebyshev.psi_mono (Nat.cast_le.mpr hu)).trans (hB (q+1) (by omega)).2
  have h3 : (20000000:ℝ) ≤ n := by exact_mod_cast (show 20000000 ≤ n by omega)
  have h4 : (6480:ℝ)*q ≤ n := by exact_mod_cast hl
  have h5 : (n:ℝ) ≤ 6480*((q:ℝ)+1) := by exact_mod_cast hu
  push_cast at h1 h2
  constructor <;> linarith

lemma theta_all :
    ∀ᶠ n : ℕ in atTop, 0.920 * n ≤ Chebyshev.theta n ∧ Chebyshev.theta n ≤ 1.112 * n := by
  filter_upwards [psi_all, eventually_ge_atTop 1,
    log_small (r := 1/2) (ε := 0.00025) (by norm_num) (by norm_num)] with n h hn hs
  refine ⟨?_,(Chebyshev.theta_le_psi _).trans h.2⟩
  rw [← Real.sqrt_eq_rpow] at hs
  have hp := Chebyshev.psi_sub_theta_le (show (1:ℝ) ≤ n by exact_mod_cast hn)
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ n by positivity), Real.sqrt_nonneg n]

lemma theta_difference {n : ℕ} (hn : 0 < n) :
    (intervalCount n : ℝ) * Real.log n ≤ Chebyshev.theta (2*n:ℕ) - Chebyshev.theta n ∧
    Chebyshev.theta (2*n:ℕ) - Chebyshev.theta n ≤
      (intervalCount n : ℝ) * Real.log (2*n:ℕ) := by
  have hs := Nat.primesLE_mono (show n ≤ 2*n by omega)
  have he : (Nat.primesLE (2*n) \ Nat.primesLE n).card = intervalCount n := by
    rw [card_sdiff_of_subset hs, Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting,intervalCount]
  rw [Chebyshev.theta_eq_sum_primesLE_log,Chebyshev.theta_eq_sum_primesLE_log,
    ← sum_sdiff_eq_sub hs, ← he, ← nsmul_eq_mul, ← nsmul_eq_mul,
    ← sum_const,← sum_const]
  constructor
  · apply sum_le_sum
    intro i hi
    obtain ⟨hp,hx⟩ := mem_sdiff.mp hi
    have hgt : n < i := lt_of_not_ge fun h => hx (Nat.mem_primesLE.mpr
      ⟨h,Nat.prime_of_mem_primesLE hp⟩)
    exact Real.log_le_log (by positivity) (by exact_mod_cast hgt.le)
  · apply sum_le_sum
    intro i hi
    have hp := (mem_sdiff.mp hi).1
    have hpos := (Nat.prime_of_mem_primesLE hp).pos
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_of_mem_primesLE hp)

lemma log_grows : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma F_bounds : ∀ᶠ n : ℕ in atTop,
    0.71 * n ≤ intervalCount n * Real.log n ∧
    intervalCount n * Real.log n ≤ 1.304 * n := by
  filter_upwards [theta_all, (mult_top (by decide : 0 < 2)).eventually theta_all,
    log_grows.eventually (eventually_ge_atTop 50), eventually_ge_atTop 2] with n h h2 hl hn
  have hd := theta_difference (show 0 < n by omega)
  change (50 : ℝ) ≤ Real.log n at hl
  push_cast at h2 hd
  rw [Real.log_mul (by norm_num) (by positivity)] at hd
  have hf : 0 ≤ (intervalCount n : ℝ) := by positivity
  have h3 := mul_le_mul_of_nonneg_left (show 50*Real.log 2 ≤ Real.log n by
    linarith [Real.log_two_lt_d9]) hf
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]

lemma F_separation : ∀ᶠ n : ℕ in atTop, ∀ y : ℕ, 197*n ≤ 100*y → y ≤ 2*n →
    0.066 * n ≤ ((intervalCount y : ℝ) - intervalCount n) * Real.log n := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 F_bounds
  filter_upwards [eventually_ge_atTop (B+2),
    log_grows.eventually (eventually_ge_atTop 50)] with n hn hl
  intro y hy hu
  have h1 := (hB n (by omega)).2
  have h2 := (hB y (by omega)).1
  have hp : 0 < y := by omega
  have hn0 : 0 < n := by omega
  change (50 : ℝ) ≤ Real.log n at hl
  have h3 := Real.log_le_log (by positivity : (0:ℝ) < y)
    (by exact_mod_cast hu : (y:ℝ) ≤ 2*n)
  rw [Real.log_mul (by norm_num) (by positivity)] at h3
  have h4 : (197:ℝ)*n ≤ 100*y := by exact_mod_cast hy
  have h5 := mul_le_mul_of_nonneg_left
    (show Real.log y ≤ 1.02*Real.log n by linarith [Real.log_two_lt_d9])
    (Nat.cast_nonneg (α := ℝ) (intervalCount y))
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma F_upper (n : ℕ) : intervalCount n ≤ n := by
  have h := (lipschitz (Nat.zero_le n)).1
  have h0 : intervalCount 0 = 0 := by decide
  omega

lemma F_grows : Tendsto intervalCount atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [F_bounds, log_small (r := 1) (ε := 0.5/(b+1:ℝ)) (by norm_num)
    (by positivity), eventually_ge_atTop 2] with n h hl hn
  by_contra! hc
  rw [Real.rpow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hl
  have h0 : (0:ℝ) < n := by positivity
  have h1 : (intervalCount n:ℝ) < b+1 := by
    exact_mod_cast (show intervalCount n < b+1 by omega)
  have h2 := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
  nlinarith [mul_le_mul_of_nonneg_right h1.le h2]

lemma K_lower : ∀ᶠ n : ℕ in atTop,
    0.002 * n ≤ ((primesTo (n/100)).card : ℝ) * (Real.log n)^2 := by
  have ht : Tendsto (fun n : ℕ => n/100) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (100*b)] with n hn
    omega
  filter_upwards [ht.eventually F_bounds, (F_grows.comp ht).eventually theta_all,
    (F_grows.comp ht).eventually (eventually_ge_atTop 2), eventually_ge_atTop 200]
    with n hf hh hm hn
  let z := n/100
  have hz : 0 < z := by unfold z; omega
  have hzn : z ≤ n := Nat.div_le_self _ _
  change 2 ≤ intervalCount z at hm
  have hi := F_upper z
  have hs : 0.920 * intervalCount z ≤
      (Nat.primeCounting (intervalCount z):ℝ) * Real.log (intervalCount z) :=
    hh.1.trans (Chebyshev.theta_le_pi_mul_log _)
  have hz' : (n:ℝ) ≤ 200*z := by
    exact_mod_cast (show n ≤ 200*z by unfold z; omega)
  have hl : 0 ≤ Real.log n := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ n by omega))
  have h1 : 0.71 * z ≤ (intervalCount z : ℝ) * Real.log n := by
    apply hf.1.trans
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (by exact_mod_cast hzn)) (by positivity)
  have h2 : 0.920 * intervalCount z ≤ ((primesTo z).card : ℝ) * Real.log n := by
    apply hs.trans
    exact mul_le_mul (by exact_mod_cast many_primes z)
      (Real.log_le_log (by positivity) (by exact_mod_cast hi.trans hzn))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ intervalCount z by omega))) (by positivity)
  have hh' := mul_le_mul_of_nonneg_right h2 hl
  change _ ≤ ((primesTo z).card : ℝ) * (Real.log n)^2
  nlinarith

lemma root_gap (n y : ℕ) (hy : y ≤ 2*n) (hn : 1 ≤ n) :
    (intervalCount y:ℝ) - intervalCount n ≤
      4 * √(n:ℝ) * (↑((intervalCount y).sqrt - (intervalCount n).sqrt : ℕ) + 1) := by
  let u := (intervalCount y).sqrt
  let v := (intervalCount n).sqrt
  have hu : (u:ℝ)^2 ≤ 2 * n := by
    exact_mod_cast (show u^2 ≤ 2*n by
      rw [pow_two]; exact (Nat.sqrt_le _).trans ((F_upper y).trans hy))
  have hv : (v:ℝ)^2 ≤ (intervalCount n:ℝ) := by
    exact_mod_cast (show v^2 ≤ intervalCount n by rw [pow_two]; exact Nat.sqrt_le _)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 := Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)
  have hnn := Real.sqrt_nonneg (n:ℝ)
  have h1 : (u:ℝ) ≤ 2*√(n:ℝ) := by nlinarith
  have h2 : (v:ℝ) ≤ √(n:ℝ) := by
    nlinarith [show (intervalCount n:ℝ) ≤ n by exact_mod_cast F_upper n]
  have h3 : 1 ≤ √(n:ℝ) := by nlinarith
  have hh : (intervalCount y : ℝ) < ((u:ℝ)+1)^2 := by
    exact_mod_cast Nat.lt_succ_sqrt' (intervalCount y)
  have hd : (u:ℝ) + 1 - v ≤ ↑(u-v : ℕ) + (1:ℝ) := by
    have ht : (u:ℝ) ≤ ↑(u-v : ℕ) + (v:ℝ) := by
      exact_mod_cast (show u ≤ u-v+v by omega)
    linarith
  calc
    _ ≤ ((u:ℝ)+1+v)*((u:ℝ)+1-v) := by nlinarith
    _ ≤ ((u:ℝ)+1+v)*(↑(u-v : ℕ) + 1) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma M_lower : ∀ᶠ n : ℕ in atTop, 0.01 * √(n:ℝ) ≤
    ((squaresFrom n (2*n-n/100)).card : ℝ) * Real.log n := by
  filter_upwards [F_separation,log_small (r := 1/2) (ε := 0.005)
    (by norm_num) (by norm_num),eventually_ge_atTop 2] with n h hlog hn
  let y := 2*n-n/100
  have hn' : n ≤ y := by unfold y; omega
  have hy : y ≤ 2*n := Nat.sub_le _ _
  have h1 := h y (by unfold y; omega) hy
  have hl : (0:ℝ) ≤ Real.log n := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ n by omega))
  rw [← Real.sqrt_eq_rpow] at hlog
  have hh : (intervalCount y:ℝ) - intervalCount n ≤
      4 * √(n:ℝ) * ((squaresFrom n y).card + 1 : ℝ) := by
    apply (root_gap n y hy (by omega)).trans
    gcongr
    exact many_squares hn'
  have h2 := h1.trans (mul_le_mul_of_nonneg_right hh hl)
  have h3 := mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg n)
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < √(n:ℝ))).mp
  change _ ≤ _ * ((↑(squaresFrom n y).card : ℝ) * Real.log n)
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)]

lemma rect_est {K M H N T L : ℝ}
    (hN : 0 < N) (hM : 0 < M) (hL : 0 < L)
    (hK : 0.002 * N ≤ K * L^2)
    (hm : 0.01 * √N ≤ M * L)
    (ht : 200000 * T * L^3 ≤ √N)
    (hp : K * M ≤ H * M + 2 * N * T) :
    0.001 * N ≤ H * L^2 := by
  have hq : 2000 * T * L^2 ≤ M := by
    apply (mul_le_mul_iff_left₀ hL).mp
    linarith
  apply (mul_le_mul_iff_left₀ hM).mp
  nlinarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg L),
    mul_le_mul_of_nonneg_right hK hM.le,mul_le_mul_of_nonneg_left hq hN.le]

theorem dyadic_many : ∀ᶠ n : ℕ in atTop, ∀ T : ℕ,
    200000 * T * (Real.log n)^3 ≤ √(n:ℝ) →
    0.001 * n ≤ ((rich n (2*n) T).card : ℝ) * (Real.log n)^2 := by
  filter_upwards [K_lower,M_lower,eventually_ge_atTop 2] with n hk hm hn
  intro T ht
  let y := 2*n-n/100
  let z := n/100
  have h0 : 0 < (n:ℝ) := by positivity
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hp : 0 < ((squaresFrom n y).card : ℝ) := by
    have hmp : 0 < ((squaresFrom n y).card : ℝ) * Real.log n :=
      lt_of_lt_of_le (by positivity) hm
    exact pos_of_mul_pos_left hmp hl.le
  refine rect_est h0 hp hl hk hm ht ?_
  have hh := partition_rect (N := n) (B := 2*n) (y := y) (z := z)
    (by unfold y z; omega) T
  exact_mod_cast hh

theorem dyadic_power : ∀ᶠ n : ℕ in atTop, ∀ T : ℕ,
    T^8 ≤ n → 0.001 * n ≤ ((rich n (2*n) T).card : ℝ) * (Real.log n)^2 := by
  filter_upwards [dyadic_many,log_small (r := 1/8) (ε := 0.01)
    (by norm_num) (by norm_num),eventually_ge_atTop 1] with n h hs hn
  intro T ht
  let r := (n:ℝ)^(1/8:ℝ)
  have hr : 0 ≤ r := by unfold r; positivity
  have ht' : (T:ℝ) ≤ r := by
    have ha : (T:ℝ)^8 ≤ n := by exact_mod_cast ht
    have hb : r^8 = (n:ℝ) := by
      unfold r
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) hr (ha.trans hb.ge)
  have hr4 : r^4 = √(n:ℝ) := by
    unfold r
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (by positivity)]
    norm_num
  apply h T
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  calc
    _ ≤ 200000 * r * (0.01*r)^3 := by gcongr
    _ = 0.2 * r^4 := by ring
    _ ≤ _ := by rw [hr4]; nlinarith [Real.sqrt_nonneg n]

theorem dyadic_hit : ∀ᶠ n : ℕ in atTop, ∀ T : ℕ, T^8 ≤ n →
    ∃ s ∈ Ioc n (2*n), T ≤ a s := by
  filter_upwards [dyadic_power,eventually_ge_atTop 1] with n h hn
  intro T ht
  have hp := h T ht
  have hc : 0 < (rich n (2*n) T).card := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, Nat.cast_zero, zero_mul] at hp
    exact (by positivity : (0:ℝ) < 0.001 * n).not_ge hp
  obtain ⟨s,h1⟩ := card_pos.mp hc
  exact ⟨s,mem_filter.mp h1⟩

lemma upward {l r v : ℕ} (hlr : l ≤ r) (h₁ : intervalCount l < v)
    (h₂ : v ≤ intervalCount r) :
    ∃ i ∈ Ico l r, intervalCount (i+1) = v ∧ intervalCount i + 1 = v := by
  induction r,hlr using Nat.le_induction with
  | base => omega
  | succ r _ ih =>
    rcases lt_or_ge (intervalCount r) v with h|h
    · have := step_bounds r
      exact ⟨r,mem_Ico.mpr ⟨by omega,by omega⟩,by omega, by omega⟩
    · obtain ⟨i,hi,he⟩ := ih h
      exact ⟨i,mem_Ico.mpr ⟨(mem_Ico.mp hi).1, (mem_Ico.mp hi).2.trans r.lt_succ_self⟩,he⟩

def pk (z : ℕ) := (Ico 0 z).filter fun i => leftAt P i = 1
def sm (n y : ℕ) := (Ico n y).filter fun j => leftAt S j = 1

lemma pk_many (z : ℕ) : (intervalCount z).primeCounting ≤ (pk z).card + 1 := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  let A := (intervalCount z).primesLE
  have aux : (A.erase 3).card ≤ (pk z).card := by
    apply card_le_card_of_surjOn (fun i => intervalCount (i+1))
    intro p hp
    obtain ⟨hne,h⟩ := mem_erase.mp hp
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp h
    have h0 : intervalCount 0 = 0 := by decide
    obtain ⟨i,hi,h1,h2⟩ := upward (Nat.zero_le z) (by rw [h0]; exact hp.pos : intervalCount 0 < p) hle
    have hn : ¬(intervalCount i).Prime := by
      intro hc
      have hc' := hc.eq_two_or_odd
      have := hc.two_le
      have hp' := hp.eq_two_or_odd
      omega
    refine ⟨i,mem_filter.mpr ⟨hi,?_⟩,h1⟩
    simp [leftAt,P,h1,hp,hn]
  have : A.card ≤ (A.erase 3).card + 1 := by
    by_cases h : 3 ∈ A
    · rw [card_erase_of_mem h]; omega
    · simp [erase_eq_of_notMem h]
  exact this.trans (Nat.add_le_add_right aux _)

lemma sm_many {n y : ℕ} (h : n ≤ y) (hn : 0 < intervalCount n) :
    (intervalCount y).sqrt - (intervalCount n).sqrt ≤ (sm n y).card := by
  rw [← Nat.card_Ioc]
  apply card_le_card_of_surjOn (fun i => (intervalCount (i+1)).sqrt)
  intro u hu
  obtain ⟨hu₁,hu₂⟩ := mem_Ioc.mp hu
  obtain ⟨i,hi,h1,h2⟩ := upward h (Nat.sqrt_lt.mp hu₁) (Nat.le_sqrt.mp hu₂)
  have hu3 := Nat.sqrt_lt.mp hu₁
  have hn' : ¬ IsSquare (intervalCount i) := by
    rintro ⟨v,he⟩
    rcases le_or_gt u v with hh|hh
    · have := Nat.mul_le_mul hh hh
      omega
    · have := Nat.mul_le_mul (Nat.succ_le_of_lt hh) (Nat.succ_le_of_lt hh)
      nlinarith
  have hs : IsSquare (intervalCount (i+1)) := ⟨u,h1⟩
  refine ⟨i,mem_filter.mpr ⟨hi,?_⟩,?_⟩
  · simp [leftAt,S,hs,hn']
  · simp only [h1,Nat.sqrt_eq]

lemma pk_lower : ∀ᶠ n : ℕ in atTop,
    0.002 * n ≤ ((pk (n/100)).card : ℝ) * (Real.log n)^2 := by
  have ht : Tendsto (fun n : ℕ => n/100) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (100*b)] with n hn
    omega
  filter_upwards [log_small (r := 1/2) (ε := 0.01) (by norm_num) (by norm_num),ht.eventually F_bounds, (F_grows.comp ht).eventually theta_all,
    (F_grows.comp ht).eventually (eventually_ge_atTop 2), eventually_ge_atTop 200]
    with n hsmall hf hh hm hn
  let z := n/100
  have hz : 0 < z := by unfold z; omega
  have hzn : z ≤ n := Nat.div_le_self _ _
  change 2 ≤ intervalCount z at hm
  have hi := F_upper z
  have hs : 0.920 * intervalCount z ≤
      (Nat.primeCounting (intervalCount z):ℝ) * Real.log (intervalCount z) :=
    hh.1.trans (Chebyshev.theta_le_pi_mul_log _)
  have hz' : (n:ℝ) ≤ 200*z := by
    exact_mod_cast (show n ≤ 200*z by unfold z; omega)
  have hl : 0 ≤ Real.log n := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ n by omega))
  have h1 : 0.71 * z ≤ (intervalCount z : ℝ) * Real.log n := by
    apply hf.1.trans
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (by exact_mod_cast hzn)) (by positivity)
  have h2 : 0.920 * intervalCount z ≤ (((pk z).card + 1 : ℕ) : ℝ) * Real.log n := by
    apply hs.trans
    exact mul_le_mul (by exact_mod_cast pk_many z)
      (Real.log_le_log (by positivity) (by exact_mod_cast hi.trans hzn))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ intervalCount z by omega))) (by positivity)
  have hh' := mul_le_mul_of_nonneg_right h2 hl
  change _ ≤ ((pk z).card : ℝ) * (Real.log n)^2
  rw [← Real.sqrt_eq_rpow] at hsmall
  push_cast at hh'
  have hls := pow_le_pow_left₀ hl hsmall 2
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ))] at hls
  nlinarith

lemma sm_lower : ∀ᶠ n : ℕ in atTop, 0.01 * √(n:ℝ) ≤
    ((sm n (2*n-n/100)).card : ℝ) * Real.log n := by
  filter_upwards [F_grows.eventually (eventually_ge_atTop 1), F_separation,log_small (r := 1/2) (ε := 0.005)
    (by norm_num) (by norm_num),eventually_ge_atTop 2] with n hf h hlog hn
  let y := 2*n-n/100
  have hn' : n ≤ y := by unfold y; omega
  have hy : y ≤ 2*n := Nat.sub_le _ _
  have h1 := h y (by unfold y; omega) hy
  have hl : (0:ℝ) ≤ Real.log n := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ n by omega))
  rw [← Real.sqrt_eq_rpow] at hlog
  have hh : (intervalCount y:ℝ) - intervalCount n ≤
      4 * √(n:ℝ) * ((sm n y).card + 1 : ℝ) := by
    apply (root_gap n y hy (by omega)).trans
    gcongr
    exact sm_many hn' hf
  have h2 := h1.trans (mul_le_mul_of_nonneg_right hh hl)
  have h3 := mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg n)
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < √(n:ℝ))).mp
  change _ ≤ _ * ((↑(sm n y).card : ℝ) * Real.log n)
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)]

def startRich (n T : ℕ) := (Ioc n (2*n)).filter fun s => T ≤ starts (s-2)

lemma start_fiber (s z n y : ℕ) :
    ((pk z ×ˢ sm n y).filter (fun p => p.1+p.2+2 = s)).card ≤ starts (s-2) := by
  let Z := (range (s-2+1)).filter fun i =>
    leftAt P i = 1 ∧ leftAt S (s-2-i) = 1
  have h : Z.card ≤ starts (s-2) := by
    rw [starts,conv,card_filter]
    apply sum_le_sum
    intro i _
    split
    · rename_i hx
      rw [hx.1,hx.2]
    · omega
  apply le_trans _ h
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    obtain ⟨hl,hr⟩ := mem_product.mp h1
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), (mem_filter.mp hl).2,
      by rw [show s-2-p.1=p.2 by omega]; exact (mem_filter.mp hr).2⟩
  · intro p hp q hq he
    have h1 := (mem_filter.mp hp).2
    have h2 := (mem_filter.mp hq).2
    exact Prod.ext he (by omega)

lemma starts_rect {n y z : ℕ} (hb : z+y ≤ 2*n) (T : ℕ) :
    (pk z).card * (sm n y).card ≤ (startRich n T).card * (sm n y).card + 2*n*T := by
  let pairs := pk z ×ˢ sm n y
  let fiber := fun s => pairs.filter fun p => p.1+p.2+2 = s
  have total : ∑ s ∈ Ioc n (2*n), (fiber s).card = pairs.card := by
    unfold fiber
    rw [sum_card_fiberwise_eq_card_filter pairs _ (fun p => p.1 + p.2 + 2)]
    congr 1
    apply filter_true_of_mem
    intro p hp
    obtain ⟨hk, hm⟩ := mem_product.mp hp
    obtain ⟨_,h1⟩ := mem_Ico.mp (mem_filter.mp hk).1
    obtain ⟨h2,h3⟩ := mem_Ico.mp (mem_filter.mp hm).1
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have bound (s : ℕ) : (fiber s).card ≤
      (if T ≤ starts (s-2) then (sm n y).card else 0) + T := by
    split
    · apply Nat.le_add_right_of_le
      apply card_le_card_of_injOn Prod.snd
      · exact fun p hp => (mem_product.mp (mem_filter.mp hp).1).2
      · intro p hp q hq he
        have h1 := (mem_filter.mp hp).2
        have h2 := (mem_filter.mp hq).2
        exact Prod.ext (by omega) he
    · exact (start_fiber s z n y).trans (by omega)
  rw [← card_product, ← total]
  apply (sum_le_sum (fun s _ => bound s)).trans
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, Nat.card_Ioc, smul_eq_mul, smul_eq_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right T (Nat.sub_le _ _)) _

theorem dyadic_start_many : ∀ᶠ n : ℕ in atTop, ∀ T : ℕ,
    200000 * T * (Real.log n)^3 ≤ √(n:ℝ) →
    0.001 * n ≤ ((startRich n T).card : ℝ) * (Real.log n)^2 := by
  filter_upwards [pk_lower,sm_lower,eventually_ge_atTop 2] with n hk hm hn
  intro T ht
  let y := 2*n-n/100
  let z := n/100
  have h0 : 0 < (n:ℝ) := by positivity
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hp : 0 < ((sm n y).card : ℝ) := by
    have hmp : 0 < ((sm n y).card : ℝ) * Real.log n :=
      lt_of_lt_of_le (by positivity) hm
    exact pos_of_mul_pos_left hmp hl.le
  refine rect_est h0 hp hl hk hm ht ?_
  have hh := starts_rect (n := n) (y := y) (z := z)
    (by unfold y z; omega) T
  exact_mod_cast hh

theorem dyadic_start_power : ∀ᶠ n : ℕ in atTop, ∀ T : ℕ,
    T^8 ≤ n → 0.001 * n ≤ ((startRich n T).card : ℝ) * (Real.log n)^2 := by
  filter_upwards [dyadic_start_many,log_small (r := 1/8) (ε := 0.01)
    (by norm_num) (by norm_num),eventually_ge_atTop 1] with n h hs hn
  intro T ht
  let r := (n:ℝ)^(1/8:ℝ)
  have hr : 0 ≤ r := by unfold r; positivity
  have ht' : (T:ℝ) ≤ r := by
    have ha : (T:ℝ)^8 ≤ n := by exact_mod_cast ht
    have hb : r^8 = (n:ℝ) := by
      unfold r
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) hr (ha.trans hb.ge)
  have hr4 : r^4 = √(n:ℝ) := by
    unfold r
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (by positivity)]
    norm_num
  apply h T
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  calc
    _ ≤ 200000 * r * (0.01*r)^3 := by gcongr
    _ = 0.2 * r^4 := by ring
    _ ≤ _ := by rw [hr4]; nlinarith [Real.sqrt_nonneg n]

theorem dyadic_start_hit : ∀ᶠ n : ℕ in atTop, ∀ T : ℕ, T^8 ≤ n →
    ∃ s ∈ Ioc n (2*n), T ≤ starts (s-2) := by
  filter_upwards [dyadic_start_power,eventually_ge_atTop 1] with n h hn
  intro T ht
  have hp := h T ht
  have hc : 0 < (startRich n T).card := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, Nat.cast_zero, zero_mul] at hp
    exact (by positivity : (0:ℝ) < 0.001 * n).not_ge hp
  obtain ⟨s,h1⟩ := card_pos.mp hc
  exact ⟨s,mem_filter.mp h1⟩

lemma run_balance {b c : ℕ} (h : b ≤ c) :
    runs c + ∑ i ∈ Ico b c, ends i = runs b + ∑ i ∈ Ico b c, starts i := by
  have he := runs_sum c
  rw [← sum_range_add_sum_Ico ends h,← sum_range_add_sum_Ico starts h] at he
  have := runs_sum b
  omega

theorem valley :
    ∀ᶠ n : ℕ in atTop, a (n+1) < 2 → ∀ T : ℕ, T^8 ≤ n/2 →
      ∃ l ∈ Ico (n/2) n, ∃ u ∈ Ioc n (2*n+1),
        T + ∑ i ∈ Ico l n, starts i ≤ 1 + ∑ i ∈ Ico l n, ends i ∧
        T + ∑ i ∈ Ico n u, ends i ≤ 1 + ∑ i ∈ Ico n u, starts i := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp dyadic_start_hit
  filter_upwards [eventually_ge_atTop (2*B+4)] with n hn
  intro ha T ht
  obtain ⟨s,hs,hs'⟩ := hB (n/2) (by omega) T ht
  obtain ⟨t,ht',htt⟩ := hB (n+1) (by omega) T (by omega)
  rw [mem_Ioc] at hs ht'
  have hs1 := hs'.trans (starts_le _)
  have ht1 := htt.trans (starts_le _)
  rw [show s-2+1=s-1 by omega] at hs1
  rw [show t-2+1=t-1 by omega] at ht1
  refine ⟨s-1,mem_Ico.mpr ⟨by omega,by omega⟩, t-1,mem_Ioc.mpr ⟨by omega,by omega⟩,?_⟩
  rw [runs_count] at ha
  have h1 := run_balance (show s-1 ≤ n by omega)
  have h2 := run_balance (show n ≤ t-1 by omega)
  omega

end
end Local
end A239430

open OMA.S_oeis_a239430
namespace A239430.Record
open Finset Filter

def fresh (x : ℕ) : Prop := ∀ t < x, intervalCount t < intervalCount x

instance (x : ℕ) : Decidable (fresh x) := by unfold fresh; infer_instance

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

def gb (n : ℕ) := (Icc 0 n).filter fun p => p.Prime ∧ (n-p).Prime

lemma both_le (n : ℕ) : (both n).card ≤ a n := by
  apply card_le_card
  intro k hk
  obtain ⟨hi,hp,hs,_⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨hi,hp,hs⟩

theorem both_le_goldbach (n : ℕ) : (both n).card ≤ (gb (2*n-2)).card + 1 := by
  have le : ((both n).erase (n-1)).card ≤ (gb (2*n-2)).card := by
    apply card_le_card_of_injOn (fun k => 2*k-1)
    · intro k hk
      obtain ⟨hne,hk⟩ := mem_erase.mp hk
      obtain ⟨hi,hp,_,h₁,h₂⟩ := mem_filter.mp hk
      rw [mem_Ico] at hi
      have h : 1 < k := by
        by_contra! hk'
        rw [show k=1 by omega] at hp
        exact (by decide : ¬ (intervalCount 1).Prime) hp
      dsimp
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(first_step h h₁).1,?_⟩
      rw [show 2*n-2-(2*k-1)=2*(n-k)-1 by omega]
      exact (first_step (by omega) h₂).1
    · intro j hj k hk h
      dsimp at h
      omega
  by_cases h : n-1 ∈ both n
  · rw [card_erase_of_mem h] at le
    omega
  · rw [erase_eq_of_notMem h] at le
    omega

theorem goldbach_of_records {B : ℕ} (h : ∀ n ≥ B, 2 ≤ (both n).card) :
    ∀ s : ℕ, 2*B ≤ s → Even s → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = s := by
  rintro s hs ⟨x,hx⟩
  have hl := h (x+1) (by omega)
  have hr := both_le_goldbach (x+1)
  rw [show 2*(x+1)-2=s by omega] at hr
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (gb s).card by omega)
  obtain ⟨hi,hp,hq⟩ := mem_filter.mp hp
  exact ⟨p,s-p,hp,hq,Nat.add_sub_of_le (mem_Icc.mp hi).2⟩

lemma ge_level (v : ℕ) : ∃ i, v ≤ intervalCount i :=
  (Local.F_grows.eventually (eventually_ge_atTop v)).exists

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

lemma rs_prime {j : ℕ} (hj : 1 < j) :
    (2*rs j-1).Prime ∧ ¬(rs j).Prime :=
  first_step (lt_of_le_of_lt (rs_pos Nat.zero_lt_one : 1 ≤ rs 1) (rs_mono hj)) (visit_spec _).2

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

theorem composite_probes : ∀ᶠ n : ℕ in atTop, a n < 2 →
    ∃ e : ℕ, ∀ j ∈ probes n, j ≠ e →
      ∃ p : ℕ, p.Prime ∧ p*p ≤ intervalCount (n-rs j) ∧ p ∣ intervalCount (n-rs j) := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (Local.F_grows.eventually (eventually_ge_atTop 2))
  filter_upwards [eventually_ge_atTop (2*B)] with n hn
  intro ha
  have hc := hits_le n
  have he : ∃ e, ∀ j ∈ hits n, j = e := by
    by_cases hh : (hits n).Nonempty
    · obtain ⟨e,he⟩ := hh
      exact ⟨e,fun _ hj => card_le_one.mp (by omega : (hits n).card ≤ 1) _ hj _ he⟩
    · exact ⟨0,fun j hj => (hh ⟨j,hj⟩).elim⟩
  obtain ⟨e,he⟩ := he
  refine ⟨e,?_⟩
  intro j hj hj'
  have hp : ¬ (intervalCount (n-rs j)).Prime :=
    fun h => hj' (he j (mem_filter.mpr ⟨hj,h⟩))
  have hv : 2 ≤ intervalCount (n-rs j) := hB _ (by have := probe_range hj; omega)
  exact ⟨(intervalCount (n-rs j)).minFac,Nat.minFac_prime (by omega),by rw [← sq]; exact Nat.minFac_sq_le_self (by omega) hp,Nat.minFac_dvd _⟩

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

lemma stage_end {n d : ℕ} (hn : 1000000 < n) (hd : n ≤ d*d) :
    stage n d = hits n := by
  ext j
  simp only [stage,hits,mem_filter]
  have ht : j ∈ probes n → 2 ≤ intervalCount (n-rs j) := by
    intro h
    have h1 := probe_range h
    have h2 := explicit_lower (by omega : 32768 ≤ n-rs j)
    have h3 : 1 ≤ (2*(n-rs j)).sqrt := Nat.le_sqrt.mpr (by omega)
    omega
  constructor
  · rintro ⟨hj,hp⟩
    refine ⟨hj,?_⟩
    have hv := ht hj
    by_contra hx
    let x := intervalCount (n-rs j)
    have hm : x.minFac * x.minFac ≤ d*d := by
      rw [← sq]
      exact (Nat.minFac_sq_le_self (by omega) hx).trans
        ((Local.F_upper _).trans ((Nat.sub_le _ _).trans hd))
    have ht : x.minFac ≤ d := by nlinarith
    have hf : x.minFac.Prime := Nat.minFac_prime (by unfold x; omega)
    have hg : x ≤ x.minFac := hp x.minFac ht hf.two_le (Nat.minFac_dvd _)
    have : x=x.minFac := le_antisymm hg (Nat.minFac_le (by unfold x; omega))
    exact hx (show x.Prime from this.symm ▸ hf)
  · rintro ⟨hj,hp⟩
    refine ⟨hj,?_⟩
    intro p _ hp' hx
    exact le_of_eq ((Nat.dvd_prime hp).mp hx |>.resolve_left (by omega)).symm

def Retention (n : ℕ) : Prop :=
  ∀ b : ℕ, (2^b)*(2^b) < n → (stage n (2^b)).card + 2 ≤ 3 * (stage n (2^(b+1))).card

lemma maintain {n : ℕ} (hn : 1000000 < n) (h : Retention n) (b : ℕ) :
    2 ≤ (stage n (2^b)).card := by
  induction b with
  | zero =>
    rw [pow_zero]
    have := start_count hn
    omega
  | succ b ih =>
    rcases lt_or_ge (2^b*2^b) n with hlt|hle
    · have := h b hlt
      omega
    · have h2 : n ≤ 2^(b+1)*2^(b+1) := by rw [pow_succ]; nlinarith
      rwa [stage_end hn h2, ← stage_end hn hle]

theorem two_of_retention {n : ℕ} (hn : 1000000 < n) (h : Retention n) : 2 ≤ a n := by
  have hh := maintain hn h n
  have hg : n ≤ (2^n)*(2^n) :=
    Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (by positivity))
  rw [stage_end hn hg] at hh
  exact hh.trans (hits_le n)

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
  rw [stage_end hn hg] at hh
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

end A239430.Record

open OMA.S_oeis_a239430
namespace A239430.Local
open Finset Filter Real
noncomputable section

def mass (x h : ℕ) : ℝ := ↑(∑ n ∈ Ioc x (x+h), a n)

lemma mass_halves (x h : ℕ) :
    mass x h + mass (x+h) h = mass x (h+h) := by
  unfold mass
  rw [← Nat.cast_add, sum_Ioc_consecutive _ (by omega) (by omega), Nat.add_assoc]

lemma mass_rect {n z y : ℕ} (h : z + y ≤ n+n) :
    (primesTo z).card * (squaresFrom n y).card ≤ ∑ s ∈ Ioc n (n+n), a s := by
  let W (n : ℕ) := (Ico 1 n).filter fun k =>
    (intervalCount k).Prime ∧ IsSquare (intervalCount (n-k))
  change (primesTo z).card * (squaresFrom n y).card ≤ ∑ s ∈ Ioc n (n+n), (W s).card
  rw [← card_product, ← card_sigma]
  apply card_le_card_of_injOn (fun p : ℕ × ℕ => (⟨p.1+p.2,p.1⟩ : Σ _ : ℕ, ℕ))
  · rintro ⟨k,m⟩ hp
    obtain ⟨hk,hm⟩ := mem_product.mp hp
    obtain ⟨hk,hpk⟩ := mem_filter.mp hk
    obtain ⟨hm,hsm⟩ := mem_filter.mp hm
    rw [mem_Ioc] at hk hm
    apply mem_sigma.mpr
    refine ⟨mem_Ioc.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
      mem_filter.mpr ⟨mem_Ico.mpr ⟨by dsimp; omega, by dsimp; omega⟩,hpk,?_⟩⟩
    simpa using hsm
  · rintro ⟨k,m⟩ _ ⟨l,j⟩ _ he
    have hsum := congrArg Sigma.fst he
    have hk := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) he
    simp only at hsum hk
    exact Prod.ext hk (by dsimp; omega)

theorem mass_lower : ∀ᶠ n : ℕ in atTop,
    0.00002 * n * √(n:ℝ) ≤ mass n n * (log n)^3 := by
  filter_upwards [K_lower,M_lower,eventually_ge_atTop 2] with n hk hm hn
  have hl := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
  have hcard : ((primesTo (n/100)).card : ℝ) * (squaresFrom n (2*n-n/100)).card ≤ mass n n := by
    unfold mass
    exact_mod_cast mass_rect (n:=n) (z:=n/100) (y:=2*n-n/100) (by omega)
  calc
    _ = (0.002*n) * (0.01*√(n:ℝ)) := by ring
    _ ≤ _ := (mul_le_mul hk hm (by positivity) (by positivity)).trans (by
      convert mul_le_mul_of_nonneg_right hcard (pow_nonneg hl 3) using 1
      ring)

lemma geom_dominates : ∀ᶠ d : ℕ in atTop,
    (11/4:ℝ)^d * d^3 < 0.00002 * 2^d * √((2:ℝ)^d) := by
  have hr : 1 < 2*√2/(11/4:ℝ) := by
    rw [lt_div_iff₀ (by norm_num)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt 3 hr).eventually
    (gt_mem_nhds (show (0:ℝ) < 0.00002 by norm_num))] with d hd
  have hs : √((2:ℝ)^d) = (√2)^d := by
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr
    rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
  change (d:ℝ)^3 / (2*√2/(11/4:ℝ))^d < 0.00002 at hd
  rw [div_pow,div_div_eq_mul_div,div_lt_iff₀ (by positivity),mul_pow] at hd
  rwa [hs,mul_comm ((11/4:ℝ)^d),mul_assoc]

theorem dyadic_mass : ∀ᶠ d : ℕ in atTop, (11/4:ℝ)^d < mass (2^d) (2^d) := by
  have ht : Tendsto (fun d : ℕ => 2^d : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually mass_lower,geom_dominates,eventually_ge_atTop 1]
    with d hm hg hd
  push_cast at hm
  rw [log_pow] at hm
  have hl : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hd' : 0 < (d:ℝ) := by positivity
  have h1 : (d:ℝ) * log 2 ≤ d := mul_le_of_le_one_right hd'.le hl
  have h2 : 0 ≤ mass (2^d) (2^d) := by unfold mass; positivity
  apply (mul_lt_mul_iff_left₀ (by positivity : 0 < (d:ℝ)^3)).mp
  exact hg.trans_le (hm.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h1 3) h2))

def skew (x h s : ℕ) : Prop :=
  (s ≤ x+h ∧ 7*mass x h < 4*mass (x+h) h) ∨
  (x+h < s ∧ 7*mass (x+h) h < 4*mass x h)

theorem skew_of_low {x d s : ℕ} (hs : s ∈ Ioc x (x+2^d))
    (h : (11/4:ℝ)^d < mass x (2^d)) (ha : a s < 2) :
    ∃ j < d, ∃ q : ℕ, let u := x+q*2^(j+1)
      s ∈ Ioc u (u+2^(j+1)) ∧ skew u (2^j) s := by
  induction d generalizing x with
  | zero =>
    rw [mem_Ioc,pow_zero] at hs
    rw [pow_zero,pow_zero,mass,(show Ioc x (x+1) = {x+1} by ext; rw [mem_Ioc,mem_singleton]; omega),sum_singleton,
       show x+1=s by omega] at h
    have h' : 1 < a s := by exact_mod_cast h
    omega
  | succ d ih =>
    by_cases hh : skew x (2^d) s
    · exact ⟨d,by omega,0,by simpa using And.intro hs hh⟩
    rw [mem_Ioc,pow_succ] at hs
    rw [pow_succ,pow_succ,mul_two,← mass_halves] at h
    unfold skew at hh
    rcases le_or_gt s (x+2^d) with hside|hside
    · have hl : 4*mass (x+2^d) (2^d) ≤ 7*mass x (2^d) :=
        le_of_not_gt (fun h => hh (.inl ⟨hside,h⟩))
      obtain ⟨j,hj,q,hq⟩ := ih (x:=x) (mem_Ioc.mpr ⟨hs.1,hside⟩) (by linarith)
      exact ⟨j,by omega,q,hq⟩
    · have hr : 4*mass x (2^d) ≤ 7*mass (x+2^d) (2^d) :=
        le_of_not_gt (fun h => hh (.inr ⟨hside,h⟩))
      obtain ⟨j,hj,q,hq⟩ := ih (x:=x+2^d) (mem_Ioc.mpr ⟨hside,by omega⟩) (by linarith)
      refine ⟨j,by omega,2^(d-(j+1))+q,?_⟩
      have he : x+(2^(d-(j+1))+q)*2^(j+1) = x+2^d+q*2^(j+1) := by
        rw [add_mul,← pow_add,Nat.sub_add_cancel (by omega),Nat.add_assoc]
      dsimp only
      rw [he]
      exact hq

theorem necessary_skew : ∀ᶠ d : ℕ in atTop, ∀ s ∈ Ioc (2^d) (2^(d+1)),
    a s < 2 → ∃ j < d, ∃ q : ℕ, let u := 2^d+q*2^(j+1)
      s ∈ Ioc u (u+2^(j+1)) ∧ skew u (2^j) s := by
  filter_upwards [dyadic_mass] with d hd
  intro s hs ha
  rw [pow_succ,mul_two] at hs
  exact skew_of_low hs hd ha

lemma geom_strong : ∀ᶠ d : ℕ in atTop,
    (451/160:ℝ)^d * d^3 < 0.00001 * 2^d * √((2:ℝ)^d) := by
  have hr : 1 < 2*√2/(451/160:ℝ) := by
    rw [lt_div_iff₀ (by norm_num)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt 3 hr).eventually
    (gt_mem_nhds (show (0:ℝ) < 0.00001 by norm_num))] with d hd
  have hs : √((2:ℝ)^d) = (√2)^d := by
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr
    rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
  change (d:ℝ)^3 / (2*√2/(451/160:ℝ))^d < 0.00001 at hd
  rw [div_pow,div_div_eq_mul_div,div_lt_iff₀ (by positivity),mul_pow] at hd
  rwa [hs,mul_comm ((451/160:ℝ)^d),mul_assoc]

theorem dyadic_strong : ∀ᶠ d : ℕ in atTop, 2 * (451/160:ℝ)^d < mass (2^d) (2^d) := by
  have ht : Tendsto (fun d : ℕ => 2^d : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually mass_lower,geom_strong,eventually_ge_atTop 1]
    with d hm hg hd
  push_cast at hm
  rw [log_pow] at hm
  have hl : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hd' : 0 < (d:ℝ) := by positivity
  have h1 : (d:ℝ) * log 2 ≤ d := mul_le_of_le_one_right hd'.le hl
  have h2 : 0 ≤ mass (2^d) (2^d) := by unfold mass; positivity
  apply (mul_lt_mul_iff_left₀ (by positivity : 0 < (d:ℝ)^3)).mp
  have h3 := hm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 3) h2)
  linarith

def jump (x h s : ℕ) (B : ℝ) : Prop :=
  (s ≤ x+h ∧ 7*mass x h + 3*B*h < 4*mass (x+h) h) ∨
  (x+h < s ∧ 7*mass (x+h) h + 3*B*h < 4*mass x h)

lemma jump_of_low {x d s : ℕ} {B : ℝ} (hs : s ∈ Ioc x (x+2^d))
    (h : 2*B*(11/4:ℝ)^d < mass x (2^d) + B*↑(2^d:ℕ)) (ha : ↑(a s) ≤ B) :
    ∃ j < d, ∃ q : ℕ, let u := x+q*2^(j+1)
      s ∈ Ioc u (u+2^(j+1)) ∧ jump u (2^j) s B := by
  induction d generalizing x with
  | zero =>
    rw [mem_Ioc,pow_zero] at hs
    rw [pow_zero,pow_zero,mass,(show Ioc x (x+1) = {x+1} by ext; rw [mem_Ioc,mem_singleton]; omega),
       sum_singleton,show x+1=s by omega] at h
    push_cast at h
    linarith
  | succ d ih =>
    by_cases hh : jump x (2^d) s B
    · exact ⟨d,by omega,0,by simpa using And.intro hs hh⟩
    rw [mem_Ioc,pow_succ] at hs
    rw [pow_succ,pow_succ,mul_two,← mass_halves,Nat.cast_add] at h
    unfold jump at hh
    rcases le_or_gt s (x+2^d) with hside|hside
    · have hl : 4*mass (x+2^d) (2^d) ≤ 7*mass x (2^d) + 3*B*↑(2^d:ℕ) :=
        le_of_not_gt (fun h => hh (.inl ⟨hside,h⟩))
      obtain ⟨j,hj,q,hq⟩ := ih (x:=x) (mem_Ioc.mpr ⟨hs.1,hside⟩) (by linarith)
      exact ⟨j,by omega,q,hq⟩
    · have hr : 4*mass x (2^d) ≤ 7*mass (x+2^d) (2^d) + 3*B*↑(2^d:ℕ) :=
        le_of_not_gt (fun h => hh (.inr ⟨hside,h⟩))
      obtain ⟨j,hj,q,hq⟩ := ih (x:=x+2^d) (mem_Ioc.mpr ⟨hside,by omega⟩) (by linarith)
      refine ⟨j,by omega,2^(d-(j+1))+q,?_⟩
      have he : x+(2^(d-(j+1))+q)*2^(j+1) = x+2^d+q*2^(j+1) := by
        rw [add_mul,← pow_add,Nat.sub_add_cancel (by omega),Nat.add_assoc]
      dsimp only
      rw [he]
      exact hq

theorem necessary_jump : ∀ᶠ d : ℕ in atTop, ∀ s ∈ Ioc (2^d) (2^(d+1)),
    (a s : ℝ) ≤ (41/40:ℝ)^d → ∃ j < d, ∃ q : ℕ, let u := 2^d+q*2^(j+1)
      s ∈ Ioc u (u+2^(j+1)) ∧ jump u (2^j) s ((41/40:ℝ)^d) := by
  filter_upwards [dyadic_strong] with d hd
  intro s hs ha
  rw [pow_succ,mul_two] at hs
  apply jump_of_low hs _ ha
  rw [mul_assoc,← mul_pow,show (41/40:ℝ)*(11/4)=451/160 by norm_num]
  exact hd.trans_le (le_add_of_nonneg_right (by positivity))

lemma jump_scale (d : ℕ) : (2:ℝ)^d ≤ ((41/40:ℝ)^d)^30 := by
  rw [← pow_mul,mul_comm,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

lemma adjacent_lower (n : ℕ) : joins n ≤ a n := by
  rw [a_eq,split_left,split_right,joins]
  omega

lemma adjacent_upper (n : ℕ) : joins n ≤ a (n+2) := by
  rw [a_eq,conv_left (show P 0 = 0 by decide),conv_right (show S 0 = 0 by decide),
    shift_left,shift_right,joins]
  omega

lemma forward_bound {n T : ℕ} (h : a (n+1) ≤ 1) (j : ℕ)
    (hc : ∀ i ∈ Ico n (n+j), starts i ≤ T) :
    runs (n+j) ≤ 1+j*T ∧ a (n+j+1) ≤ 1+j*(1+j*T) := by
  induction j with
  | zero =>
    have := runs_count n
    simp
    omega
  | succ j ih =>
    obtain ⟨hr,ha⟩ := ih (fun i hi => hc i (by rw [mem_Ico] at *; omega))
    have h1 := hc (n+j) (mem_Ico.mpr ⟨by omega,by omega⟩)
    have h2 := runs_step (n+j)
    have h3 := adjacent_lower (n+j+1)
    have h4 := runs_count (n+j+1)
    rw [← Nat.add_assoc n j 1]
    constructor
    · rw [Nat.succ_mul]; omega
    · nlinarith

lemma backward_bound {n T : ℕ} (h : a (n+1) ≤ 1) (j : ℕ) (hj : j ≤ n)
    (hc : ∀ i ∈ Ico (n-j) n, ends i ≤ T) :
    runs (n-j) ≤ 1+j*T ∧ a (n-j+1) ≤ 1+j*(1+j*T) := by
  induction j with
  | zero =>
    have := runs_count n
    simp
    omega
  | succ j ih =>
    obtain ⟨hr,ha⟩ := ih (by omega) (fun i hi => hc i (by rw [mem_Ico] at hi ⊢; omega))
    have h1 := hc (n-(j+1)) (mem_Ico.mpr ⟨le_rfl,by omega⟩)
    have h2 := runs_step (n-(j+1))
    have h3 := adjacent_upper (n-(j+1))
    have h4 := runs_count (n-(j+1))
    rw [show n-j=n-(j+1)+1 by omega] at hr ha
    constructor
    · rw [Nat.succ_mul]; omega
    · nlinarith

lemma close_bound {n T t : ℕ} (ht : 0 < t) (h : a (n+1) ≤ 1) (hT : 1 ≤ T)
    (hl : n+1 ≤ t+2*T) (hr : t ≤ n+1+2*T)
    (hc : ∀ i ∈ Ico n (n+2*T), starts i ≤ T)
    (he : ∀ i ∈ Ico (n-2*T) n, ends i ≤ T) : a t ≤ 7*T^3 := by
  have bound (j : ℕ) (hj : j ≤ 2*T) : 1+j*(1+j*T) ≤ 7*T^3 := by
    apply le_trans (b := 1+2*T*(1+2*T*T))
    · gcongr
    have hx : T ≤ T^3 := Nat.le_self_pow (by decide) _
    nlinarith
  rcases le_total (n+1) t with h'|h'
  · let j := t-(n+1)
    have hj : j ≤ 2*T := by unfold j; omega
    rw [show t=n+j+1 by unfold j; omega]
    exact (forward_bound (T:=T) h j (fun i hi => hc i (by rw [mem_Ico] at hi ⊢; omega))).2.trans
      (bound j hj)
  · let j := n+1-t
    have hj : j ≤ 2*T := by unfold j; omega
    have hj' : j ≤ n := by unfold j; omega
    rw [show t=n-j+1 by unfold j; omega]
    exact (backward_bound (T:=T) h j hj' (fun i hi => he i (by rw [mem_Ico] at hi ⊢; omega))).2.trans
      (bound j hj)

lemma mass_ceiling {x h L : ℕ} (ha : ∀ t ∈ Ioc x (x+h), a t ≤ L) :
    mass x h ≤ (L:ℝ)*h := by
  unfold mass
  have h1 := sum_le_sum ha
  rw [sum_const,Nat.card_Ioc,(show x+h-x=h by omega),smul_eq_mul,mul_comm] at h1
  exact_mod_cast h1

lemma jump_far {x h n T : ℕ} {B : ℝ} (hT : 1 ≤ T) (hb : 10*(T:ℝ)^3 ≤ B)
    (hs : n+1 ∈ Ioc x (x+(h+h))) (hj : jump x h (n+1) B) (ha : a (n+1) ≤ 1)
    (hc : ∀ i ∈ Ico n (n+2*T), starts i ≤ T)
    (he : ∀ i ∈ Ico (n-2*T) n, ends i ≤ T) : T < h := by
  rw [mem_Ioc] at hs
  by_contra! hh
  have h1 : mass x h ≤ (7*(T:ℝ)^3)*h := by
    convert mass_ceiling (x:=x) (h:=h) (L:=7*T^3)
      (fun t ht => close_bound (by rw [mem_Ioc] at ht; omega) ha hT
        (by rw [mem_Ioc] at ht; omega) (by rw [mem_Ioc] at ht; omega) hc he) using 1
    push_cast
    rfl
  have h2 : mass (x+h) h ≤ (7*(T:ℝ)^3)*h := by
    convert mass_ceiling (x:=x+h) (h:=h) (L:=7*T^3)
      (fun t ht => close_bound (by rw [mem_Ioc] at ht; omega) ha hT
        (by rw [mem_Ioc] at ht; omega) (by rw [mem_Ioc] at ht; omega) hc he) using 1
    push_cast
    rfl
  have h3 : 0 ≤ mass x h := by unfold mass; positivity
  have h4 : 0 ≤ mass (x+h) h := by unfold mass; positivity
  have h5 := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg h)
  have h6 : 0 ≤ (T:ℝ)^3*h := by positivity
  rcases hj with h|h <;> linarith [h.2]

theorem scale_alternative : ∀ᶠ d : ℕ in atTop, ∀ n : ℕ,
    n+1 ∈ Ioc (2^d) (2^(d+1)) → a (n+1) < 2 →
    ∀ T : ℕ, 1 ≤ T → 10*(T:ℝ)^3 ≤ (41/40:ℝ)^d →
      (∃ i ∈ Ico n (n+2*T), T < starts i) ∨
      (∃ i ∈ Ico (n-2*T) n, T < ends i) ∨
      ∃ j < d, T < 2^j ∧ ∃ q : ℕ, let u := 2^d+q*2^(j+1)
        n+1 ∈ Ioc u (u+2^(j+1)) ∧ jump u (2^j) (n+1) ((41/40:ℝ)^d) := by
  filter_upwards [necessary_jump] with d hd
  intro n hs ha T hT hb
  by_cases h1 : ∃ i ∈ Ico n (n+2*T), T < starts i
  · exact .inl h1
  by_cases h2 : ∃ i ∈ Ico (n-2*T) n, T < ends i
  · exact .inr (.inl h2)
  push Not at h1 h2
  have h3 : (a (n+1):ℝ) ≤ 1 := by exact_mod_cast (show a (n+1) ≤ 1 by omega)
  obtain ⟨j,hj,q,hx,hjump⟩ := hd (n+1) hs (h3.trans (one_le_pow₀ (by norm_num)))
  refine .inr (.inr ⟨j,hj,?_,q,hx,hjump⟩)
  apply jump_far hT hb _ hjump (by omega) h1 h2
  rw [← mul_two,← pow_succ]
  exact hx

end
end A239430.Local

open OMA.S_oeis_a239430
namespace A239430.Corners
open Finset

def oddSum (b s : ℕ) :=
  (range (s+1)).filter fun p => 2 < p ∧ p.Prime ∧ 2 < s-b*p ∧ (s-b*p).Prime

def lower (k : ℕ) : Prop := 1 < k ∧ (k+1).Prime
def upper (k : ℕ) : Prop := 1 < k ∧ (2*k+1).Prime
instance (k : ℕ) : Decidable (lower k) := by unfold lower; infer_instance
instance (k : ℕ) : Decidable (upper k) := by unfold upper; infer_instance

def shape (f g : ℕ → Prop) [DecidablePred f] [DecidablePred g] (s : ℕ) :=
  (range (s+1)).filter fun i => f i ∧ g (s-i)

lemma lower_lower (s : ℕ) :
    (shape lower lower s).card ≤ (oddSum 1 (s+2)).card := by
  apply card_le_card_of_injOn (fun i => i+1)
  · intro i hi
    obtain ⟨hi,⟨h1,hp⟩,h2,hq⟩ := mem_filter.mp hi
    rw [mem_range] at hi
    dsimp
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hp,by omega,?_⟩
    rwa [show s+2-1*(i+1)=s-i+1 by omega]
  · intro i _ j _ he
    dsimp at he
    omega

lemma upper_upper (s : ℕ) :
    (shape upper upper s).card ≤ (oddSum 1 (2*s+2)).card := by
  apply card_le_card_of_injOn (fun i => 2*i+1)
  · intro i hi
    obtain ⟨hi,⟨h1,hp⟩,h2,hq⟩ := mem_filter.mp hi
    rw [mem_range] at hi
    dsimp
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hp,by omega,?_⟩
    rwa [show 2*s+2-1*(2*i+1)=2*(s-i)+1 by omega]
  · intro i _ j _ he
    dsimp at he
    omega

lemma lower_upper (s : ℕ) :
    (shape lower upper s).card ≤ (oddSum 2 (2*s+3)).card := by
  apply card_le_card_of_injOn (fun i => i+1)
  · intro i hi
    obtain ⟨hi,⟨h1,hp⟩,h2,hq⟩ := mem_filter.mp hi
    rw [mem_range] at hi
    dsimp
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hp,by omega,?_⟩
    rwa [show 2*s+3-2*(i+1)=2*(s-i)+1 by omega]
  · intro i _ j _ he
    dsimp at he
    omega

lemma upper_lower (s : ℕ) :
    (shape upper lower s).card ≤ (oddSum 2 (2*s+3)).card := by
  apply card_le_card_of_injOn (fun i => (s-i)+1)
  · intro i hi
    obtain ⟨hi,⟨h1,hp⟩,h2,hq⟩ := mem_filter.mp hi
    rw [mem_range] at hi
    dsimp
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hq,by omega,?_⟩
    rwa [show 2*s+3-2*(s-i+1)=2*i+1 by omega]
  · intro i hi j hj he
    have := mem_range.mp (mem_filter.mp hi).1
    have := mem_range.mp (mem_filter.mp hj).1
    dsimp at he
    omega

lemma odd_empty {s : ℕ} (hs : s%2=1) : oddSum 1 s = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨hi,hp',h1,hq',h2⟩ := mem_filter.mp hp
  rw [mem_range] at hi
  have := h1.eq_two_or_odd
  have := h2.eq_two_or_odd
  omega

lemma prime_change {k : ℕ} (hk : 1 < k) (he : intervalCount k ≠ intervalCount (k+1)) :
    lower k ∨ upper k :=
  (changes (by omega) he).elim (fun h => .inl ⟨hk,h.1⟩) (fun h => .inr ⟨hk,h.2⟩)

lemma p_change {k : ℕ} (h : P k ≠ P (k+1)) : lower k ∨ upper k := by
  have hk : 1 < k := by
    by_contra! hv
    interval_cases k <;> exact (h (by decide)).elim
  apply prime_change hk
  intro e
  apply h
  rw [P,P,e]

lemma s_change {k : ℕ} (h : S k ≠ S (k+1)) : k=0 ∨ lower k ∨ upper k := by
  by_cases h0 : k=0
  · exact .inl h0
  have hk : 1 < k := by
    by_contra! hv
    rw [show k=1 by omega] at h
    exact (h (by decide)).elim
  right
  apply prime_change hk
  intro e
  apply h
  simp [S,show 0<k by omega,e]

def amount (s : ℕ) := (oddSum 1 (s+2)).card + (oddSum 1 (2*s+2)).card +
  2*(oddSum 2 (2*s+3)).card

def simultaneous (s : ℕ) := (range (s+1)).filter fun i =>
  P i ≠ P (i+1) ∧ S (s-i) ≠ S (s-i+1)

lemma change_count (s : ℕ) : (simultaneous s).card ≤ amount s + 1 := by
  have h : simultaneous s ⊆
      shape lower lower s ∪ shape upper upper s ∪ shape lower upper s ∪
      shape upper lower s ∪ {s} := by
    intro i hi
    obtain ⟨hi,hp,hs⟩ := mem_filter.mp hi
    rw [mem_range] at hi
    rcases s_change hs with h0|hh
    · simp [show i=s by omega]
    simp only [mem_union,mem_singleton,shape,mem_filter,mem_range]
    have := p_change hp
    tauto
  have hl := (card_le_card h).trans (card_union_le _ _)
  let x := shape lower lower s
  let y := shape upper upper s
  let z := shape lower upper s
  let w := shape upper lower s
  have h1 := card_union_le x y
  have h2 := card_union_le (x ∪ y) z
  have h3 := card_union_le (x ∪ y ∪ z) w
  rw [card_singleton] at hl
  have h4 := lower_lower s
  have h5 := upper_upper s
  have h6 := lower_upper s
  have h7 := upper_lower s
  unfold amount
  unfold x y z w at *
  omega

lemma conv_change_bound (f : (ℕ → ℕ) → ℕ → ℕ)
    (h1 : ∀ (a : ℕ → ℕ) (x : ℕ), a x = a (x+1) → f a x = 0)
    (h2 : ∀ (a : ℕ → ℕ) (x : ℕ), f a x ≤ max (a x) (a (x+1))) (s : ℕ) :
    conv (f P) (f S) s ≤ amount s + 1 := by
  apply le_trans _ (change_count s)
  rw [simultaneous,card_filter,conv]
  apply sum_le_sum
  intro i _
  split
  · have hp : f P i ≤ 1 := (h2 P i).trans (by unfold P; split_ifs <;> decide)
    have hs : f S (s-i) ≤ 1 := (h2 S _).trans (by unfold S; split_ifs <;> decide)
    exact Nat.mul_le_mul hp hs
  · rename_i h
    by_cases hp : P i = P (i+1)
    · rw [h1 P _ hp,zero_mul]
    · rw [h1 S _ (by by_contra h'; exact h ⟨hp,h'⟩),mul_zero]

lemma start_amount (n : ℕ) : starts n ≤ amount n + 1 :=
  conv_change_bound leftAt (by intros; unfold leftAt; omega)
    (by intros; unfold leftAt; omega) n

lemma end_amount (n : ℕ) : ends n ≤ amount (n+1) + 1 :=
  conv_change_bound rightAt (by intros; unfold rightAt; omega)
    (by intros; unfold rightAt; omega) (n+1)

open Filter

theorem prime_alternative : ∀ᶠ d : ℕ in atTop, ∀ n : ℕ,
    n+1 ∈ Ioc (2^d) (2^(d+1)) → a (n+1) < 2 →
    ∀ T : ℕ, 1 ≤ T → 10*(T:ℝ)^3 ≤ (41/40:ℝ)^d →
      (∃ u ∈ Ico (n-2*T) (n+2*T), T ≤ amount u) ∨
      ∃ j < d, T < 2^j ∧ ∃ q : ℕ, let u := 2^d+q*2^(j+1)
        n+1 ∈ Ioc u (u+2^(j+1)) ∧ Local.jump u (2^j) (n+1) ((41/40:ℝ)^d) := by
  filter_upwards [Local.scale_alternative] with d hd
  intro n hs ha T ht hb
  rcases hd n hs ha T ht hb with ⟨i,hi,h⟩|⟨i,hi,h⟩|hh
  · rw [mem_Ico] at hi
    have := start_amount i
    exact .inl ⟨i,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
  · rw [mem_Ico] at hi
    have := end_amount i
    exact .inl ⟨i+1,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
  · exact .inr hh

end A239430.Corners

open OMA.S_oeis_a239430
namespace A239430.Record
open Local Finset Filter Real
noncomputable section

def peak (n : ℕ) := (range (n+1)).sup intervalCount

lemma le_peak {t n : ℕ} (h : t ≤ n) : intervalCount t ≤ peak n :=
  le_sup (f:=intervalCount) (mem_range.mpr (by omega))

lemma peak_witness (n : ℕ) : ∃ i ≤ n, intervalCount i = peak n := by
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup (s:=range (n+1))
    (by exact ⟨0,mem_range.mpr (by omega)⟩) intervalCount
  rw [mem_range] at hi
  exact ⟨i,by omega,he.symm⟩

lemma peak_le (n : ℕ) : peak n ≤ n := by
  obtain ⟨i,hi,he⟩ := peak_witness n
  rw [← he]
  exact (F_upper i).trans hi

lemma log_ratio {x y : ℝ} (hx : 0 < x) (h : x ≤ y) (hl : 1 ≤ log x) :
    x * log y ≤ y * log x := by
  have hy := hx.trans_le h
  have hh := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at hh
  have hg := mul_le_mul_of_nonneg_left hh hx.le
  rw [mul_sub x (y/x),mul_div_cancel₀ _ hx.ne'] at hg
  nlinarith

theorem peak_bound : ∀ᶠ n : ℕ in atTop,
    (peak n:ℝ) * log n ≤ 1.304*n := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp
    (F_bounds.and (log_grows.eventually (eventually_ge_atTop 1)))
  filter_upwards [F_grows.eventually (eventually_ge_atTop (B+1))] with n hn
  obtain ⟨i,hi,he⟩ := peak_witness n
  have hl := le_peak (le_refl n)
  have hb : B+1 ≤ i := by have := F_upper i; omega
  have h1 := (hB i (by omega)).1.2
  have h2 : 1 ≤ log (i:ℝ) := (hB i (by omega)).2
  have hi0 : 0 < i := by omega
  have h3 := log_ratio (by positivity) (by exact_mod_cast hi : (i:ℝ) ≤ n) h2
  rw [← he]
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < i)).mp
  nlinarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α:=ℝ) (intervalCount i))]

lemma peak_separation : ∀ᶠ n : ℕ in atTop, ∀ y : ℕ, 197*n ≤ 100*y → y ≤ 2*n →
    0.066 * n ≤ ((intervalCount y : ℝ) - peak n) * Real.log n := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 F_bounds
  filter_upwards [peak_bound,eventually_ge_atTop (B+2),
    log_grows.eventually (eventually_ge_atTop 50)] with n h1 hn hl
  intro y hy hu
  have h2 := (hB y (by omega)).1
  have hp : 0 < y := by omega
  have hn0 : 0 < n := by omega
  change (50 : ℝ) ≤ Real.log n at hl
  have h3 := Real.log_le_log (by positivity : (0:ℝ) < y)
    (by exact_mod_cast hu : (y:ℝ) ≤ 2*n)
  rw [Real.log_mul (by norm_num) (by positivity)] at h3
  have h4 : (197:ℝ)*n ≤ 100*y := by exact_mod_cast hy
  have h5 := mul_le_mul_of_nonneg_left
    (show Real.log y ≤ 1.02*Real.log n by linarith [Real.log_two_lt_d9])
    (Nat.cast_nonneg (α := ℝ) (intervalCount y))
  linarith [Nat.cast_nonneg (α := ℝ) n]

def primeRec (z : ℕ) := (primesTo z).filter fresh
def squareRec (n y : ℕ) := (squaresFrom n y).filter fresh

lemma rec_primes (z : ℕ) : Nat.primeCounting (intervalCount z) ≤ (primeRec z).card := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply card_le_card_of_surjOn intervalCount
  intro v hv
  obtain ⟨hv,hp⟩ := Nat.mem_primesLE.mp hv
  obtain ⟨h1,h2⟩ := visit_spec v
  have h3 : 0 < visit v := hp.pos.trans_le (h1.ge.trans (F_upper _))
  exact ⟨visit v,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨h3,visit_le hv⟩,
    h1.symm ▸ hp⟩,h2⟩,h1⟩

lemma rec_squares (n y : ℕ) :
    (intervalCount y).sqrt - (peak n).sqrt ≤ (squareRec n y).card := by
  rw [← Nat.card_Ioc]
  apply card_le_card_of_surjOn (fun m => (intervalCount m).sqrt)
  intro u hu
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hu
  have hn : n < rs u := by
    by_contra! hn
    have := le_peak hn
    rw [rs_level] at this
    exact (Nat.sqrt_lt.mp hl).not_ge this
  refine ⟨rs u,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn,visit_le (Nat.le_sqrt.mp hh)⟩,
    ⟨u,rs_level u⟩⟩,(visit_spec _).2⟩,?_⟩
  dsimp
  rw [rs_level,Nat.sqrt_eq]

lemma rec_K : ∀ᶠ n : ℕ in atTop,
    0.002 * n ≤ ((primeRec (n/100)).card : ℝ) * (Real.log n)^2 := by
  have ht : Tendsto (fun n : ℕ => n/100) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (100*b)] with n hn
    omega
  filter_upwards [ht.eventually F_bounds, (F_grows.comp ht).eventually theta_all,
    (F_grows.comp ht).eventually (eventually_ge_atTop 2), eventually_ge_atTop 200]
    with n hf hh hm hn
  let z := n/100
  have hz : 0 < z := by unfold z; omega
  have hzn : z ≤ n := Nat.div_le_self _ _
  change 2 ≤ intervalCount z at hm
  have hi := F_upper z
  have hs : 0.920 * intervalCount z ≤
      (Nat.primeCounting (intervalCount z):ℝ) * Real.log (intervalCount z) :=
    hh.1.trans (Chebyshev.theta_le_pi_mul_log _)
  have hz' : (n:ℝ) ≤ 200*z := by
    exact_mod_cast (show n ≤ 200*z by unfold z; omega)
  have hl : 0 ≤ Real.log n := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ n by omega))
  have h1 : 0.71 * z ≤ (intervalCount z : ℝ) * Real.log n := by
    apply hf.1.trans
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (by exact_mod_cast hzn)) (by positivity)
  have h2 : 0.920 * intervalCount z ≤ ((primeRec z).card : ℝ) * Real.log n := by
    apply hs.trans
    exact mul_le_mul (by exact_mod_cast rec_primes z)
      (Real.log_le_log (by positivity) (by exact_mod_cast hi.trans hzn))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ intervalCount z by omega))) (by positivity)
  have hh' := mul_le_mul_of_nonneg_right h2 hl
  change _ ≤ ((primeRec z).card : ℝ) * (Real.log n)^2
  nlinarith

lemma peak_gap (n y : ℕ) (hy : y ≤ 2*n) (hn : 1 ≤ n) :
    (intervalCount y:ℝ) - peak n ≤
      4 * √(n:ℝ) * (↑((intervalCount y).sqrt - (peak n).sqrt : ℕ) + 1) := by
  let u := (intervalCount y).sqrt
  let v := (peak n).sqrt
  have hu : (u:ℝ)^2 ≤ 2 * n := by
    exact_mod_cast (show u^2 ≤ 2*n by
      rw [pow_two]; exact (Nat.sqrt_le _).trans ((F_upper y).trans hy))
  have hv : (v:ℝ)^2 ≤ (peak n:ℝ) := by
    exact_mod_cast (show v^2 ≤ peak n by rw [pow_two]; exact Nat.sqrt_le _)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 := Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)
  have hnn := Real.sqrt_nonneg (n:ℝ)
  have h1 : (u:ℝ) ≤ 2*√(n:ℝ) := by nlinarith
  have h2 : (v:ℝ) ≤ √(n:ℝ) := by
    nlinarith [show (peak n:ℝ) ≤ n by exact_mod_cast peak_le n]
  have h3 : 1 ≤ √(n:ℝ) := by nlinarith
  have hh : (intervalCount y : ℝ) < ((u:ℝ)+1)^2 := by
    exact_mod_cast Nat.lt_succ_sqrt' (intervalCount y)
  have hd : (u:ℝ) + 1 - v ≤ ↑(u-v : ℕ) + (1:ℝ) := by
    have ht : (u:ℝ) ≤ ↑(u-v : ℕ) + (v:ℝ) := by
      exact_mod_cast (show u ≤ u-v+v by omega)
    linarith
  calc
    _ ≤ ((u:ℝ)+1+v)*((u:ℝ)+1-v) := by nlinarith
    _ ≤ ((u:ℝ)+1+v)*(↑(u-v : ℕ) + 1) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma rec_M : ∀ᶠ n : ℕ in atTop, 0.01 * √(n:ℝ) ≤
    ((squareRec n (2*n-n/100)).card : ℝ) * Real.log n := by
  filter_upwards [peak_separation,log_small (r := 1/2) (ε := 0.005)
    (by norm_num) (by norm_num),eventually_ge_atTop 2] with n h hlog hn
  let y := 2*n-n/100
  have hn' : n ≤ y := by unfold y; omega
  have hy : y ≤ 2*n := Nat.sub_le _ _
  have h1 := h y (by unfold y; omega) hy
  have hl : (0:ℝ) ≤ Real.log n := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ n by omega))
  rw [← Real.sqrt_eq_rpow] at hlog
  have hh : (intervalCount y:ℝ) - peak n ≤
      4 * √(n:ℝ) * ((squareRec n y).card + 1 : ℝ) := by
    apply (peak_gap n y hy (by omega)).trans
    gcongr
    exact rec_squares n y
  have h2 := h1.trans (mul_le_mul_of_nonneg_right hh hl)
  have h3 := mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg n)
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < √(n:ℝ))).mp
  change _ ≤ _ * ((↑(squareRec n y).card : ℝ) * Real.log n)
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)]

def recordRich (n B T : ℕ) := (Ioc n B).filter fun s => T ≤ (both s).card

lemma partition_records {N B y z : ℕ} (hb : z+y ≤ B) (T : ℕ) :
    (primeRec z).card * (squareRec N y).card ≤
      (recordRich N B T).card * (squareRec N y).card + B * T := by
  let pairs := primeRec z ×ˢ squareRec N y
  let fiber := fun n => pairs.filter fun p => p.1+p.2 = n
  have total : ∑ n ∈ Ioc N B, (fiber n).card = pairs.card := by
    unfold fiber
    rw [sum_card_fiberwise_eq_card_filter pairs _ (fun p => p.1 + p.2)]
    congr 1
    apply filter_true_of_mem
    intro p hp
    obtain ⟨hk, hm⟩ := mem_product.mp hp
    obtain ⟨_,h1⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hk).1).1
    obtain ⟨h2,h3⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hm).1).1
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have bound (n : ℕ) : (fiber n).card ≤
      (if T ≤ (both n).card then (squareRec N y).card else 0) + T := by
    split
    · apply Nat.le_add_right_of_le
      apply card_le_card_of_injOn Prod.snd
      · exact fun p hp => (mem_product.mp (mem_filter.mp hp).1).2
      · intro p hp q hq he
        have h1 := (mem_filter.mp hp).2
        have h2 := (mem_filter.mp hq).2
        exact Prod.ext (by omega) he
    · rename_i h
      apply le_trans _ (show (both n).card ≤ 0 + T by omega)
      apply card_le_card_of_injOn Prod.fst
      · intro p hp
        obtain ⟨hh,hs⟩ := mem_filter.mp hp
        obtain ⟨h1,h2⟩ := mem_product.mp hh
        obtain ⟨hk,hp'⟩ := mem_filter.mp (mem_filter.mp h1).1
        obtain ⟨hm,hs'⟩ := mem_filter.mp (mem_filter.mp h2).1
        rw [mem_Ioc] at hk hm
        refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hk.1,by omega⟩,hp',?_⟩
        rw [show n-p.1 = p.2 by omega]
        exact ⟨hs',(mem_filter.mp h1).2,(mem_filter.mp h2).2⟩
      · intro p hp q hq he
        have h1 := (mem_filter.mp hp).2
        have h2 := (mem_filter.mp hq).2
        exact Prod.ext he (by omega)
  rw [← card_product, ← total]
  apply (sum_le_sum (fun n _ => bound n)).trans
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, Nat.card_Ioc, smul_eq_mul, smul_eq_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right T (Nat.sub_le _ _)) _

theorem records_many : ∀ᶠ n : ℕ in atTop, ∀ T : ℕ,
    200000 * T * (Real.log n)^3 ≤ √(n:ℝ) →
    0.001 * n ≤ ((recordRich n (2*n) T).card : ℝ) * (Real.log n)^2 := by
  filter_upwards [rec_K,rec_M,eventually_ge_atTop 2] with n hk hm hn
  intro T ht
  let y := 2*n-n/100
  let z := n/100
  have h0 : 0 < (n:ℝ) := by positivity
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hp : 0 < ((squareRec n y).card : ℝ) := by
    have hmp : 0 < ((squareRec n y).card : ℝ) * Real.log n :=
      lt_of_lt_of_le (by positivity) hm
    exact pos_of_mul_pos_left hmp hl.le
  refine rect_est h0 hp hl hk hm ht ?_
  have hh := partition_records (N := n) (B := 2*n) (y := y) (z := z)
    (by unfold y z; omega) T
  exact_mod_cast hh

theorem records_power : ∀ᶠ n : ℕ in atTop, ∀ T : ℕ,
    T^8 ≤ n → 0.001 * n ≤ ((recordRich n (2*n) T).card : ℝ) * (Real.log n)^2 := by
  filter_upwards [records_many,log_small (r := 1/8) (ε := 0.01)
    (by norm_num) (by norm_num),eventually_ge_atTop 1] with n h hs hn
  intro T ht
  let r := (n:ℝ)^(1/8:ℝ)
  have hr : 0 ≤ r := by unfold r; positivity
  have ht' : (T:ℝ) ≤ r := by
    have ha : (T:ℝ)^8 ≤ n := by exact_mod_cast ht
    have hb : r^8 = (n:ℝ) := by
      unfold r
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) hr (ha.trans hb.ge)
  have hr4 : r^4 = √(n:ℝ) := by
    unfold r
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (by positivity)]
    norm_num
  apply h T
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  calc
    _ ≤ 200000 * r * (0.01*r)^3 := by gcongr
    _ = 0.2 * r^4 := by ring
    _ ≤ _ := by rw [hr4]; nlinarith [Real.sqrt_nonneg n]

theorem simultaneous_rich : ∀ᶠ n : ℕ in atTop, ∀ T : ℕ, T^8 ≤ n →
    0.001*n ≤ (((Ioc n (2*n)).filter (fun s =>
      T ≤ a s ∧ T ≤ (gb (2*s-2)).card + 1)).card : ℝ) * (Real.log n)^2 := by
  filter_upwards [records_power] with n h
  intro T ht
  apply (h T ht).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro s hs
  obtain ⟨hs,ht⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨hs, ht.trans (both_le s), ht.trans (both_le_goldbach s)⟩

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

end
end A239430.Record

open OMA.S_oeis_a239430
namespace A239430.Record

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
