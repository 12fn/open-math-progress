import Mathlib

/-!
# Minimum rank of universal diagonal quartics, conditional on A267861

Z.-W. Sun, New conjectures on representations of integers (I), §4,
Problem 4.1 and the first assertion of Conjecture 4.1.
-/

namespace QuarticRank

def extend (b a : ℕ) : ℕ :=
  b ||| (b <<< a) ||| (b <<< (16*a)) ||| (b <<< (81*a)) ||| (b <<< (256*a))

def gap (b : ℕ) : ℕ := (b ^^^ (b+1)).log2

def certify : ℕ → ℕ → ℕ → Bool
  | 0, _, b => decide (gap b ≤ 555) && !(b.testBit (gap b))
  | k+1, lo, b =>
    decide (gap b ≤ 555) && !(b.testBit (gap b)) &&
      (List.range (gap b + 1 - lo)).all fun i =>
        certify k (lo+i) (extend b (lo+i))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem certificate : certify 6 1 1 = true := by decide +kernel

def Rep : List ℕ → ℕ → Prop
  | [], n => n = 0
  | a :: as, n => ∃ x m : ℕ, n = a * x^4 + m ∧ Rep as m

def Reach (b : ℕ) (as : List ℕ) (n : ℕ) : Prop :=
  ∃ p q, n = p + q ∧ b.testBit p = true ∧ Rep as q

lemma shifted {b p : ℕ} (hp : b.testBit p = true) (d : ℕ) :
    (b <<< d).testBit (p + d) = true := by
  simp [Nat.testBit_shiftLeft, hp]

lemma add_term {b p a x : ℕ} (hp : b.testBit p = true)
    (ha : 1 ≤ a) (h : p + a*x^4 ≤ 555) :
    (extend b a).testBit (p + a*x^4) = true := by
  have hx : x ≤ 4 := by
    by_contra! h5
    have h₁ : 625 ≤ x^4 := Nat.pow_le_pow_left h5 4
    have h₂ := Nat.le_mul_of_pos_left (x^4) ha
    omega
  simp only [extend, Nat.testBit_or, Bool.or_eq_true]
  interval_cases x
  · simp [hp]
  · exact Or.inl (Or.inl (Or.inl (Or.inr (by simpa using shifted hp a))))
  · exact Or.inl (Or.inl (Or.inr (by simpa [Nat.mul_comm] using shifted hp (16*a))))
  · exact Or.inl (Or.inr (by simpa [Nat.mul_comm] using shifted hp (81*a)))
  · exact Or.inr (by simpa [Nat.mul_comm] using shifted hp (256*a))

lemma small_zero {as : List ℕ} {lo q : ℕ} (hlo : ∀ a ∈ as, lo ≤ a)
    (hq : q < lo) (hr : Rep as q) : q = 0 := by
  induction as generalizing q with
  | nil => exact hr
  | cons a as ih =>
    obtain ⟨x, m, rfl, hm⟩ := hr
    have ha := hlo a (by simp)
    have hzero := ih (fun y hy => hlo y (by simp [hy])) (show m < lo by omega) hm
    by_cases hx : x = 0
    · simp [hx, hzero]
    · have hpow : 0 < x^4 := pow_pos (Nat.pos_of_ne_zero hx) _
      have := Nat.le_mul_of_pos_right a hpow
      omega

lemma move_head {b a n : ℕ} {as : List ℕ} (ha : 1 ≤ a) (hn : n ≤ 555)
    (hr : Reach b (a :: as) n) : Reach (extend b a) as n := by
  obtain ⟨p, q, e, hp, x, m, f, hm⟩ := hr
  exact ⟨p+a*x^4, m, by omega, add_term hp ha (by omega), hm⟩

lemma certify_sound {k lo b : ℕ} {as : List ℕ} (hc : certify k lo b = true)
    (hpos : 1 ≤ lo) (hlo : ∀ a ∈ as, lo ≤ a) (hs : as.Pairwise (· ≤ ·))
    (hlen : as.length ≤ k) : ∃ n ≤ 555, ¬Reach b as n := by
  induction k generalizing lo b as with
  | zero =>
    have hnil : as = [] := by simpa using hlen
    subst as
    simp only [certify, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    refine ⟨gap b, hc.1, ?_⟩
    rintro ⟨p, q, he, hp, hq⟩
    change q = 0 at hq
    have heq : p = gap b := by omega
    rw [heq, hc.2] at hp
    contradiction
  | succ k ih =>
    rw [certify, Bool.and_eq_true, List.all_eq_true] at hc
    have hgap : gap b ≤ 555 ∧ b.testBit (gap b) = false := by simpa using hc.1
    by_cases hbig : ∀ a ∈ as, gap b + 1 ≤ a
    · refine ⟨gap b, hgap.1, ?_⟩
      rintro ⟨p, q, he, hp, hq⟩
      have := small_zero hbig (show q < gap b + 1 by omega) hq
      have heq : p = gap b := by omega
      rw [heq, hgap.2] at hp
      contradiction
    cases as with
    | nil => simp at hbig
    | cons a as =>
      simp only [List.length_cons] at hlen
      have ha := hlo a (by simp)
      obtain ⟨ht, hs'⟩ := List.pairwise_cons.mp hs
      have hag : a ≤ gap b := by
        by_contra! h
        exact hbig (List.forall_mem_cons.mpr ⟨h, fun x hx => le_trans h (ht x hx)⟩)
      have hnext := hc.2 (a-lo) (List.mem_range.mpr (by omega))
      rw [Nat.add_sub_of_le ha] at hnext
      obtain ⟨n, hn, hmiss⟩ := ih hnext (le_trans hpos ha) ht hs' (by omega)
      exact ⟨n, hn, fun hr => hmiss (move_head (le_trans hpos ha) hn hr)⟩

lemma perm_rep {as bs : List ℕ} (h : as.Perm bs) {n : ℕ} (hr : Rep as n) :
    Rep bs n := by
  induction h generalizing n with
  | nil => exact hr
  | cons a _ ih =>
    obtain ⟨x, m, he, hm⟩ := hr
    exact ⟨x, m, he, ih hm⟩
  | swap a b cs =>
    obtain ⟨x, m, he, y, j, hf, hj⟩ := hr
    exact ⟨y, b*x^4+j, by omega, x, j, rfl, hj⟩
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hr)

theorem six_misses (as : List ℕ) (ha : ∀ a ∈ as, 1 ≤ a) (hl : as.length ≤ 6) :
    ∃ n ≤ 555, ¬Rep as n := by
  let cmp := fun a b : ℕ => decide (a ≤ b)
  have hp := List.mergeSort_perm as cmp
  have hs : (as.mergeSort cmp).Pairwise (· ≤ ·) := by
    have ht : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true := by
      simp [cmp]
      omega
    have ht' : ∀ a b, (cmp a b || cmp b a) = true := by
      simp [cmp]
      omega
    simpa [cmp] using List.pairwise_mergeSort ht ht' as
  obtain ⟨n, hn, hmiss⟩ := certify_sound certificate (by decide)
    (fun a h => ha a (hp.mem_iff.mp h)) hs (hp.length_eq.trans_le hl)
  exact ⟨n, hn, fun hr =>
    hmiss ⟨0, n, by simp, Nat.testBit_one_zero, perm_rep hp.symm hr⟩⟩

def Universal (as : List ℕ) : Prop :=
  (∀ a ∈ as, 1 ≤ a) ∧ ∀ n, Rep as n

theorem rank_lower {as : List ℕ} (hu : Universal as) : 7 ≤ as.length := by
  by_contra! h
  obtain ⟨n, _, hn⟩ := six_misses as hu.1 (by omega)
  exact hn (hu.2 n)

def Target : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ t u v w x y z : ℕ,
    t ≤ 1 ∧ u ≤ v ∧ 0 < v ∧
      n = 2 * t + u ^ 4 + v ^ 4 + 2 * w ^ 4 + 3 * x ^ 4 + 4 * y ^ 4 + 6 * z ^ 4

theorem seven_universal (h : Target) : Universal [1,1,2,2,3,4,6] := by
  refine ⟨by simp, fun n => ?_⟩
  by_cases hn : n = 0
  · subst n
    exact ⟨0, 0, rfl, 0, 0, rfl, 0, 0, rfl, 0, 0, rfl, 0, 0, rfl,
      0, 0, rfl, 0, 0, rfl, rfl⟩
  obtain ⟨t,u,v,w,x,y,z,ht,_,_,he⟩ := h n (by omega)
  have ht4 : t^4 = t := by interval_cases t <;> rfl
  refine ⟨u, v^4 + 2*t^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4, by omega,
    v, 2*t^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4, by omega,
    t, 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4, by omega,
    w, 3*x^4 + 4*y^4 + 6*z^4, by omega,
    x, 4*y^4 + 6*z^4, by omega,
    y, 6*z^4, rfl, z, 0, rfl, rfl⟩

lemma prepend_units {k m : ℕ} (hr : Rep (List.replicate k 1) m) (x a : ℕ) :
    Rep (List.replicate (a+k) 1) (a*x^4+m) := by
  induction a with
  | zero => simpa using hr
  | succ a ih =>
    rw [Nat.succ_add, List.replicate_succ]
    exact ⟨x, a*x^4+m, by ring, ih⟩

lemma expand_units {as : List ℕ} {n : ℕ} (hr : Rep as n) :
    Rep (List.replicate as.sum 1) n := by
  induction as generalizing n with
  | nil => exact hr
  | cons a as ih =>
    obtain ⟨x,m,rfl,hm⟩ := hr
    exact prepend_units (ih hm) x a

lemma small_units {k n : ℕ} (hr : Rep (List.replicate k 1) n) (hn : n ≤ 79) :
    ∃ i j : ℕ, n = i + 16*j ∧ i + j ≤ k := by
  induction k generalizing n with
  | zero =>
    change n = 0 at hr
    exact ⟨0, 0, hr, le_rfl⟩
  | succ k ih =>
    rw [List.replicate_succ] at hr
    obtain ⟨x, m, he, hm⟩ := hr
    have hx : x ≤ 2 := by
      by_contra! h
      have h81 : 81 ≤ x^4 := Nat.pow_le_pow_left h 4
      omega
    obtain ⟨i,j,he',hl⟩ := ih hm (by omega)
    interval_cases x <;> norm_num at he
    · exact ⟨i,j, by omega, by omega⟩
    · exact ⟨i+1,j, by omega, by omega⟩
    · exact ⟨i,j+1, by omega, by omega⟩

def unitRanks : Set ℕ := {k | ∀ n, Rep (List.replicate k 1) n}
def ranks : Set ℕ := {k | ∃ as : List ℕ, as.length = k ∧ Universal as}
def ranksWithSum (g : ℕ) : Set ℕ :=
  {k | ∃ as : List ℕ, as.length = k ∧ as.sum = g ∧ Universal as}

/-- A267861 implies g(4) = 19 and both minima in Sun's Problem 4.1 at k = 4. -/
theorem sun_four_of_target (h : Target) :
    IsLeast unitRanks 19 ∧ IsLeast ranks 7 ∧ IsLeast (ranksWithSum 19) 7 := by
  have hu := seven_universal h
  refine ⟨⟨fun n => expand_units (hu.2 n), ?_⟩,
    ⟨⟨_, rfl, hu⟩, ?_⟩, ⟨⟨_, rfl, rfl, hu⟩, ?_⟩⟩
  · intro k hk
    obtain ⟨i,j,he,hl⟩ := small_units (hk 79) le_rfl
    omega
  · rintro k ⟨as,rfl,ha⟩
    exact rank_lower ha
  · rintro k ⟨as,rfl,_,ha⟩
    exact rank_lower ha

end QuarticRank

