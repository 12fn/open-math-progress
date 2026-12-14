import OMAStatements.S_oeis_a270516

-- Problem: A270516: Number of ordered ways to write n = x^3*(x+1) + y*(y+1)/2 + z*(3z+2), where x and y are nonnegative integers, and z is an integer.
-- Upstream: formal-conjectures statements/oeis-a270516.lean:0 (declaration OMA.S_oeis_a270516.main)

-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_oeis_a270516

def Q (x : ℕ) := x ^ 3 * (x + 1)
def T (y : ℕ) := y * (y + 1) / 2
def R (z : ℤ) := (z * (3 * z + 2)).toNat

lemma z_bounds (z : ℤ) : z ≤ z * (3 * z + 2) ∧ -z ≤ z * (3 * z + 2) := by
  rcases le_or_gt 0 z with hz | hz
  · constructor <;> nlinarith
  · have : z ≤ -1 := by omega
    constructor <;> nlinarith

lemma cast_R (z : ℤ) : (R z : ℤ) = z * (3 * z + 2) := by
  have := z_bounds z
  exact Int.toNat_of_nonneg (by omega)

lemma mem_reps_iff (n x y : ℕ) (z : ℤ) :
    (x, y, z) ∈ reps n ↔ n = Q x + T y + R z := by
  change (n : ℤ) = ((Q x + T y : ℕ) : ℤ) + z * (3 * z + 2) ↔ _
  rw [← cast_R, ← Nat.cast_add, Nat.cast_inj]

lemma reps_finite (n : ℕ) : (reps n).Finite := by
  refine ((Set.finite_Iic n).prod
    ((Set.finite_Iic n).prod (Set.finite_Icc (-(n : ℤ)) (n : ℤ)))).subset ?_
  rintro ⟨x, y, z⟩ h
  rw [mem_reps_iff] at h
  have hx : x ≤ Q x := (Nat.le_pow (by decide : 0 < 3)).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos x))
  have hy : y ≤ T y := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
    nlinarith [Nat.mul_le_mul_left y (show 1 ≤ y + 1 by omega)]
  have hz := z_bounds z
  rw [← cast_R] at hz
  change x ≤ n ∧ y ≤ n ∧ -(n : ℤ) ≤ z ∧ z ≤ (n : ℤ)
  omega

lemma small_bounds {n x y : ℕ} {z : ℤ} (hn : n ≤ 78610) (h : (x, y, z) ∈ reps n) :
    x < 17 ∧ y < 397 ∧ -162 ≤ z ∧ z ≤ 162 := by
  rw [mem_reps_iff] at h
  have hx : x < 17 := by
    by_contra! hx
    have : Q 17 ≤ Q x := Nat.mul_le_mul (Nat.pow_le_pow_left hx 3) (by omega)
    have : 88434 ≤ Q x := this
    omega
  have hy : y < 397 := by
    by_contra! hy
    have : T 397 ≤ T y := Nat.div_le_div_right (Nat.mul_le_mul hy (by omega))
    have : 79003 ≤ T y := this
    omega
  have hz : (R z : ℤ) ≤ 78610 := by omega
  rw [cast_R] at hz
  refine ⟨hx, hy, ?_, ?_⟩
  · by_contra! hh
    have : z ≤ -163 := by omega
    nlinarith
  · by_contra! hh
    nlinarith

/-- The first bit vector marks nonempty fibres, the second fibres of size at least two. -/
abbrev Masks := ℕ × ℕ

def merge (p q : Masks) : Masks :=
  (p.1 ||| q.1, p.2 ||| q.2 ||| (p.1 &&& q.1))

def shift (p : Masks) (k : ℕ) : Masks := (p.1 <<< k, p.2 <<< k)

def collect (f : ℕ → Masks) : ℕ → Masks
  | 0 => (0, 0)
  | k + 1 => merge (collect f k) (f k)

def zbox (r : ℕ) : Masks :=
  collect (fun i => ((1 : ℕ) <<< R ((i : ℤ) - r), 0)) (2*r+1)
def ybox (r y : ℕ) : Masks := collect (fun i => shift (zbox r) (T i)) y
def box (r y x : ℕ) : Masks := collect (fun i => shift (ybox r y) (Q i)) x
def xm : Masks := box 162 397 17

def exceptions : ℕ :=
  1 <<< 2205 ||| 1 <<< 2259 ||| 1 <<< 3556 ||| 1 <<< 4107 |||
  1 <<< 4337 ||| 1 <<< 5387 ||| 1 <<< 9331 ||| 1 <<< 16561 |||
  1 <<< 22237 ||| 1 <<< 27569 ||| 1 <<< 63947 ||| 1 <<< 78610

def low (k : ℕ) := ((1 : ℕ) <<< k) - 1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
lemma certificate :
    xm.1 &&& low 78611 = low 78611 ∧
    (xm.2 ||| low 1429) &&& low 78611 = low 78611 ^^^ exceptions := by
  decide +kernel

variable {α : Type}

def Valid (p : Masks) (n : ℕ) (S : α → Prop) : Prop :=
  (p.1.testBit n = true ↔ ∃ a, S a) ∧
  (p.2.testBit n = true ↔ ∃ a b, S a ∧ S b ∧ a ≠ b)

lemma Valid.congr {p : Masks} {n : ℕ} {S U : α → Prop} (h : Valid p n S)
    (e : ∀ a, S a ↔ U a) : Valid p n U :=
  (show S = U from funext fun a => propext (e a)) ▸ h

lemma valid_merge {p q : Masks} {n : ℕ} {S U : α → Prop}
    (hp : Valid p n S) (hq : Valid q n U) (hd : ∀ a, S a → U a → False) :
    Valid (merge p q) n (fun a => S a ∨ U a) := by
  simp only [Valid, merge, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true,
    Bool.and_eq_true, hp.1, hp.2, hq.1, hq.2]
  constructor
  · exact exists_or.symm
  constructor
  · rintro ((⟨a,b,ha,hb,hab⟩ | ⟨a,b,ha,hb,hab⟩) | ⟨⟨a,ha⟩,⟨b,hb⟩⟩)
    · exact ⟨a,b,.inl ha,.inl hb,hab⟩
    · exact ⟨a,b,.inr ha,.inr hb,hab⟩
    · exact ⟨a,b,.inl ha,.inr hb,fun e => hd b (e ▸ ha) hb⟩
  · rintro ⟨a,b,ha|ha,hb|hb,hab⟩
    · exact .inl (.inl ⟨a,b,ha,hb,hab⟩)
    · exact .inr ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    · exact .inr ⟨⟨b,hb⟩,⟨a,ha⟩⟩
    · exact .inl (.inr ⟨a,b,ha,hb,hab⟩)

lemma valid_collect {f : ℕ → Masks} {n : ℕ} {S : ℕ → α → Prop}
    (h : ∀ i, Valid (f i) n (S i))
    (hd : ∀ i j a, S i a → S j a → i = j) (k : ℕ) :
    Valid (collect f k) n (fun a => ∃ i < k, S i a) := by
  induction k with
  | zero => simp [collect, Valid]
  | succ k ih =>
    rw [collect]
    refine (valid_merge ih (h k) ?_).congr ?_
    · rintro a ⟨i,hi,ha⟩ hb
      exact hi.ne (hd i k a ha hb)
    · intro a
      constructor
      · rintro (⟨i,hi,ha⟩ | ha)
        · exact ⟨i, by omega, ha⟩
        · exact ⟨k, Nat.lt_succ_self k, ha⟩
      · rintro ⟨i,hi,ha⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
        · exact .inl ⟨i,hlt,ha⟩
        · exact .inr ha

lemma valid_zbox (r n : ℕ) :
    Valid (zbox r) n (fun z : ℤ => -(r : ℤ) ≤ z ∧ z ≤ (r : ℤ) ∧ n = R z) := by
  let S (i : ℕ) (z : ℤ) := z = (i : ℤ) - (r : ℤ) ∧ n = R z
  unfold zbox
  refine (valid_collect (S := S) ?_ ?_ (2*r+1)).congr ?_
  · intro i
    simp [Valid, S, Nat.shiftLeft_eq, Nat.testBit_two_pow, eq_comm]
  · unfold S
    intros
    omega
  · intro z
    unfold S
    constructor
    · rintro ⟨i,hi,hz,he⟩
      exact ⟨by omega,by omega,he⟩
    · rintro ⟨hl,hu,he⟩
      exact ⟨(z + (r : ℤ)).toNat,by omega,by omega,he⟩

lemma valid_shift {p : Masks} {S : α → Prop} {v : α → ℕ}
    (h : ∀ m, Valid p m (fun a => S a ∧ m = v a)) (i k n : ℕ) :
    Valid (shift p k) n
      (fun t : ℕ × α => t.1 = i ∧ S t.2 ∧ n = k + v t.2) := by
  have he (a : α) : n = k + v a ↔ n ≥ k ∧ n - k = v a := by omega
  simp only [Valid, shift, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    (h (n-k)).1, (h (n-k)).2, Prod.exists, he]
  constructor
  · constructor
    · rintro ⟨hle,a,ha,hv⟩
      exact ⟨i,a,rfl,ha,hle,hv⟩
    · rintro ⟨_,a,_,ha,hle,hv⟩
      exact ⟨hle,a,ha,hv⟩
  · constructor
    · rintro ⟨hle,a,b,⟨ha,hv⟩,⟨hb,hw⟩,hab⟩
      exact ⟨i,a,i,b,⟨rfl,ha,hle,hv⟩,⟨rfl,hb,hle,hw⟩,by simpa using hab⟩
    · rintro ⟨j,a,l,b,⟨rfl,ha,hle,hv⟩,⟨rfl,hb,_,hw⟩,hab⟩
      exact ⟨hle,a,b,⟨ha,hv⟩,⟨hb,hw⟩,by simpa using hab⟩

lemma valid_step {p : Masks} {S : α → Prop} {v : α → ℕ}
    (h : ∀ m, Valid p m (fun a => S a ∧ m = v a)) (u : ℕ → ℕ) (k n : ℕ) :
    Valid (collect (fun i => shift p (u i)) k) n
      (fun t : ℕ × α => (t.1 < k ∧ S t.2) ∧ n = u t.1 + v t.2) := by
  refine (valid_collect (fun i => valid_shift h i (u i) n) ?_ k).congr ?_
  · exact fun i j t hi hj => hi.1.symm.trans hj.1
  · rintro ⟨i,a⟩
    simp [and_assoc]

lemma valid_ybox (r y n : ℕ) :
    Valid (ybox r y) n (fun t : ℕ × ℤ =>
      (t.1 < y ∧ -(r : ℤ) ≤ t.2 ∧ t.2 ≤ (r : ℤ)) ∧ n = T t.1 + R t.2) := by
  apply valid_step (S := fun z => -(r : ℤ) ≤ z ∧ z ≤ (r : ℤ)) (v := R)
  intro m
  exact (valid_zbox r m).congr (fun _ => and_assoc.symm)

lemma valid_xm (n : ℕ) (hn : n ≤ 78610) :
    Valid xm n (fun t => t ∈ reps n) := by
  refine (valid_step (S := fun t : ℕ × ℤ => t.1 < 397 ∧ -162 ≤ t.2 ∧ t.2 ≤ 162)
    (v := fun t => T t.1 + R t.2) (valid_ybox 162 397) Q 17 n).congr ?_
  rintro ⟨x,y,z⟩
  constructor
  · rintro ⟨_,he⟩
    exact (mem_reps_iff n x y z).2 (by simpa [add_assoc] using he)
  · intro h
    exact ⟨small_bounds hn h, by simpa [add_assoc] using (mem_reps_iff n x y z).1 h⟩

def listed : Set ℕ :=
  {2205, 2259, 3556, 4107, 4337, 5387, 9331, 16561, 22237, 27569, 63947, 78610}

lemma bit_listed (n : ℕ) : exceptions.testBit n = true ↔ n ∈ listed := by
  simp only [exceptions, listed, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq,
    one_mul, Nat.testBit_two_pow, decide_eq_true_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff, or_assoc]
  simp only [eq_comm]

lemma listed_bounds {n : ℕ} (h : n ∈ listed) : 1428 < n ∧ n ≤ 78610 := by
  simp only [listed, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  omega

lemma bit_low (k n : ℕ) : (low k).testBit n = decide (n < k) := by
  rw [low, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

lemma pos_small {n : ℕ} (hn : n ≤ 78610) : 0 < a n := by
  have h := congrArg (fun p : ℕ => p.testBit n) certificate.1
  have hn' : n < 78611 := by omega
  simp only [Nat.testBit_and, bit_low, decide_eq_true hn', Bool.and_true] at h
  exact (Set.ncard_pos (reps_finite n)).2 ((valid_xm n hn).1.mp h)

lemma unique_small {n : ℕ} (hl : 1428 < n) (hu : n ≤ 78610) :
    a n = 1 ↔ n ∈ listed := by
  have h := congrArg (fun p : ℕ => p.testBit n) certificate.2
  have hn : n < 78611 := by omega
  have hn' : ¬n < 1429 := by omega
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, bit_low, decide_eq_true hn,
    decide_eq_false hn', Bool.and_true, Bool.or_false, Bool.true_xor] at h
  have he : 1 < a n ↔ n ∉ listed := by
    rw [a, Set.one_lt_ncard_iff (reps_finite n), ← (valid_xm n hu).2, h, ← bit_listed]
    simp
  have := pos_small hu
  rw [← not_iff_not, ← he]
  omega

lemma reduce_to_tail (ht : ∀ n : ℕ, 78610 < n → 1 < a n) :
    (∀ n : ℕ, 0 < a n) ∧ {n : ℕ | 1428 < n ∧ a n = 1} = listed := by
  constructor
  · intro n
    rcases le_or_gt n 78610 with h|h
    · exact pos_small h
    · exact Nat.zero_lt_of_lt (ht n h)
  · ext n
    constructor
    · rintro ⟨hl,he⟩
      rcases le_or_gt n 78610 with h|h
      · exact (unique_small hl h).mp he
      · exact False.elim ((ht n h).ne he.symm)
    · intro h
      obtain ⟨hl,hu⟩ := listed_bounds h
      exact ⟨hl,(unique_small hl hu).mpr h⟩

/-- Small representatives for a line modulo m, in a rectangle of aspect ratio two. -/
lemma short_pair (m : ℕ) (hm : 0 < m) (t : ℤ) :
    ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧ u ≡ t * v [ZMOD (m : ℤ)] ∧
      u ^ 2 ≤ ((Nat.sqrt (2*m) : ℕ) : ℤ) ^ 2 ∧
      (2*v) ^ 2 ≤ ((Nat.sqrt (2*m) : ℕ) : ℤ) ^ 2 := by
  let k := Nat.sqrt (2*m)
  let f : Fin (k+1) × Fin (k/2+1) → Fin m := fun p =>
    ⟨(((p.1.val : ℤ) - t * p.2.val) % m).toNat, by
      have := Int.emod_lt_of_pos ((p.1.val : ℤ) - t * p.2.val) (show 0 < (m : ℤ) by omega)
      omega⟩
  have hc : Fintype.card (Fin m) < Fintype.card (Fin (k+1) × Fin (k/2+1)) := by
    simp only [Fintype.card_fin, Fintype.card_prod]
    have hs : 2*m < (k+1)^2 := Nat.lt_succ_sqrt' _
    nlinarith [Nat.mul_le_mul_left (k+1) (show k+1 ≤ 2*(k/2+1) by omega)]
  obtain ⟨⟨a,b⟩,⟨c,d⟩,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  let u : ℤ := (a.val : ℤ) - c.val
  let v : ℤ := (b.val : ℤ) - d.val
  refine ⟨u,v,?_,?_,?_,?_⟩
  · by_contra! h
    apply hne
    dsimp [u,v] at h
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  · have he' := congrArg Fin.val he
    dsimp [f] at he'
    have h1 := Int.emod_nonneg ((a.val : ℤ) - t * b.val) (show (m : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_nonneg ((c.val : ℤ) - t * d.val) (show (m : ℤ) ≠ 0 by omega)
    have hr : (a.val : ℤ) - t * b.val ≡ (c.val : ℤ) - t * d.val [ZMOD (m : ℤ)] := by
      unfold Int.ModEq
      omega
    rw [Int.modEq_iff_dvd] at hr ⊢
    convert hr using 1
    dsimp [u,v]
    ring
  · change u ^ 2 ≤ (k : ℤ) ^ 2
    have : -(k : ℤ) ≤ u ∧ u ≤ (k : ℤ) := by dsimp [u]; omega
    nlinarith
  · change (2*v) ^ 2 ≤ (k : ℤ) ^ 2
    have : -(k : ℤ) ≤ 2*v ∧ 2*v ≤ (k : ℤ) := by dsimp [v]; omega
    nlinarith

lemma sq_mod_four (u : ℤ) : u^2 % 4 = 0 ∨ u^2 % 4 = 1 := by
  rw [sq, Int.mul_emod]
  have hl : 0 ≤ u % 4 := by omega
  have hu : u % 4 < 4 := by omega
  interval_cases hh : u % 4 <;> decide

lemma sq_mod_three (u : ℤ) : u^2 % 3 = 0 ∧ u % 3 = 0 ∨ u^2 % 3 = 1 ∧ u % 3 ≠ 0 := by
  rw [sq, Int.mul_emod]
  have hl : 0 ≤ u % 3 := by omega
  have hu : u % 3 < 3 := by omega
  interval_cases hh : u % 3 <;> decide

lemma sq_mod_eight (u : ℤ) :
    u^2 % 8 = 1 ∧ u % 2 = 1 ∨ (u^2 % 8 = 0 ∨ u^2 % 8 = 4) ∧ u % 2 = 0 := by
  rw [sq, Int.mul_emod]
  have hl : 0 ≤ u % 8 := by omega
  have hu : u % 8 < 8 := by omega
  interval_cases hh : u % 8 <;> norm_num <;> omega

lemma small_norm (m : ℕ) (hm : m % 24 = 11) (t : ℤ) (ht : (m : ℤ) ∣ t^2 + 6) :
    ∃ u v : ℤ, (m : ℤ) ∣ u^2 + 6*v^2 ∧ 0 < u^2 + 6*v^2 ∧ u^2 + 6*v^2 < 5*m := by
  obtain ⟨u,v,hne,hmod,hu,hv⟩ := short_pair m (by omega) t
  refine ⟨u,v,?_,?_,?_⟩
  · apply ((hmod.pow 2).add (Int.ModEq.refl (6*v^2))).dvd_iff.mpr
    rw [show (t*v)^2 + 6*v^2 = (t^2 + 6)*v^2 by ring]
    exact dvd_mul_of_dvd_left ht _
  · rcases hne with h|h
    · nlinarith [sq_pos_of_ne_zero h]
    · nlinarith [sq_pos_of_ne_zero h]
  · have hk : ((Nat.sqrt (2*m) : ℕ) : ℤ) ^ 2 ≤ 2*(m : ℤ) := by
      exact_mod_cast Nat.sqrt_le' (2*m)
    have hq := sq_mod_four (Nat.sqrt (2*m))
    have hk' : ((Nat.sqrt (2*m) : ℕ) : ℤ) ^ 2 < 2*(m : ℤ) := by omega
    linarith

lemma form_of_root (m : ℕ) (hm : m % 24 = 11) {t : ℤ} (ht : (m : ℤ) ∣ t^2 + 6) :
    ∃ a b : ℤ, (m : ℤ) = 2*a^2 + 3*b^2 := by
  obtain ⟨u,v,⟨q,hq⟩,hl,hu⟩ := small_norm m hm t ht
  have hm' : 0 < (m : ℤ) := by omega
  have hlo : 0 < q := by nlinarith
  have hup : q < 5 := by nlinarith
  have h3 := sq_mod_three u
  have h4 := sq_mod_four u
  interval_cases q
  · omega
  · have he : u = 2*(u/2) := by
      have := sq_mod_eight u
      omega
    exact ⟨u/2,v,by nlinarith [congrArg (fun x : ℤ => x^2) he]⟩
  · have he : u = 3*(u/3) := by omega
    exact ⟨v,u/3,by nlinarith [congrArg (fun x : ℤ => x^2) he]⟩
  · omega

lemma twice_T (y : ℕ) : 2 * (T y : ℤ) = (y : ℤ) * (y+1) := by
  have h : 2 * T y = y*(y+1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self y))
  exact_mod_cast h

lemma completion (r y : ℕ) (z : ℤ) :
    r = T y + R z ↔ 24*(r : ℤ) + 11 = 2*(2*(3*z+1))^2 + 3*(2*(y : ℤ)+1)^2 := by
  rw [← Nat.cast_inj (R := ℤ), Nat.cast_add, cast_R]
  constructor <;> intro h <;> nlinarith [twice_T y]

lemma normalize_form {r : ℕ} {a b : ℤ}
    (he : 24*(r : ℤ) + 11 = 2*a^2 + 3*b^2) : ∃ y z, r = T y + R z ∧ b.natAbs = 2*y+1 := by
  have h1 := sq_mod_eight a
  have h2 := sq_mod_eight b
  have h3 := sq_mod_three a
  have ha : a % 2 = 0 := by omega
  have hb : b % 2 = 1 := by omega
  have ha3 : a % 3 ≠ 0 := by omega
  obtain ⟨z,hz⟩ : ∃ z : ℤ, a = 2*(3*z+1) ∨ a = -(2*(3*z+1)) := by
    by_cases hh : a % 6 = 2
    · exact ⟨a/6,Or.inl (by omega)⟩
    · exact ⟨-a/6,Or.inr (by omega)⟩
  obtain ⟨y,hy⟩ : ∃ y : ℕ, b = 2*(y : ℤ)+1 ∨ b = -(2*(y : ℤ)+1) := by
    by_cases hh : 0 ≤ b
    · exact ⟨b.toNat/2,Or.inl (by omega)⟩
    · exact ⟨(-b).toNat/2,Or.inr (by omega)⟩
  refine ⟨y,z,(completion r y z).mpr ?_,?_⟩
  · rcases hz with rfl|rfl <;> rcases hy with rfl|rfl <;> simpa only [neg_sq] using he
  · omega

lemma form_to_pair {r : ℕ} {a b : ℤ}
    (he : 24*(r : ℤ) + 11 = 2*a^2 + 3*b^2) : ∃ y z, r = T y + R z := by
  obtain ⟨y,z,h,_⟩ := normalize_form he
  exact ⟨y,z,h⟩

def Good (m : ℕ) : Prop := ∃ (d : ℤ) (s : ℕ) (t : ℤ), (m : ℤ) = d^2*s ∧ (s : ℤ) ∣ t^2+6

lemma mod_of_square_factor {m s : ℕ} {d : ℤ} (hm : m % 24 = 11)
    (hd : (m : ℤ) = d^2*s) : s % 24 = 11 := by
  have h2 : d^2 % 2 ≠ 0 := by
    intro h
    obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero h
    rw [hk,mul_assoc] at hd
    omega
  have h3 : d^2 % 3 ≠ 0 := by
    intro h
    obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero h
    rw [hk,mul_assoc] at hd
    omega
  have hh : d^2 ≡ 1 [ZMOD 24] := by
    have := sq_mod_eight d
    have := sq_mod_three d
    unfold Int.ModEq
    omega
  have ht : (m : ℤ) ≡ (s : ℤ) [ZMOD 24] := by
    rw [hd]
    simpa only [one_mul] using hh.mul_right (s : ℤ)
  unfold Int.ModEq at ht
  omega

lemma pair_of_good {r : ℕ} (h : Good (24*r+11)) : ∃ y z, r = T y + R z := by
  obtain ⟨d,s,t,hd,ht⟩ := h
  obtain ⟨a,b,he⟩ := form_of_root s (mod_of_square_factor (by omega) hd) ht
  apply form_to_pair (a := d*a) (b := d*b)
  push_cast at hd
  rw [hd,he]
  ring

lemma good_of_form {m : ℕ} {a b : ℤ} (he : (m : ℤ) = 2*a^2 + 3*b^2) (hb : b % 2 = 1) :
    Good m := by
  let d : ℤ := Int.gcd (2*a) b
  let x := Int.gcdA (2*a) b
  let y := Int.gcdB (2*a) b
  have hd : d ≠ 0 := by
    have := Int.gcd_pos_of_ne_zero_right (2*a) (show b ≠ 0 by omega)
    unfold d
    omega
  have hl : d ∣ 2*a := Int.gcd_dvd_left _ _
  have hr : d ∣ b := Int.gcd_dvd_right _ _
  have ha : d ∣ a := by
    have hu := dvd_sub (dvd_mul_of_dvd_left hr a) (dvd_mul_of_dvd_left hl (b/2))
    rwa [show b*a - 2*a*(b/2) = a by
      nlinarith [congrArg (fun u : ℤ => u*a) (show b = 2*(b/2)+1 by omega)]] at hu
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hr
  have hg : d = 2*a*x + b*y := Int.gcd_eq_gcd_ab _ _
  have hunit : 2*A*x + B*y = 1 := by
    apply mul_left_cancel₀ hd
    rw [mul_one]
    linear_combination -hg + (-2*x)*hA + (-y)*hB
  refine ⟨d,(2*A^2+3*B^2).toNat,2*A*y - 6*B*x,?_⟩
  rw [Int.toNat_of_nonneg (by positivity : 0 ≤ 2*A^2+3*B^2)]
  constructor
  · rw [he,hA,hB]
    ring
  · refine ⟨2*y^2 + 12*x^2,?_⟩
    linear_combination -6 * (2*A*x + B*y + 1) * hunit

lemma good_iff (r : ℕ) : Good (24*r+11) ↔ ∃ y z, r = T y + R z := by
  refine ⟨pair_of_good,?_⟩
  rintro ⟨y,z,he⟩
  apply good_of_form (a := 2*(3*z+1)) (b := 2*(y : ℤ)+1)
  · push_cast
    exact (completion r y z).mp he
  · omega

lemma good_remainder_iff {n x : ℕ} (h : Q x ≤ n) :
    Good (24*(n-Q x)+11) ↔ ∃ y z, (x,y,z) ∈ reps n := by
  simp only [good_iff, mem_reps_iff]
  exact exists_congr fun y => exists_congr fun z => by omega

lemma two_of_good {n x x' : ℕ} (hx : Q x ≤ n) (hx' : Q x' ≤ n) (hne : x ≠ x')
    (h : Good (24*(n-Q x)+11)) (h' : Good (24*(n-Q x')+11)) : 1 < a n := by
  obtain ⟨y,z,hy⟩ := (good_remainder_iff hx).mp h
  obtain ⟨y',z',hy'⟩ := (good_remainder_iff hx').mp h'
  exact (Set.one_lt_ncard_iff (reps_finite n)).mpr
    ⟨_,_,hy,hy',fun e => hne (congrArg Prod.fst e)⟩

lemma good_of_root (m : ℕ) (t : ℤ) (h : (m : ℤ) ∣ t^2+6) : Good m :=
  ⟨1,m,t,by simp,h⟩

lemma jacobi_eleven {m : ℕ} (hm : m % 24 = 11) : jacobiSym (-6) m = 1 := by
  have h : Odd m := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.mod_right _ h]
  change jacobiSym (-6) (m % 24) = 1
  rw [hm]
  norm_num

lemma inert_iff {p : ℕ} (hp : p.Prime) :
    jacobiSym (-6) p = -1 ↔ 12 < p % 24 := by
  rcases hp.eq_two_or_odd' with rfl | h
  · norm_num
  by_cases h3 : p = 3
  · subst p
    norm_num
  have hu : p % 3 ≠ 0 := by
    intro he
    exact h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.dvd_of_mod_eq_zero he)).symm
  rw [jacobiSym.mod_right _ h]
  change jacobiSym (-6) (p % 24) = -1 ↔ _
  have := Nat.odd_iff.mp h
  have hr : p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11 ∨
       p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23 := by omega
  rcases hr with h|h|h|h|h|h|h|h <;> rw [h] <;> norm_num

lemma square_mod_squarefree {s : ℕ} (hs : Squarefree s)
    (h : ∀ p : ℕ, p.Prime → p ∣ s → jacobiSym (-6) p ≠ -1) :
    IsSquare ((-6 : ℤ) : ZMod s) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases ho : s = 1
    · subst s
      exact ⟨0,Subsingleton.elim _ _⟩
    obtain ⟨p,hp,hps⟩ := Nat.exists_prime_and_dvd ho
    have : Fact p.Prime := ⟨hp⟩
    have hr : IsSquare ((-6 : ℤ) : ZMod p) := by
      by_contra hn
      exact h p hp hps (ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr hn)
    obtain ⟨b,rfl⟩ := hps
    have hb : b < p*b := by
      have := hs.ne_zero
      have := hp.one_lt
      nlinarith [show 0 < b by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at *]
    have ht := ih b hb hs.of_mul_right (fun q hq hd => h q hq (dvd_mul_of_dvd_right hd _))
    let e := ZMod.chineseRemainder (Nat.coprime_of_squarefree_mul hs)
    obtain ⟨x,hx⟩ := hr
    obtain ⟨y,hy⟩ := ht
    refine ⟨e.symm (x,y),e.injective ?_⟩
    rw [map_mul, e.apply_symm_apply, map_intCast]
    exact Prod.ext hx hy

lemma small_inert {s p : ℕ} (hs : s % 24 = 11) (hp : p.Prime)
    (hd : p ∣ s) (hj : jacobiSym (-6) p = -1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ s ∧ jacobiSym (-6) q = -1 ∧ q^2 ≤ s := by
  obtain ⟨b,rfl⟩ := hd
  by_cases h : p ≤ b
  · exact ⟨p,hp,dvd_mul_right _ _,hj,by nlinarith⟩
  have hb : b ≠ 0 := fun he => by simp [he] at hs
  have hh := jacobi_eleven hs
  rw [jacobiSym.mul_right' _ hp.ne_zero hb,hj] at hh
  obtain ⟨q,hq,hqb,hjq⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one
    (show jacobiSym (-6) b = -1 by omega)
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hqb
  exact ⟨q,hq,dvd_mul_of_dvd_right hqb _,hjq,by nlinarith⟩

lemma root_iff_square (s : ℕ) :
    (∃ t : ℤ, (s : ℤ) ∣ t^2+6) ↔ IsSquare ((-6 : ℤ) : ZMod s) := by
  constructor
  · rintro ⟨t,ht⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at ht
    refine ⟨(t : ZMod s),?_⟩
    push_cast at ht ⊢
    rw [← sq,eq_neg_of_add_eq_zero_left ht]
  · rintro ⟨x,hx⟩
    refine ⟨x.valMinAbs,?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_pow,
      ZMod.coe_valMinAbs, sq, ← hx, ← Int.cast_add]
    norm_num

lemma factor_parity {m d s : ℕ} (hm : m ≠ 0) (he : m = d^2*s) (p : ℕ) :
    Even (m.factorization p) ↔ Even (s.factorization p) := by
  subst m
  have h := mul_ne_zero_iff.mp hm
  rw [Nat.factorization_mul h.1 h.2, Nat.factorization_pow, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul, Nat.even_iff, Nat.even_iff]
  omega

lemma Good.even {m p : ℕ} (h : Good m) (hm : m ≠ 0) (hp : p.Prime)
    (hi : 12 < p % 24) : Even (m.factorization p) := by
  obtain ⟨d,s,t,he,ht⟩ := h
  have hd : m = d.natAbs^2*s := by
    rw [← Int.natAbs_sq d] at he
    exact_mod_cast he
  rw [factor_parity hm hd]
  have hn : ¬p ∣ s := by
    intro hps
    have hh : (p : ℤ) ∣ s := by exact_mod_cast hps
    exact ZMod.nonsquare_of_jacobiSym_eq_neg_one ((inert_iff hp).mpr hi)
      ((root_iff_square p).mp ⟨t,hh.trans ht⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd hn]
  exact Even.zero

lemma good_sieve_iff {m : ℕ} (hm : m % 24 = 11) :
    Good m ↔ ∀ p : ℕ, p.Prime → 12 < p % 24 → p^2 ≤ m → Even (m.factorization p) := by
  refine ⟨fun h p hp hi _ => h.even (by omega) hp hi,?_⟩
  intro h
  obtain ⟨s,d,hs,hd,he,hf⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < m by omega)
  have he' : (m : ℤ) = (d : ℤ)^2*s := by exact_mod_cast he.symm
  have hs' := mod_of_square_factor hm he'
  have hle : s ≤ m := Nat.le_of_dvd (by omega) (Dvd.intro_left _ he)
  suffices hx : IsSquare ((-6 : ℤ) : ZMod s) by
    obtain ⟨t,ht⟩ := (root_iff_square s).mpr hx
    exact ⟨d,s,t,he',ht⟩
  apply square_mod_squarefree hf
  intro p hp hps hj
  obtain ⟨q,hq,hqs,hj',hsq⟩ := small_inert hs' hp hps hj
  have hev := h q hq ((inert_iff hq).mp hj') (hsq.trans hle)
  rw [factor_parity (by omega) he.symm, Nat.even_iff] at hev
  have := (hq.dvd_iff_one_le_factorization hs.ne').mp hqs
  have := hf.natFactorization_le_one q
  omega

lemma blocked_at {n x p : ℕ} (hp : p.Prime) (hb : 23 < p) (hc : p ≡ 13 [MOD 24])
    (hn : n ≡ Q x + (23*p-11)/24 [MOD p^2]) (hx : Q x ≤ n) :
    ¬ Good (24*(n-Q x)+11) := by
  intro he
  have hu := hn.sub hx (Nat.le_add_right (Q x) ((23*p-11)/24)) (Nat.ModEq.refl (Q x))
  rw [Nat.add_sub_cancel_left] at hu
  have ht := (hu.mul_left 24).add_right 11
  have hc' : p % 24 = 13 := hc
  rw [show 24*((23*p-11)/24)+11 = 23*p by omega] at ht
  have h1 : p ∣ 24*(n-Q x)+11 :=
    (ht.dvd_iff (dvd_pow_self p (by decide : 2 ≠ 0))).mpr (dvd_mul_left _ _)
  have h2 : p^2 ∣ 24*(n-Q x)+11 := by
    have ha := he.even (by omega) hp (by omega)
    have hl := (hp.dvd_iff_one_le_factorization (by omega)).mp h1
    rw [Nat.even_iff] at ha
    exact (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
  have hu' := (ht.dvd_iff (dvd_refl _)).mp h2
  rw [sq,mul_comm 23] at hu'
  exact hb.not_ge (Nat.le_of_dvd (by decide) (Nat.dvd_of_mul_dvd_mul_left hp.pos hu'))

lemma blocking_progression (k : ℕ) :
    ∃ m r : ℕ, 0 < m ∧ ∀ n, n ≡ r [MOD m] →
      ∀ x < k, Q x ≤ n → ¬ Good (24*(n-Q x)+11) := by
  induction k with
  | zero => exact ⟨1,0,by decide,by simp⟩
  | succ k ih =>
    obtain ⟨m,r,hm,hr⟩ := ih
    obtain ⟨p,hb,hp,hc⟩ := Nat.forall_exists_prime_gt_and_modEq (m+23)
      (by decide : 24 ≠ 0) (by decide : Nat.Coprime 13 24)
    have hco : Nat.Coprime m (p^2) := by
      apply Nat.Coprime.pow_right
      apply Nat.Coprime.symm
      exact hp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd hm h; omega)
    obtain ⟨s,hs,hs'⟩ := Nat.chineseRemainder hco r (Q k + (23*p-11)/24)
    refine ⟨m*p^2,s,Nat.mul_pos hm (pow_pos hp.pos 2),?_⟩
    intro n hn x hx hxn
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with h|rfl
    · exact hr n ((hn.of_dvd (dvd_mul_right _ _)).trans hs) x h hxn
    · exact blocked_at hp (by omega) hc ((hn.of_dvd (dvd_mul_left _ _)).trans hs') hxn

lemma no_fixed_cutoff (k B : ℕ) :
    ∃ n > B, ∀ x y z, (x,y,z) ∈ reps n → k ≤ x := by
  obtain ⟨m,r,hm,hr⟩ := blocking_progression k
  refine ⟨r + m*(B+1),by nlinarith,?_⟩
  intro x y z ht
  by_contra! hx
  have hle := (mem_reps_iff _ _ _ _).mp ht
  exact hr _ (show r + m*(B+1) ≡ r [MOD m] by simp [Nat.ModEq]) x hx (by omega)
    ((good_remainder_iff (by omega)).mpr ⟨y,z,ht⟩)

lemma Q_mono : Monotone Q := by
  intro i j h
  exact Nat.mul_le_mul (Nat.pow_le_pow_left h 3) (Nat.add_le_add_right h _)

lemma Q_mod {i j p : ℕ} (h : i ≡ j [MOD p]) : Q i ≡ Q j [MOD p] :=
  (h.pow 3).mul (h.add_right 1)

lemma avoid_one {p n x : ℕ} (hp : p.Prime) (ht : 3 < p)
    (h : x ≡ (if p ∣ 24*n+11 then 1 else 0) [MOD p]) (hx : Q x ≤ n) :
    ¬p ∣ 24*(n-Q x)+11 := by
  intro hd
  have hu : 24*n+11 ≡ 24*Q x [MOD p] := by
    have hh := (Nat.modEq_zero_iff_dvd.mpr hd).add_right (24*Q x)
    rwa [show 24*(n-Q x)+11+24*Q x = 24*n+11 by omega,zero_add] at hh
  have hv := hu.trans ((Q_mod h).mul_left 24)
  split_ifs at hv with hc
  · have h48 : p ∣ 48 := (hv.dvd_iff (dvd_refl p)).mp hc
    rw [show 48 = 2^4 * 3 by decide,hp.dvd_mul] at h48
    rcases h48 with h2|h3
    · exact (show ¬p ≤ 2 by omega) (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h2))
    · exact (show ¬p ≤ 3 by omega) (Nat.le_of_dvd (by decide) h3)
  · exact hc (Nat.modEq_zero_iff_dvd.mp hv)

lemma avoid_finite (n : ℕ) (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime ∧ 12 < p % 24)
    (hn : Q (2 * ∏ p ∈ S, p) ≤ n) :
    ∃ x x' : ℕ, x < x' ∧ Q x' ≤ n ∧
      ∀ p ∈ S, (¬p ∣ 24*(n-Q x)+11) ∧ (¬p ∣ 24*(n-Q x')+11) := by
  let P := ∏ p ∈ S, p
  let f : ℕ → ℕ := fun p => if p ∣ 24*n+11 then 1 else 0
  have hh : ∀ p ∈ S, p ≠ 0 := fun p h => (hs p h).1.ne_zero
  have hco : Set.Pairwise (↑S : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hne
    exact (Nat.coprime_primes (hs p hp).1 (hs q hq).1).mpr hne
  let a := Nat.chineseRemainderOfFinset f id S hh hco
  have hlt : (a : ℕ) < P := Nat.chineseRemainderOfFinset_lt_prod f id hh hco
  have hm : Q ((a : ℕ) + P) ≤ n := (Q_mono (show (a : ℕ) + P ≤ 2*P by omega)).trans hn
  refine ⟨a,(a : ℕ) + P,by omega,hm,?_⟩
  intro p hp
  obtain ⟨hpr,hb⟩ := hs p hp
  have hd : p ∣ P := Finset.dvd_prod_of_mem id hp
  have hmod : (a : ℕ) + P ≡ (a : ℕ) [MOD p] := by
    simpa using (Nat.modEq_zero_iff_dvd.mpr hd).add_left (a : ℕ)
  exact ⟨avoid_one hpr (by have := Nat.mod_le p 24; omega) (a.prop p hp) ((Q_mono (Nat.le_add_right _ _)).trans hm),
    avoid_one hpr (by have := Nat.mod_le p 24; omega) (hmod.trans (a.prop p hp)) hm⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
lemma million_certificate :
    ((box 578 1415 22).2 ||| low 78611) &&& low 1000001 = low 1000001 := by
  decide +kernel

lemma two_through_million {n : ℕ} (hl : 78610 < n) (hu : n ≤ 1000000) : 1 < a n := by
  have hb := congrArg (fun p : ℕ => p.testBit n) million_certificate
  have hn : n < 1000001 := by omega
  have hn' : ¬ n < 78611 := by omega
  simp only [Nat.testBit_and, Nat.testBit_or, bit_low, decide_eq_true hn,
    decide_eq_false hn', Bool.and_true, Bool.or_false] at hb
  have hv := valid_step (S := fun t : ℕ × ℤ => t.1 < 1415 ∧ -578 ≤ t.2 ∧ t.2 ≤ 578)
    (v := fun t => T t.1 + R t.2) (valid_ybox 578 1415) Q 22 n
  obtain ⟨⟨x,y,z⟩,⟨u,v,w⟩,⟨_,he⟩,⟨_,hf⟩,hne⟩ := hv.2.mp hb
  refine (Set.one_lt_ncard_iff (reps_finite n)).mpr ⟨_,_,?_,?_,hne⟩
  · exact (mem_reps_iff n x y z).mpr (by simpa only [add_assoc] using he)
  · exact (mem_reps_iff n u v w).mpr (by simpa only [add_assoc] using hf)

def Many (m k : ℕ) : Prop := ∃ f : Fin k → ℕ, Function.Injective f ∧
  ∀ i, ∃ a : ℤ, (m : ℤ) = 2*a^2 + 3*(f i : ℤ)^2

lemma Many.count {m k r x : ℕ} (h : Many m k) (hm : m = 24*r+11) :
    k ≤ a (Q x + r) := by
  obtain ⟨f,hf,hh⟩ := h
  have hs (i : Fin k) : ∃ y z, (x,y,z) ∈ reps (Q x + r) ∧ f i = 2*y+1 := by
    obtain ⟨u,hu⟩ := hh i
    rw [hm] at hu
    push_cast at hu
    obtain ⟨y,z,he,hy⟩ := normalize_form hu
    exact ⟨y,z,(mem_reps_iff _ _ _ _).mpr (by omega),by omega⟩
  choose y z hy hz using hs
  let g (i : Fin k) := (x,y i,z i)
  have hg : Function.Injective g := by
    intro i j he
    have he' : y i = y j := congrArg (fun t => t.2.1) he
    exact hf (by rw [hz i,hz j,he'])
  have hle := Set.ncard_le_ncard_of_injOn g
    (s := Set.univ) (fun i _ => hy i) hg.injOn (reps_finite _)
  rwa [Set.ncard_univ,Nat.card_fin] at hle

lemma rotate_extra {m B : ℕ} {a b : ℤ} (hm : 0 < m)
    (he : (m : ℤ) = 2*a^2+3*b^2) (hB : 2*m < 1+6*B^2) :
    ¬ (1+6*B^2 : ℕ) ∣ (4*(B : ℤ)*a+(1-6*(B : ℤ)^2)*b).natAbs := by
  intro h
  have ht : (1+6*(B : ℤ)^2) ∣ 4*(B : ℤ)*a+(1-6*(B : ℤ)^2)*b := by
    have := (Int.natAbs_dvd_natAbs (a := ((1+6*B^2 : ℕ) : ℤ))
      (b := 4*(B : ℤ)*a+(1-6*(B : ℤ)^2)*b)).mp (by simpa only [Int.natAbs_natCast] using h)
    push_cast at this
    exact this
  have hd : (1+6*(B : ℤ)^2) ∣ 2*(m : ℤ) := by
    rw [he]
    have hh := dvd_sub (dvd_mul_right (1+6*(B : ℤ)^2) (4*a^2))
      (dvd_mul_of_dvd_left (dvd_add ht (dvd_mul_right _ b)) (3*(2*(B : ℤ)*a-b)))
    ring_nf at hh ⊢
    exact hh
  have := Int.le_of_dvd (by omega) hd
  exact hB.not_ge (by exact_mod_cast this)

lemma Many.more {m k B : ℕ} (h : Many m (k+1)) (hm : 0 < m)
    (hB : 2*m < 1+6*B^2) : Many ((1+6*B^2)^2*m) (k+2) := by
  let t := 1+6*B^2
  obtain ⟨f,hf,hh⟩ := h
  obtain ⟨a,ha⟩ := hh 0
  let b : ℤ := f 0
  let u : ℤ := 4*(B : ℤ)*a+(1-6*(B : ℤ)^2)*b
  refine ⟨Fin.cons u.natAbs (fun i => t * f i),Fin.cons_injective_iff.mpr ⟨?_,?_⟩,?_⟩
  · rintro ⟨i,hi⟩
    exact rotate_extra hm ha hB ⟨f i,hi.symm⟩
  · intro i j hij
    exact hf (Nat.eq_of_mul_eq_mul_left (show 0 < t by omega) hij)
  · intro i
    cases i using Fin.cases with
    | zero =>
      refine ⟨(1-6*(B : ℤ)^2)*a-6*(B : ℤ)*b,?_⟩
      rw [Fin.cons_zero,Int.natAbs_sq]
      push_cast
      rw [ha]
      dsimp [u,b]
      ring
    | succ i =>
      obtain ⟨c,hc⟩ := hh i
      refine ⟨(t : ℤ)*c,?_⟩
      rw [Fin.cons_succ]
      change ((t^2*m : ℕ) : ℤ) = _
      push_cast
      rw [hc]
      ring

lemma Many.amplify {m : ℕ} (h : Many m 1) (hm : 0 < m)
    {M : ℕ} (hM : 0 < M) (k : ℕ) :
    ∃ l : ℕ, m ≤ l ∧ l ≡ m [MOD M] ∧ Many l (k+1) := by
  induction k with
  | zero => exact ⟨m,le_rfl,Nat.ModEq.refl _,h⟩
  | succ k ih =>
    obtain ⟨l,hl,hc,hh⟩ := ih
    let B := M * l
    have hb : l ≤ B := Nat.le_mul_of_pos_left l hM
    have ht : 2*l < 1+6*B^2 := by nlinarith
    have hmod : B ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    refine ⟨(1+6*B^2)^2*l,hl.trans (Nat.le_mul_of_pos_left _ (by positivity)),?_,
      hh.more (hm.trans_le hl) ht⟩
    simpa using (((((hmod.pow 2).mul_left 6).add_left 1).pow 2).mul hc)

lemma many_prime {p : ℕ} (hp : p.Prime) (hc : p % 24 = 11) : Many p 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨t,ht⟩ := (root_iff_square p).mpr
    (ZMod.isSquare_of_jacobiSym_eq_one (jacobi_eleven hc))
  obtain ⟨a,b,he⟩ := form_of_root p hc ht
  exact ⟨fun _ => b.natAbs, Function.injective_of_subsingleton _, fun _ =>
    ⟨a, by rw [Int.natAbs_sq, ← he]⟩⟩

lemma unit_shift (n : ℕ) {M : ℕ} (hM : 0 < M) :
    ∃ x r : ℕ, Q x + r ≡ n [MOD M] ∧ Nat.Coprime (24*r+11) (24*M) := by
  let f : ℕ → ℕ := fun p => if p ∣ 24*n+11 then 1 else 0
  have hh : ∀ p ∈ M.primeFactors, p ≠ 0 :=
    fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hco : Set.Pairwise (↑M.primeFactors : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hne
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hne
  obtain ⟨x,hx⟩ := Nat.chineseRemainderOfFinset f id _ hh hco
  let N := n + M * Q x
  have hn : N ≡ n [MOD M] := by simp [N,Nat.ModEq]
  have hl : Q x ≤ N := (Nat.le_mul_of_pos_left _ hM).trans (Nat.le_add_left _ _)
  refine ⟨x,N-Q x,by rwa [Nat.add_sub_of_le hl],Nat.coprime_of_dvd' ?_⟩
  intro p hp hd hpd
  have ht : 3 < p := by
    by_contra! h
    have := hp.two_le
    interval_cases p <;> omega
  have hd' : p ∣ M := by
    rcases hp.dvd_mul.mp hpd with h|h
    · rw [show 24 = 2^3 * 3 by decide,hp.dvd_mul] at h
      rcases h with h|h
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h)
        omega
      · have := Nat.le_of_dvd (by decide) h
        omega
    · exact h
  have hf : p ∣ 24*N + 11 ↔ p ∣ 24*n + 11 :=
    (((hn.of_dvd hd').mul_left 24).add_right 11).dvd_iff (dvd_refl _)
  exfalso
  apply avoid_one hp ht _ hl hd
  simp only [hf]
  exact hx p (Nat.mem_primeFactors.mpr ⟨hp,hd',hM.ne'⟩)

/-- In every arithmetic progression, arbitrarily large terms have arbitrarily
many representations. -/
lemma many_in_progression (n M B k : ℕ) (hM : 0 < M) :
    ∃ N > B, N ≡ n [MOD M] ∧ k < a N := by
  obtain ⟨x,r,hr,hc⟩ := unit_shift n hM
  obtain ⟨p,hp,hpr,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (24*B+11)
    (by positivity) hc
  have hp' : p % 24 = 11 := by
    have h := hmod.of_dvd (dvd_mul_right 24 M)
    simpa [Nat.ModEq] using h
  obtain ⟨l,hl,hlm,hm⟩ := (many_prime hpr hp').amplify hpr.pos
    (show 0 < 24*M by positivity) k
  have hl' : l % 24 = 11 := by
    have h := hlm.of_dvd (dvd_mul_right 24 M)
    exact (show l % 24 = p % 24 from h).trans hp'
  have he : l = 24*(l/24)+11 := by omega
  refine ⟨Q x + l/24,by omega,?_,hm.count he⟩
  have ht := hlm.trans hmod
  rw [he] at ht
  have hh := Nat.ModEq.mul_left_cancel' (by decide : 24 ≠ 0)
    (Nat.ModEq.add_right_cancel' 11 ht)
  exact (hh.add_left (Q x)).trans hr
