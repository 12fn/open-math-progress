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
    ∃ u v : ℤ, u ≡ t*v [ZMOD (m : ℤ)] ∧ (m : ℤ) ∣ u^2 + 6*v^2 ∧ 0 < u^2 + 6*v^2 ∧ u^2 + 6*v^2 < 5*m := by
  obtain ⟨u,v,hne,hmod,hu,hv⟩ := short_pair m (by omega) t
  refine ⟨u,v,hmod,?_,?_,?_⟩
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

lemma linked_form (m : ℕ) (hm : m % 24 = 11) {t : ℤ} (ht : (m : ℤ) ∣ t^2 + 6) :
    ∃ a b : ℤ, (m : ℤ) = 2*a^2 + 3*b^2 ∧ (m : ℤ) ∣ 2*a-t*b := by
  obtain ⟨u,v,hmod,⟨q,hq⟩,hl,hu⟩ := small_norm m hm t ht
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
    refine ⟨u/2,v,by nlinarith [congrArg (fun x : ℤ => x^2) he],?_⟩
    rw [← he]
    exact Int.modEq_iff_dvd.mp hmod.symm
  · have he : u = 3*(u/3) := by omega
    refine ⟨-v,u/3,by nlinarith [congrArg (fun x : ℤ => x^2) he],?_⟩
    have hd := Int.modEq_iff_dvd.mp hmod
    have hd' : (m : ℤ) ∣ 3*(2*(-v)-t*(u/3)) := by
      rw [show 3*(2*(-v)-t*(u/3)) = (t*v-u)*t - (t^2+6)*v by
        linear_combination t*he]
      exact dvd_sub (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left ht _)
    have htr : 3*(((m : ℤ)+1)/3) = m+1 := by omega
    have h := dvd_sub (dvd_mul_of_dvd_left hd' (((m : ℤ)+1)/3))
      (dvd_mul_right (m : ℤ) (2*(-v)-t*(u/3)))
    rw [show 3*(2*(-v)-t*(u/3))*(((m : ℤ)+1)/3) - m*(2*(-v)-t*(u/3)) =
      2*(-v)-t*(u/3) by linear_combination (2*(-v)-t*(u/3))*htr] at h
    exact h
  · omega

lemma form_of_root (m : ℕ) (hm : m % 24 = 11) {t : ℤ} (ht : (m : ℤ) ∣ t^2 + 6) :
    ∃ a b : ℤ, (m : ℤ) = 2*a^2 + 3*b^2 := by
  obtain ⟨a,b,he,_⟩ := linked_form m hm ht
  exact ⟨a,b,he⟩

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

lemma primitive_form {m : ℕ} {a b : ℤ} (he : (m : ℤ) = 2*a^2 + 3*b^2) (hb : b % 2 = 1) :
    ∃ (d : ℤ) (s : ℕ) (t A B : ℤ), (m : ℤ) = d^2*s ∧ (s : ℤ) ∣ t^2+6 ∧
      (s : ℤ) = 2*A^2 + 3*B^2 ∧ a = d*A ∧ b = d*B := by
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
  refine ⟨d,(2*A^2+3*B^2).toNat,2*A*y - 6*B*x,A,B,?_⟩
  rw [Int.toNat_of_nonneg (by positivity : 0 ≤ 2*A^2+3*B^2)]
  constructor
  · rw [he,hA,hB]
    ring
  · refine ⟨⟨2*y^2 + 12*x^2,?_⟩,rfl,hA,hB⟩
    linear_combination -6 * (2*A*x + B*y + 1) * hunit

lemma good_of_form {m : ℕ} {a b : ℤ} (he : (m : ℤ) = 2*a^2 + 3*b^2) (hb : b % 2 = 1) :
    Good m := by
  obtain ⟨d,s,t,_,_,hd,ht,_⟩ := primitive_form he hb
  exact ⟨d,s,t,hd,ht⟩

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

lemma linked_coprime {s : ℕ} {a b t : ℤ} (hs : s % 24 = 11)
    (ht : (s : ℤ) ∣ t^2+6) (he : (s : ℤ) = 2*a^2+3*b^2) (hl : (s : ℤ) ∣ 2*a-t*b) :
    IsCoprime (s : ℤ) b := by
  obtain ⟨c,hc⟩ := ht
  obtain ⟨l,hl⟩ := hl
  have hh : 2 = c*b^2 + 2*t*b*l + s*l^2 := by
    apply mul_left_cancel₀ (show (s : ℤ) ≠ 0 by omega)
    linear_combination 2*he + (2*a+t*b+s*l)*hl + b^2*hc
  have ho : 2*(((s : ℤ)+1)/2) = s+1 := by omega
  let z := ((s : ℤ)+1)/2
  refine ⟨z*l^2-1,z*(c*b+2*t*l),?_⟩
  dsimp [z]
  linear_combination -(((s : ℤ)+1)/2)*hh + ho

lemma many_of_pair {s : ℕ} {a b c e : ℤ} (h : (s : ℤ) = 2*a^2+3*b^2)
    (h' : (s : ℤ) = 2*c^2+3*e^2) (hd : b.natAbs ≠ e.natAbs) : Many s 2 := by
  let f : Fin 2 → ℕ := ![b.natAbs,e.natAbs]
  refine ⟨f,?_,?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hd hij)
    · exact False.elim (hd hij.symm)
    · rfl
  · intro i
    fin_cases i
    · exact ⟨a, by change (s : ℤ) = 2*a^2+3*(b.natAbs : ℤ)^2; rwa [Int.natAbs_sq]⟩
    · exact ⟨c, by change (s : ℤ) = 2*c^2+3*(e.natAbs : ℤ)^2; rwa [Int.natAbs_sq]⟩

lemma many_of_two_roots {s : ℕ} {t w : ℤ} (hs : s % 24 = 11)
    (ht : (s : ℤ) ∣ t^2+6) (hw : (s : ℤ) ∣ w^2+6)
    (hd : ¬(s : ℤ) ∣ w-t) (ha : ¬(s : ℤ) ∣ w+t) : Many s 2 := by
  obtain ⟨a,b,h,hl⟩ := linked_form s hs ht
  obtain ⟨c,e,h',hl'⟩ := linked_form s hs hw
  apply many_of_pair h h'
  intro he
  have hbe : b^2 = e^2 := by rw [← Int.natAbs_sq b,he,Int.natAbs_sq]
  have hac : a^2 = c^2 := by linarith
  have hc := linked_coprime hs ht h hl
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hac with hh|hh <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hbe with hk|hk <;>
    rw [hh,hk] at hl <;> rw [hk] at hc
  · apply hd
    apply hc.dvd_of_dvd_mul_right
    rw [show (w-t)*e = (2*c-t*e)-(2*c-w*e) by ring]
    exact dvd_sub hl hl'
  · apply ha
    apply hc.dvd_of_dvd_mul_right
    rw [show (w+t)*(-e) = (2*c-w*e)-(2*c-t*(-e)) by ring]
    exact dvd_sub hl' hl
  · apply ha
    apply hc.dvd_of_dvd_mul_right
    rw [show (w+t)*e = -((2*(-c)-t*e)+(2*c-w*e)) by ring]
    exact dvd_neg.mpr (dvd_add hl hl')
  · apply hd
    apply hc.dvd_of_dvd_mul_right
    rw [show (w-t)*(-e) = (2*(-c)-t*(-e))+(2*c-w*e) by ring]
    exact dvd_add hl hl'

lemma no_double_root {s d : ℕ} {t : ℤ} (hs : s % 24 = 11)
    (ht : (s : ℤ) ∣ t^2+6) (hd : d ∣ s) (hb : 1 < d) : ¬ (d : ℤ) ∣ 2*t := by
  intro he
  have h : (d : ℤ) ∣ t^2+6 := (show (d : ℤ) ∣ (s : ℤ) by exact_mod_cast hd).trans ht
  have h24 : (d : ℤ) ∣ 24 := by
    rw [show (24 : ℤ) = (t^2+6)*4-(2*t)*(2*t) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left he _)
  have h' : d ∣ 24 := by exact_mod_cast h24
  have h11 := (Nat.dvd_mod_iff h').mpr hd
  rw [hs] at h11
  have hd1 : d ∣ 1 := by
    have := Nat.dvd_gcd h' h11
    exact this
  exact hb.not_ge (Nat.le_of_dvd (by decide) hd1)

lemma many_coprime_factors {s u v : ℕ} {t : ℤ} (hs : s % 24 = 11) (ht : (s : ℤ) ∣ t^2+6)
    (he : s = u*v) (hu : 1 < u) (hv : 1 < v) (hc : Nat.Coprime u v) : Many s 2 := by
  have hbez := Nat.gcd_eq_gcd_ab u v
  rw [hc.gcd_eq_one,Nat.cast_one] at hbez
  let w : ℤ := t*((v : ℤ)*Nat.gcdB u v - (u : ℤ)*Nat.gcdA u v)
  have hd : (u : ℤ) ∣ w-t := by
    refine ⟨-2*t*Nat.gcdA u v,?_⟩
    dsimp [w]
    linear_combination -t*hbez
  have ha : (v : ℤ) ∣ w+t := by
    refine ⟨2*t*Nat.gcdB u v,?_⟩
    dsimp [w]
    linear_combination t*hbez
  have hsu : u ∣ s := he ▸ dvd_mul_right _ _
  have hsv : v ∣ s := he ▸ dvd_mul_left _ _
  apply many_of_two_roots hs ht (w := w)
  · rw [show w^2+6 = (w-t)*(w+t)+(t^2+6) by ring]
    apply dvd_add _ ht
    rw [he,Nat.cast_mul]
    exact mul_dvd_mul hd ha
  · intro h
    apply no_double_root hs ht hsv hv
    rw [show 2*t = (w+t)-(w-t) by ring]
    exact dvd_sub ha ((show (v : ℤ) ∣ s by exact_mod_cast hsv).trans h)
  · intro h
    apply no_double_root hs ht hsu hu
    rw [show 2*t = (w+t)-(w-t) by ring]
    exact dvd_sub ((show (u : ℤ) ∣ s by exact_mod_cast hsu).trans h) hd

lemma many_composite {s : ℕ} {t : ℤ} (hs : s % 24 = 11) (ht : (s : ℤ) ∣ t^2+6)
    (hn : ¬s.Prime) : Many s 2 := by
  by_cases hf : Squarefree s
  · obtain ⟨p,hp,q,he⟩ := Nat.exists_prime_and_dvd (show s ≠ 1 by omega)
    have hq : 1 < q := by
      by_contra! hq
      interval_cases q
      · simp [he] at hs
      · simp [he,hp] at hn
    exact many_coprime_factors hs ht he hp.one_lt hq
      (Nat.coprime_of_squarefree_mul (he ▸ hf))
  rw [Nat.squarefree_iff_prime_squarefree] at hf
  push Not at hf
  obtain ⟨p,hp,hd⟩ := hf
  rw [← sq] at hd
  obtain ⟨v,he⟩ := hd
  have he' : (s : ℤ) = (p : ℤ)^2*v := by exact_mod_cast he
  have hv := mod_of_square_factor hs he'
  have hdv : (v : ℤ) ∣ s := he'.symm ▸ dvd_mul_left _ _
  obtain ⟨a,b,ha,hl⟩ := linked_form s hs ht
  obtain ⟨c,e,hc⟩ := form_of_root v hv (hdv.trans ht)
  have h' : (s : ℤ) = 2*((p : ℤ)*c)^2 + 3*((p : ℤ)*e)^2 := by
    rw [he',hc]
    ring
  apply many_of_pair ha h'
  intro h
  have hb : (p : ℤ) ∣ b := by
    rw [← Int.natAbs_dvd_natAbs,h,Int.natAbs_mul]
    exact dvd_mul_right _ _
  have hd' : (p : ℤ) ∣ s := by
    rw [he',sq,mul_assoc]
    exact dvd_mul_right _ _
  have hu := (linked_coprime hs ht ha hl).isUnit_of_dvd' hd' hb
  have hm : p ∣ 1 := Int.ofNat_dvd.mp hu.dvd
  exact hp.not_dvd_one hm

lemma Many.scale {m s k : ℕ} {d : ℤ} (h : Many s k) (hm : m ≠ 0)
    (hd : (m : ℤ) = d^2*s) : Many m k := by
  have hne : d ≠ 0 := by intro hh; simp [hh,hm] at hd
  obtain ⟨f,hf,hh⟩ := h
  refine ⟨fun i => d.natAbs * f i,fun i j hij =>
    hf (Nat.eq_of_mul_eq_mul_left (Int.natAbs_pos.mpr hne) hij),?_⟩
  intro i
  obtain ⟨a,ha⟩ := hh i
  refine ⟨d*a,?_⟩
  rw [hd,ha,Nat.cast_mul,mul_pow (d.natAbs : ℤ),Int.natAbs_sq]
  ring

def Double (m : ℕ) : Prop :=
  ∃ (d : ℤ) (s : ℕ) (t : ℤ), (m : ℤ) = d^2*s ∧ (s : ℤ) ∣ t^2+6 ∧ ¬s.Prime

lemma two_of_double {n x : ℕ} (hx : Q x ≤ n)
    (h : Double (24*(n-Q x)+11)) : 1 < a n := by
  obtain ⟨d,s,t,hd,ht,hn⟩ := h
  have hh := (many_composite (mod_of_square_factor (by omega) hd) ht hn).scale (by omega) hd
  have he := hh.count (x := x) (r := n-Q x) rfl
  rwa [Nat.add_sub_of_le hx] at he

lemma prime_det_bound {p : ℕ} {a b c e : ℤ} (hp : 0 < p)
    (h : (p : ℤ) = 2*a^2+3*b^2) (h' : (p : ℤ) = 2*c^2+3*e^2)
    (hd : (p : ℤ) ∣ a*e-b*c) : b^2 = e^2 := by
  have hi : (2*a*c+3*b*e)^2 + 6*(a*e-b*c)^2 = (p : ℤ)^2 := by
    rw [sq (p : ℤ)]
    nth_rw 1 [h]
    rw [h']
    ring
  have hz : a*e-b*c = 0 := by
    by_contra hn
    have hs : (p : ℤ) ≤ |a*e-b*c| :=
      Int.le_of_dvd (abs_pos.mpr hn) (by rcases abs_choice (a*e-b*c) with he|he <;> rw [he]; exact hd; exact dvd_neg.mpr hd)
    have hsq := pow_le_pow_left₀ (show 0 ≤ (p : ℤ) by omega) hs 2
    rw [sq_abs] at hsq
    nlinarith [sq_nonneg (2*a*c+3*b*e), sq_pos_of_ne_zero hn]
  apply mul_left_cancel₀ (show (p : ℤ) ≠ 0 by omega)
  linear_combination b^2*h' - e^2*h - 2*(a*e+b*c)*hz

lemma prime_form_unique {p : ℕ} {a b c e : ℤ} (hp : p.Prime) (hb : 2 < p)
    (h : (p : ℤ) = 2*a^2+3*b^2) (h' : (p : ℤ) = 2*c^2+3*e^2) : b^2 = e^2 := by
  have hdiv : (p : ℤ) ∣ 2*((a*e-b*c)*(a*e+b*c)) := by
    refine ⟨e^2-b^2,?_⟩
    linear_combination -e^2*h + b^2*h'
  have hp' := Nat.prime_iff_prime_int.mp hp
  have h2 : ¬(p : ℤ) ∣ 2 := fun hh => by have := Int.le_of_dvd (by decide) hh; omega
  rcases hp'.dvd_or_dvd ((hp'.dvd_or_dvd hdiv).resolve_left h2) with hd|hd
  · exact prime_det_bound hp.pos h h' hd
  · apply prime_det_bound (c := -c) hp.pos h
    · rwa [neg_sq]
    · simpa only [mul_neg,sub_neg_eq_add] using hd

lemma same_squarefree_prime {m p q : ℕ} {d e : ℤ} (hm : m ≠ 0)
    (hp : p.Prime) (hq : q.Prime) (h : (m : ℤ) = d^2*p) (h' : (m : ℤ) = e^2*q) :
    p = q := by
  have hd : m = d.natAbs^2*p := by rw [← Int.natAbs_sq d] at h; exact_mod_cast h
  have he : m = e.natAbs^2*q := by rw [← Int.natAbs_sq e] at h'; exact_mod_cast h'
  by_contra hne
  have ht := (factor_parity hm hd p).symm.trans (factor_parity hm he p)
  rw [hp.factorization_self,Nat.factorization_eq_zero_of_not_dvd
    (mt (Nat.prime_dvd_prime_iff_eq hp hq).mp hne)] at ht
  simp at ht

lemma unique_abs_of_not_double {m : ℕ} {a b c e : ℤ} (hm : m % 24 = 11)
    (hn : ¬ Double m) (h : (m : ℤ) = 2*a^2+3*b^2)
    (h' : (m : ℤ) = 2*c^2+3*e^2) (hb : b % 2 = 1) (he : e % 2 = 1) : b^2 = e^2 := by
  obtain ⟨d,p,t,A,B,hd,ht,hp,_,hB⟩ := primitive_form h hb
  obtain ⟨f,q,w,C,E,hf,hw,hq,_,hE⟩ := primitive_form h' he
  have hpr : p.Prime := by by_contra hh; exact hn ⟨d,p,t,hd,ht,hh⟩
  have hqr : q.Prime := by by_contra hh; exact hn ⟨f,q,w,hf,hw,hh⟩
  obtain rfl := same_squarefree_prime (by omega) hpr hqr hd hf
  have hpm := mod_of_square_factor hm hd
  have hd' : d^2 = f^2 :=
    mul_right_cancel₀ (show (p : ℤ) ≠ 0 by omega) (hd.symm.trans hf)
  rw [hB,hE,mul_pow,mul_pow,hd',prime_form_unique hpr (by omega) hp hq]

lemma unique_pair_of_not_double {r y y' : ℕ} {z z' : ℤ}
    (hn : ¬ Double (24*r+11)) (h : r = T y + R z) (h' : r = T y' + R z') :
    y = y' ∧ z = z' := by
  have ha := (completion r y z).mp h
  have ha' := (completion r y' z').mp h'
  have hb := unique_abs_of_not_double (by omega) hn
    (a := 2*(3*z+1)) (b := 2*(y : ℤ)+1) (c := 2*(3*z'+1)) (e := 2*(y' : ℤ)+1)
    (by push_cast; exact ha) (by push_cast; exact ha') (by omega) (by omega)
  have hz : (2*(3*z+1))^2 = (2*(3*z'+1))^2 := by linarith
  have := sq_eq_sq_iff_eq_or_eq_neg.mp hb
  have := sq_eq_sq_iff_eq_or_eq_neg.mp hz
  omega

def Pass (n x : ℕ) : Prop := Q x ≤ n ∧ Good (24*(n-Q x)+11)

lemma two_iff (n : ℕ) :
    1 < a n ↔ (∃ x x', x ≠ x' ∧ Pass n x ∧ Pass n x') ∨
      ∃ x, Q x ≤ n ∧ Double (24*(n-Q x)+11) := by
  constructor
  · intro h
    obtain ⟨⟨x,y,z⟩,⟨x',y',z'⟩,hu,hv,hne⟩ := (Set.one_lt_ncard_iff (reps_finite n)).mp h
    have ha := (mem_reps_iff _ _ _ _).mp hu
    have hb := (mem_reps_iff _ _ _ _).mp hv
    by_cases hx : x = x'
    · subst x'
      refine .inr ⟨x,by omega,?_⟩
      by_contra hd
      obtain ⟨rfl,rfl⟩ := unique_pair_of_not_double hd (y := y) (z := z) (y' := y') (z' := z')
        (by omega) (by omega)
      exact hne rfl
    · exact .inl ⟨x,x',hx,⟨by omega,(good_remainder_iff (by omega)).mpr ⟨_,_,hu⟩⟩,
        by omega,(good_remainder_iff (by omega)).mpr ⟨_,_,hv⟩⟩
  · rintro (⟨x,x',hne,⟨hx,h⟩,hx',h'⟩ | ⟨x,hx,hd⟩)
    · exact two_of_good hx hx' hne h h'
    · exact two_of_double hx hd

def U (i : ℕ) := 30*i^2 + 5*i
def V (j : ℕ) := 5*j^2 + 5*j

lemma double_family (x i j : ℕ) : 1 < a (Q x + (1 + U i + V j)) := by
  let P : ℤ := 12*i+1
  let W : ℤ := 2*j+1
  have he : ((24*(1 + U i + V j)+11 : ℕ) : ℤ) = 5*(P^2+6*W^2) := by
    unfold U V P W
    push_cast
    ring
  have hm : Many (24*(1+U i+V j)+11) 2 := by
    apply many_of_pair (a := P+3*W) (b := P-2*W) (c := P-3*W) (e := P+2*W)
    · rw [he]
      ring
    · rw [he]
      ring
    · unfold P W
      omega
  exact hm.count (x := x) (r := 1 + U i + V j) rfl

lemma greedy_step {f : ℕ → ℕ} {n k : ℕ} (hf : f 0 = 0) (h : n < f k) :
    ∃ i < k, f i ≤ n ∧ n < f (i+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases le_or_gt (f k) n with hl|hl
    · exact ⟨k,by omega,hl,h⟩
    · obtain ⟨i,hi,hj⟩ := ih hl
      exact ⟨i,by omega,hj⟩

lemma Q_gap (x : ℕ) : Q (x+1) ≤ Q x + 4*(x+1)^3 := by
  unfold Q
  nlinarith

lemma double_near {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k^16) :
    ∃ m ≤ n, n-m < 108*k^3 ∧ 1 < a m := by
  have hu : n-1 < U (k^8) := by
    unfold U
    rw [← pow_mul, show 8 * 2 = (16 : ℕ) by rfl]
    omega
  obtain ⟨i,hi,h1,h2⟩ := greedy_step (by rfl) hu
  have h3 : n-1-U i < 60*k^8 := by
    unfold U at *
    rw [add_sq] at h2
    omega
  have hv : n-1-U i < V (4*k^4) := by
    unfold V
    rw [mul_pow,← pow_mul,show 4 * 2 = (8 : ℕ) by rfl]
    omega
  obtain ⟨j,hj,h4,h5⟩ := greedy_step (by rfl) hv
  have h6 : n-1-U i-V j < 40*k^4 := by
    unfold V at *
    rw [add_sq] at h5
    omega
  have hq : n-1-U i-V j < Q (3*k) := by
    have h7 : (3*k)^4 ≤ Q (3*k) := by unfold Q; nlinarith
    rw [mul_pow] at h7
    omega
  obtain ⟨x,hx,h8,h9⟩ := greedy_step (by rfl) hq
  have h10 := Nat.pow_le_pow_left (show x+1 ≤ 3*k by omega) 3
  rw [mul_pow] at h10
  have := Q_gap x
  exact ⟨_,by omega,by omega,double_family x i j⟩

def weight (m : ℕ) : ℤ := ∑ d ∈ m.divisors, jacobiSym (-6) d

open ArithmeticFunction in
lemma weight_mul {m n : ℕ} (hc : m.Coprime n) : weight (m*n) = weight m * weight n := by
  let f : ArithmeticFunction ℤ := ⟨fun k => if k = 0 then 0 else jacobiSym (-6) k,by simp⟩
  have hf : f.IsMultiplicative := by
    constructor
    · simp [f]
    · intro a b _
      by_cases ha : a = 0
      · simp [ha]
      by_cases hb : b = 0
      · simp [hb]
      simp [f,ha,hb,jacobiSym.mul_right' _ ha hb]
  have hw (k : ℕ) : weight k = ((zeta : ArithmeticFunction ℤ) * f) k := by
    rw [coe_zeta_mul_apply]
    refine Finset.sum_congr rfl ?_
    intro d hd
    simp [f,(Nat.pos_of_mem_divisors hd).ne']
  rw [hw,hw,hw]
  exact (isMultiplicative_zeta.natCast.mul hf).map_mul_of_coprime hc

lemma weight_at_inert {p : ℕ} (hp : p.Prime) (hi : jacobiSym (-6) p = -1) (k : ℕ) :
    weight (p^k) = if Even k then 1 else 0 := by
  rw [weight,Nat.sum_divisors_prime_pow hp]
  simp only [jacobiSym.pow_right,hi,neg_one_geom_sum]
  split_ifs <;> simp_all only [Nat.even_iff] <;> omega

lemma weight_inert_sq {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) (hi : jacobiSym (-6) p = -1) :
    weight (p^2*m) = weight m := by
  obtain ⟨k,r,hr,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  rw [← mul_assoc,← pow_add,weight_mul (hp.coprime_pow_of_not_dvd hr).symm,
    weight_mul (hp.coprime_pow_of_not_dvd hr).symm,weight_at_inert hp hi,weight_at_inert hp hi]
  split_ifs <;> simp_all only [Nat.even_iff] <;> omega

lemma weight_of_not_good {m : ℕ} (hm : m % 24 = 11) (h : ¬ Good m) : weight m = 0 := by
  rw [good_sieve_iff hm] at h
  push Not at h
  obtain ⟨p,hp,hi,_,ho⟩ := h
  obtain ⟨k,r,hr,he⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (show m ≠ 0 by omega) p hp.ne_one
  have hr' : r ≠ 0 := by intro hh; simp [he,hh] at hm
  have hk : m.factorization p = k := by
    rw [he,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hr', Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,hp.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd hr]
    simp
  rw [hk] at ho
  rw [he,weight_mul (hp.coprime_pow_of_not_dvd hr).symm,
    weight_at_inert hp ((inert_iff hp).mpr hi),if_neg ho,zero_mul]

lemma weight_remove {m d : ℕ} (hm : m ≠ 0) (hd : 0 < d)
    (h : ∀ p : ℕ, p.Prime → p ∣ d → jacobiSym (-6) p = -1) :
    weight (d^2*m) = weight m := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases ho : d = 1
    · simp [ho]
    obtain ⟨p,hp,v,he⟩ := Nat.exists_prime_and_dvd ho
    have hv : 0 < v := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at he; omega
    have hvd : v < d := by nlinarith [hp.one_lt]
    rw [he,mul_pow,mul_assoc,weight_inert_sq (by positivity) hp
      (h p hp ⟨v,he⟩)]
    apply ih v hvd hv
    exact fun q hq hqv => h q hq (hqv.trans ⟨p,by rw [he,mul_comm]⟩)

lemma lift_root {s q : ℕ} {t : ℤ} (hq : q.Prime) (hb : 3 < q) (hd : q ∣ s)
    (ht : (s : ℤ) ∣ t^2+6) : ∃ w : ℤ, ((s*q : ℕ) : ℤ) ∣ w^2+6 := by
  have hq' : (q : ℤ) ∣ s := by exact_mod_cast hd
  have hne : ¬ (q : ℤ) ∣ 2*t := by
    intro h
    have hh : (q : ℤ) ∣ 24 := by
      rw [show (24 : ℤ) = (t^2+6)*4-(2*t)*(2*t) by ring]
      exact dvd_sub (dvd_mul_of_dvd_left (hq'.trans ht) _) (dvd_mul_of_dvd_left h _)
    have h24 : q ∣ 24 := by exact_mod_cast hh
    rw [show 24 = 2^3*3 by rfl,hq.dvd_mul] at h24
    rcases h24 with h|h
    · have := Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h)
      omega
    · have := Nat.le_of_dvd (by decide) h
      omega
  have hc : IsCoprime (2*t) (q : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    change Nat.Coprime (2*t).natAbs (q : ℤ).natAbs
    rw [Int.natAbs_natCast,Nat.coprime_comm,hq.coprime_iff_not_dvd]
    simpa only [Int.natAbs_natCast] using (mt Int.natAbs_dvd_natAbs.mp hne)
  obtain ⟨u,v,hu⟩ := hc
  obtain ⟨c,hc⟩ := ht
  obtain ⟨b,hb⟩ := hq'
  refine ⟨t-s*c*u,c*v+b*c^2*u^2,?_⟩
  push_cast
  linear_combination hc - s*c*hu + s*c^2*u^2*hb

lemma root_mul_coprime {m n : ℕ} (hc : m.Coprime n)
    (hm : IsSquare ((-6 : ℤ) : ZMod m)) (hn : IsSquare ((-6 : ℤ) : ZMod n)) :
    IsSquare ((-6 : ℤ) : ZMod (m*n)) := by
  obtain ⟨x,hx⟩ := hm
  obtain ⟨y,hy⟩ := hn
  let e := ZMod.chineseRemainder hc
  refine ⟨e.symm (x,y),e.injective ?_⟩
  rw [map_mul,e.apply_symm_apply,map_intCast]
  exact Prod.ext hx hy

lemma extend_root {p q : ℕ} {t : ℤ} (hp : p.Prime) (hq : q.Prime) (hb : 3 < q)
    (ht : (p : ℤ) ∣ t^2+6) (hj : jacobiSym (-6) q ≠ -1) :
    ∃ w : ℤ, ((p*q*q : ℕ) : ℤ) ∣ w^2+6 := by
  have hh : ∃ w : ℤ, ((p*q : ℕ) : ℤ) ∣ w^2+6 := by
    by_cases he : p = q
    · exact lift_root hq hb (he ▸ dvd_rfl) ht
    have : Fact q.Prime := ⟨hq⟩
    apply (root_iff_square _).mpr
    apply root_mul_coprime ((Nat.coprime_primes hp hq).mpr he)
      ((root_iff_square p).mp ⟨t,ht⟩)
    by_contra h
    exact hj (ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr h)
  obtain ⟨w,hw⟩ := hh
  exact lift_root hq hb (dvd_mul_left _ _) hw

lemma weight_single {m : ℕ} (hm : m % 24 = 11) (h : Good m) (hn : ¬ Double m) :
    weight m = 2 := by
  obtain ⟨d,p,t,hd,ht⟩ := h
  have hp : p.Prime := by by_contra hh; exact hn ⟨d,p,t,hd,ht,hh⟩
  have hpc := mod_of_square_factor hm hd
  have he : m = d.natAbs^2*p := by rw [← Int.natAbs_sq d] at hd; exact_mod_cast hd
  have hpos : 0 < d.natAbs := by
    by_contra! hh
    simp [Nat.eq_zero_of_le_zero hh] at he
    omega
  have hi : ∀ q : ℕ, q.Prime → q ∣ d.natAbs → jacobiSym (-6) q = -1 := by
    intro q hq hdq
    by_contra hh
    have hqm : q ∣ m := by
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_pow hdq (by decide : 2 ≠ 0)) _
    have hb : 3 < q := by
      by_contra! hq'
      have := hq.two_le
      interval_cases q <;> omega
    obtain ⟨w,hw⟩ := extend_root hp hq hb ht hh
    obtain ⟨v,hv⟩ := hdq
    apply hn
    refine ⟨v,p*q*q,w,?_,hw,?_⟩
    · have hl : m = v^2*(p*q*q) := by rw [he,hv]; ring
      exact_mod_cast hl
    · intro hpr
      have hh' := (Nat.prime_dvd_prime_iff_eq hq hpr).mp (dvd_mul_left _ _)
      nlinarith [Nat.mul_le_mul_right (q*q) hp.one_lt]
  rw [he,weight_remove hp.ne_zero hpos hi]
  have hpw : weight (p^1) = 2 := by
    rw [weight,Nat.sum_divisors_prime_pow hp]
    simp [Finset.sum_range_succ,jacobi_eleven hpc]
  simpa using hpw

def score (n X : ℕ) : ℤ :=
  ∑ x ∈ Finset.range X, weight (24*(n-Q x)+11)

lemma two_of_score {n X : ℕ} (hX : ∀ x < X, Q x ≤ n) (h : 2 < score n X) : 1 < a n := by
  by_contra hn
  have hh (x : ℕ) (hx : x < X) : ¬ Double (24*(n-Q x)+11) :=
    fun hd => hn (two_of_double (hX x hx) hd)
  by_cases he : ∃ x < X, Good (24*(n-Q x)+11)
  · obtain ⟨x,hx,hg⟩ := he
    have hs : score n X = 2 := by
      rw [score,Finset.sum_eq_single_of_mem x (Finset.mem_range.mpr hx)]
      · exact weight_single (by omega) hg (hh x hx)
      · intro y hy hne
        apply weight_of_not_good (by omega)
        intro hgy
        exact hn (two_of_good (hX y (Finset.mem_range.mp hy)) (hX x hx) hne hgy hg)
    omega
  · push Not at he
    have hz : score n X = 0 := Finset.sum_eq_zero fun x hx =>
      weight_of_not_good (by omega) (he x (Finset.mem_range.mp hx))
    omega

lemma weight_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    0 ≤ weight (p^k) ∧ weight (p^k) ≤ weight (p^(2+k)) := by
  by_cases h : jacobiSym (-6) p = -1
  · rw [weight_at_inert hp h,weight_at_inert hp h]
    split_ifs <;> simp_all only [Nat.even_iff] <;> omega
  have hj : 0 ≤ jacobiSym (-6) p := by
    rcases jacobiSym.trichotomy (-6) p with h|h|h <;> omega
  simp only [weight,Nat.sum_divisors_prime_pow hp,jacobiSym.pow_right]
  exact ⟨Finset.sum_nonneg fun _ _ => pow_nonneg hj _,
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ => pow_nonneg hj _)⟩

lemma weight_nonneg (m : ℕ) : 0 ≤ weight m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp [weight]
  | one => simp [weight]
  | prime_pow p k hp _ => exact (weight_prime_pow hp k).1
  | coprime a b _ _ hc ha hb =>
    rw [weight_mul hc]
    exact mul_nonneg ha hb

lemma weight_square_mul {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    weight m ≤ weight (d^2*m) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases he : d = 1
    · simp [he]
    obtain ⟨p,hp,v,hv⟩ := Nat.exists_prime_and_dvd he
    have hv' : 0 < v := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hv; omega
    refine (ih v (by nlinarith [hp.one_lt]) hv').trans ?_
    obtain ⟨k,r,hr,hk⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (show v^2*m ≠ 0 by positivity) p hp.ne_one
    rw [hv,mul_pow,mul_assoc,hk,← mul_assoc,←pow_add,
      weight_mul (hp.coprime_pow_of_not_dvd hr).symm,
      weight_mul (hp.coprime_pow_of_not_dvd hr).symm]
    exact mul_le_mul_of_nonneg_right (weight_prime_pow hp k).2 (weight_nonneg r)

lemma weight_root {s : ℕ} {t : ℤ} (hs : s % 24 = 11) (ht : (s : ℤ) ∣ t^2+6) :
    2 ≤ weight s ∧ (¬s.Prime → 2 < weight s) := by
  have hj (d : ℕ) (hd : d ∈ s.divisors) : jacobiSym (-6) d = 1 := by
    have hds := (Nat.mem_divisors.mp hd).1
    have hne : jacobiSym (-6) d ≠ -1 := by
      intro he
      exact ZMod.nonsquare_of_jacobiSym_eq_neg_one he ((root_iff_square d).mp
        ⟨t,(show (d : ℤ) ∣ s by exact_mod_cast hds).trans ht⟩)
    have hh := jacobi_eleven hs
    obtain ⟨u,hu⟩ := hds
    have hd' : d ≠ 0 := by intro hh; simp [hh] at hu; omega
    have hu' : u ≠ 0 := by intro hh; simp [hh] at hu; omega
    rw [hu,jacobiSym.mul_right' _ hd' hu'] at hh
    rcases jacobiSym.trichotomy (-6) d with h|h|h
    · simp [h] at hh
    · exact h
    · contradiction
  have hw : weight s = s.divisors.card := by
    rw [weight,Finset.sum_congr rfl hj]
    simp
  have h1 : s ≠ 1 := by omega
  have h0 : s ≠ 0 := by omega
  have hsub : ({1,s} : Finset ℕ) ⊆ s.divisors := by
    intro d hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> simp [Nat.mem_divisors,h0]
  have hc : ({1,s} : Finset ℕ).card = 2 := by simp [Ne.symm h1]
  rw [hw]
  constructor
  · have := Finset.card_le_card hsub
    omega
  intro hn
  obtain ⟨p,hp,hps⟩ := Nat.exists_prime_and_dvd h1
  have hlt : ({1,s} : Finset ℕ) ⊂ s.divisors := by
    refine ⟨hsub,?_⟩
    intro he
    have h := he (Nat.mem_divisors.mpr ⟨hps,h0⟩)
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h|rfl
    · exact hp.ne_one h
    · contradiction
  have := Finset.card_lt_card hlt
  omega

lemma Good.weight_le {m : ℕ} (h : Good m) (hm : m % 24 = 11) : 2 ≤ weight m := by
  obtain ⟨d,s,t,hd,ht⟩ := h
  have hs := mod_of_square_factor hm hd
  have he : m = d.natAbs^2*s := by rw [← Int.natAbs_sq d] at hd; exact_mod_cast hd
  have hpos : 0 < d.natAbs := by
    by_contra! hh
    simp [Nat.eq_zero_of_le_zero hh] at he
    omega
  rw [he]
  exact (weight_root hs ht).1.trans (weight_square_mul hpos (by omega))

lemma Double.weight_lt {m : ℕ} (h : Double m) (hm : m % 24 = 11) : 2 < weight m := by
  obtain ⟨d,s,t,hd,ht,hn⟩ := h
  have hs := mod_of_square_factor hm hd
  have he : m = d.natAbs^2*s := by rw [← Int.natAbs_sq d] at hd; exact_mod_cast hd
  have hpos : 0 < d.natAbs := by
    by_contra! hh
    simp [Nat.eq_zero_of_le_zero hh] at he
    omega
  rw [he]
  exact ((weight_root hs ht).2 hn).trans_le (weight_square_mul hpos (by omega))

lemma two_iff_score {n X : ℕ} (hX : ∀ x, x < X ↔ Q x ≤ n) :
    1 < a n ↔ 2 < score n X := by
  refine ⟨?_,two_of_score (fun x => (hX x).mp)⟩
  rw [two_iff]
  have hle (s : Finset ℕ) (hs : s ⊆ Finset.range X) :
      (∑ x ∈ s, weight (24*(n-Q x)+11)) ≤ score n X :=
    Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => weight_nonneg _
  rintro (⟨x,y,hne,⟨hx,h⟩,hy,h'⟩ | ⟨x,hx,hd⟩)
  · have hs : ({x,y} : Finset ℕ) ⊆ Finset.range X := by
      simp [Finset.insert_subset_iff,(hX x).mpr hx,(hX y).mpr hy]
    have hh := hle _ hs
    rw [Finset.sum_pair hne] at hh
    have := h.weight_le (by omega)
    have := h'.weight_le (by omega)
    omega
  · have hh := hle {x} (by simp [(hX x).mpr hx])
    rw [Finset.sum_singleton] at hh
    exact (hd.weight_lt (by omega)).trans_le hh

lemma jacobi_complement {m d e : ℕ} (hm : m % 24 = 11) (he : d*e = m) :
    jacobiSym (-6) d = jacobiSym (-6) e := by
  have hd : d ≠ 0 := by intro h; simp [h] at he; omega
  have he' : e ≠ 0 := by intro h; simp [h] at he; omega
  have hj := jacobi_eleven hm
  rw [← he,jacobiSym.mul_right' _ hd he'] at hj
  rcases jacobiSym.trichotomy (-6) d with h|h|h <;> rw [h] at hj <;> omega

def smallWeight (m : ℕ) : ℤ :=
  ∑ d ∈ m.divisors, if d^2 ≤ m then jacobiSym (-6) d else 0

lemma weight_split {m : ℕ} (hm : m % 24 = 11) : weight m = 2*smallWeight m := by
  let g (d : ℕ) : ℤ := if d^2 ≤ m then jacobiSym (-6) d else 0
  change (∑ d ∈ m.divisors, jacobiSym (-6) d) = 2*∑ d ∈ m.divisors, g d
  rw [two_mul,← Nat.sum_divisorsAntidiagonal (fun d _ => jacobiSym (-6) d),
    ← Nat.sum_divisorsAntidiagonal (fun d _ => g d)]
  conv_rhs =>
    rhs
    rw [Nat.sum_divisorsAntidiagonal (fun d _ => g d),← Nat.sum_divisorsAntidiagonal' (fun _ d => g d)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨d,e⟩ h
  have he : d*e = m := (Nat.mem_divisorsAntidiagonal.mp h).1
  have hne : d ≠ e := by
    rintro rfl
    have hsq := sq_mod_four (d : ℤ)
    rw [← sq] at he
    have he' : (d : ℤ)^2 = m := by exact_mod_cast he
    omega
  dsimp [g]
  rcases lt_or_gt_of_ne hne with h|h
  · rw [if_pos (by nlinarith : d^2 ≤ m),if_neg (by nlinarith : ¬ e^2 ≤ m),add_zero]
  · rw [if_pos (by nlinarith : e^2 ≤ m),if_neg (by nlinarith : ¬ d^2 ≤ m),zero_add]
    exact jacobi_complement hm he

lemma exists_beyond (n : ℕ) : ∃ x, n < Q x := by
  refine ⟨n+1,?_⟩
  have h : n+1 ≤ Q (n+1) := (Nat.le_pow (by decide : 0 < 3)).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  omega

noncomputable def width (n : ℕ) := Nat.find (exists_beyond n)

lemma lt_width (n x : ℕ) : x < width n ↔ Q x ≤ n := by
  constructor
  · intro h
    exact le_of_not_gt (Nat.find_min (exists_beyond n) h)
  · intro h
    by_contra! he
    exact (Nat.find_spec (exists_beyond n)).not_ge ((Q_mono he).trans h)

def hit (n d x : ℕ) : Prop :=
  24 * Q x + d^2 ≤ 24*n+11 ∧ 24 * Q x ≡ 24*n+11 [MOD d]

instance hitDecidable (n d x : ℕ) : Decidable (hit n d x) := by
  unfold hit
  infer_instance

lemma hit_iff {n x : ℕ} (hx : Q x ≤ n) (d : ℕ) :
    hit n d x ↔ d^2 ≤ 24*(n-Q x)+11 ∧ d ∣ 24*(n-Q x)+11 := by
  unfold hit
  rw [Nat.modEq_iff_dvd' (by omega),show 24*n+11-24*Q x = 24*(n-Q x)+11 by omega]
  omega

lemma smallWeight_as_sum {n x : ℕ} (hx : Q x ≤ n) :
    smallWeight (24*(n-Q x)+11) =
      ∑ d ∈ Finset.range ((24*n+11).sqrt+1), if hit n d x then jacobiSym (-6) d else 0 := by
  let m := 24*(n-Q x)+11
  let S := m.divisors.filter (fun d => d^2 ≤ m)
  have hsub : S ⊆ Finset.range ((24*n+11).sqrt+1) := by
    intro d hd
    have hh := (Finset.mem_filter.mp hd).2
    rw [Finset.mem_range,Nat.lt_succ_iff,Nat.le_sqrt]
    dsimp [m] at hh
    rw [← sq]
    omega
  have he (d : ℕ) : d ∈ S ↔ hit n d x := by
    rw [hit_iff hx]
    simp [S,Nat.mem_divisors,m,and_comm]
  rw [smallWeight,← Finset.sum_filter,← Finset.sum_filter]
  have hh : S = (Finset.range ((24*n+11).sqrt+1)).filter (fun d => hit n d x) := by
    ext d
    conv_rhs => rw [Finset.mem_filter,← he]
    exact ⟨fun hd => ⟨hsub hd,hd⟩,And.right⟩
  exact congrArg (fun t : Finset ℕ => ∑ d ∈ t, jacobiSym (-6) d) hh

noncomputable def hits (n d : ℕ) : ℕ :=
  ((Finset.range (width n)).filter (hit n d)).card

noncomputable def signedCount (n : ℕ) : ℤ :=
  ∑ d ∈ Finset.range ((24*n+11).sqrt+1), jacobiSym (-6) d * hits n d

lemma score_eq_signedCount (n : ℕ) : score n (width n) = 2*signedCount n := by
  unfold score signedCount
  calc
    _ = ∑ x ∈ Finset.range (width n),
          2 * ∑ d ∈ Finset.range ((24*n+11).sqrt+1),
            if hit n d x then jacobiSym (-6) d else 0 := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      rw [weight_split (by omega),smallWeight_as_sum ((lt_width n x).mp (Finset.mem_range.mp hx))]
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro d _
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm,hits]

lemma two_iff_signedCount (n : ℕ) : 1 < a n ↔ 1 < signedCount n := by
  rw [two_iff_score (lt_width n),score_eq_signedCount]
  omega

lemma solved_range {n : ℕ} (h : n ≤ 1000000) :
    0 < a n ∧ (1428 < n ∧ a n = 1 ↔ n ∈ listed) := by
  rcases le_or_gt n 78610 with hu|hl
  · refine ⟨pos_small hu,fun ⟨h1,h2⟩ => (unique_small h1 hu).mp h2,fun he =>
      ⟨(listed_bounds he).1,(unique_small (listed_bounds he).1 hu).mpr he⟩⟩
  · have := two_through_million hl h
    have hh : n ∉ listed := fun hx => hl.not_ge (listed_bounds hx).2
    exact ⟨by omega,fun h1 => False.elim (this.ne h1.2.symm),fun h1 => False.elim (hh h1)⟩

lemma reduction_iff :
    ((∀ n : ℕ, 0 < a n) ∧ {n : ℕ | 1428 < n ∧ a n = 1} = listed) ↔
    ∀ n : ℕ, 1000000 < n → 1 < signedCount n := by
  constructor
  · rintro ⟨hp,hu⟩ n hn
    rw [← two_iff_signedCount]
    have hh : a n ≠ 1 := by
      intro he
      have hm : n ∈ listed := hu ▸ (show n ∈ {k : ℕ | 1428 < k ∧ a k = 1} from ⟨by omega,he⟩)
      have := listed_bounds hm
      omega
    have := hp n
    omega
  · intro hh
    apply reduce_to_tail
    intro n hn
    rcases le_or_gt n 1000000 with h|h
    · exact two_through_million hn h
    · exact (two_iff_signedCount n).mpr (hh n h)

section Sieve

open Finset

def forbidden (n p : ℕ) := (range p).filter (fun x => 24*Q x ≡ 24*n+11 [MOD p])

lemma forbidden_mod {n p x : ℕ} (hp : 0 < p) :
    x % p ∈ forbidden n p ↔ 24*Q x ≡ 24*n+11 [MOD p] := by
  rw [forbidden,mem_filter,mem_range,and_iff_right (Nat.mod_lt x hp)]
  have h : x % p ≡ x [MOD p] := Nat.mod_mod _ _
  have ht := (Q_mod h).mul_left 24
  exact ⟨ht.symm.trans,ht.trans⟩

open Polynomial in
lemma forbidden_card (n : ℕ) {p : ℕ} (hp : p.Prime) (hb : 12 < p % 24) :
    (forbidden n p).card ≤ 4 := by
  have : Fact p.Prime := ⟨hp⟩
  have ht : 3 < p := by have := Nat.mod_le p 24; omega
  have hnd : ¬ p ∣ 24 := by
    rw [show 24 = 2^3 * 3 by decide,hp.dvd_mul]
    rintro (h|h)
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h)
      omega
    · have := Nat.le_of_dvd (by decide) h
      omega
  have h24 : (24 : ZMod p) ≠ 0 := by
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 24 p).mp hnd
  let F : Polynomial (ZMod p) :=
    C 24 * (X^3 * (X + C 1)) - C (24*(n : ZMod p)+11)
  have hdeg : F.natDegree = 4 := by
    unfold F
    rw [natDegree_sub_C,natDegree_C_mul h24,natDegree_mul (by simp) (X_add_C_ne_zero _),
      natDegree_X_pow,natDegree_X_add_C]
  have hnz : F ≠ 0 := by intro hh; simp [hh] at hdeg
  calc
    _ ≤ F.roots.toFinset.card := by
      refine card_le_card_of_injOn (fun x : ℕ => (x : ZMod p)) ?_ ?_
      · intro x hx
        have hu := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (mem_filter.mp hx).2
        change (x : ZMod p) ∈ F.roots.toFinset
        rw [Multiset.mem_toFinset,mem_roots hnz,IsRoot]
        unfold Q at hu
        push_cast at hu
        simp [F,hu]
      · intro x hx y hy hxy
        have hm := (ZMod.natCast_eq_natCast_iff x y p).mp hxy
        simpa only [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hx).1),
          Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hy).1)] using hm
    _ ≤ _ := F.roots.toFinset_card_le.trans ((card_roots' F).trans_eq hdeg)

lemma class_bounds (L a : ℕ) {M : ℕ} (hM : 0 < M) :
    let c := ((range L).filter (fun i => i ≡ a [MOD M])).card
    L / M ≤ c ∧ c ≤ L / M + 1 := by
  let S := (range L).filter (fun i => i ≡ a [MOD M])
  have hl : (range (L/M)).card ≤ S.card := by
    refine card_le_card_of_injOn (fun j => a%M + M*j) ?_ ?_
    · intro j hj
      have hlt := mem_range.mp hj
      have hb := Nat.mul_le_mul_left M (show j+1 ≤ L/M from hlt)
      have := Nat.div_add_mod L M
      have := Nat.mod_lt a hM
      rw [mul_add,mul_one] at hb
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),by simp [Nat.ModEq]⟩
    · intro i _ j _ he
      exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel he)
  have hu : S.card ≤ (range (L/M+1)).card := by
    refine card_le_card_of_injOn (fun j => j / M) ?_ ?_
    · intro j hj
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (Nat.le_of_lt (mem_range.mp (mem_filter.mp hj).1))))
    · intro i hi j hj he
      have hmod : i%M = j%M :=
        (show i%M = a%M from (mem_filter.mp hi).2).trans (mem_filter.mp hj).2.symm
      have h1 := Nat.div_add_mod i M
      have h2 := Nat.div_add_mod j M
      change i/M = j/M at he
      rw [hmod,he] at h1
      exact h1.symm.trans h2
  rw [card_range] at hl hu
  exact ⟨hl,hu⟩

def survivors (n L : ℕ) (S : Finset ℕ) (M a : ℕ) :=
  (range L).filter fun i => i ≡ a [MOD M] ∧ ∀ p ∈ S, i % p ∉ forbidden n p

def density (n : ℕ) (S : Finset ℕ) : ℚ :=
  ∏ p ∈ S, (1 - (forbidden n p).card / (p : ℚ))
def cost (n : ℕ) (S : Finset ℕ) : ℚ :=
  ∏ p ∈ S, (1 + ((forbidden n p).card : ℚ))

lemma survivors_step (n L M a p : ℕ) (S : Finset ℕ) (hc : M.Coprime p) :
    ((survivors n L (insert p S) M a).card : ℚ) = (survivors n L S M a).card -
      ∑ b ∈ forbidden n p, ((survivors n L S (M*p) (Nat.chineseRemainder hc a b)).card : ℚ) := by
  let A := survivors n L S M a
  let B := forbidden n p
  have he : survivors n L (insert p S) M a = A.filter (fun i => i % p ∉ B) := by
    ext i
    simp [A,B,survivors,and_left_comm,and_comm]
  have hs (b : ℕ) (hb : b ∈ B) :
      survivors n L S (M*p) (Nat.chineseRemainder hc a b) = A.filter (fun i => i%p = b) := by
    let r : ℕ := Nat.chineseRemainder hc a b
    have hr : r ≡ a [MOD M] := (Nat.chineseRemainder hc a b).prop.1
    have hr' : r ≡ b [MOD p] := (Nat.chineseRemainder hc a b).prop.2
    have hb' : b < p := mem_range.mp (mem_filter.mp hb).1
    have he' (i : ℕ) : i ≡ r [MOD M*p] ↔ i ≡ a [MOD M] ∧ i%p = b := by
      rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
      have hh : r%p = b := (show r%p = b%p from hr').trans (Nat.mod_eq_of_lt hb')
      unfold Nat.ModEq at *
      rw [hr,hh]
    change survivors n L S (M*p) r = _
    ext i
    simp [survivors,A,he',and_assoc,and_left_comm,and_comm]
  rw [he,Finset.sum_congr (s₁ := B) (s₂ := B) rfl
    (g := fun b => ((A.filter fun i => i%p = b).card : ℚ))
    (fun b hb => congrArg (fun s : Finset ℕ => (s.card : ℚ)) (hs b hb))]
  simp_rw [← Finset.sum_boole]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_ite_eq]
  change _ = (A.card : ℚ) - _
  rw [eq_sub_iff_add_eq,← sum_add_distrib]
  trans ∑ _ ∈ A, (1 : ℚ)
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h : i % p ∈ B <;> simp [h]
  · simp

lemma survivors_empty (n L a : ℕ) {M : ℕ} (hM : 0 < M) :
    |((survivors n L ∅ M a).card : ℚ) - L/M| ≤ 1 := by
  simp only [survivors,notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
  let c := ((range L).filter (fun i => i ≡ a [MOD M])).card
  have hc : L / M ≤ c ∧ c ≤ L / M + 1 := class_bounds L a hM
  have ht := Nat.div_add_mod L M
  have hl : L ≤ (c+1)*M := by
    have h := Nat.mul_le_mul_left M hc.1
    have := Nat.mod_lt L hM
    rw [mul_comm, mul_add,mul_one]
    omega
  have hu : c*M ≤ L+M := by
    have h := Nat.mul_le_mul_left M hc.2
    rw [mul_add,mul_one] at h
    rw [mul_comm]
    omega
  have hm : (0 : ℚ) < M := by positivity
  have h1 : (L : ℚ) ≤ (c+1 : ℚ)*M := by exact_mod_cast hl
  have h2 : (c : ℚ)*M ≤ L+(M : ℚ) := by exact_mod_cast hu
  change |(c : ℚ) - L/M| ≤ 1
  rw [abs_le]
  constructor
  · linarith [(div_le_iff₀ hm).mpr h1]
  · have h3 : (c : ℚ)-1 ≤ L/M := (le_div_iff₀ hm).mpr (by linarith)
    linarith
