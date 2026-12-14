import OMAStatements.S_oeis_a262982

-- Problem: A262982: Number of ordered ways to write n as x^4 + phi(y^2) + z*(z+1)/2 with x >= 0, y > 0 and z > 0, where phi(.) is Euler's totient func
-- Upstream: formal-conjectures statements/oeis-a262982.lean:0 (declaration OMA.S_oeis_a262982.main)

-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_oeis_a262982
namespace Sun262982

def tri (z : ℕ) := z * (z + 1) / 2

lemma tri_twice (z : ℕ) : 2 * tri z = z * (z + 1) := by
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd z with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * (z + 1), by rw [hk]; ring⟩
  · exact ⟨z * (k + 1), by rw [hk]; ring⟩

def reps (n : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {v | 0 < v.2.1 ∧ 0 < v.2.2 ∧ v.1^4 + (v.2.1^2).totient + tri v.2.2 = n}

lemma square_weight (y : ℕ) (hy : 0 < y) : (y^2).totient = y * y.totient := by
  have h := Nat.totient_gcd_mul_totient_mul y y
  rw [Nat.gcd_self, ← pow_two, mul_assoc, mul_comm y.totient y] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hy) h

lemma reps_finite (n : ℕ) : (reps n).Finite := by
  apply ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n))).subset
  rintro ⟨x,y,z⟩ ⟨hy,hz,h⟩
  change 0 < y at hy
  change 0 < z at hz
  change x^4 + (y^2).totient + tri z = n at h
  rw [square_weight y hy] at h
  have hx := Nat.le_self_pow (n := 4) (by decide) x
  have hw := Nat.le_mul_of_pos_right y (Nat.totient_pos.mpr hy)
  have ht : z ≤ tri z := by nlinarith [tri_twice z]
  exact ⟨show x ≤ n by omega, show y ≤ n by omega, show z ≤ n by omega⟩

open Finset
namespace Certificate

-- Bitset method for this sequence
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a262982.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a262982.R2.H1.lean (via LTS Wiki)
def tris (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => (tris i k) ||| (tris (i+2^k) k <<< (tri (i+2^k)-tri i))
def fastPhi : ℕ → ℕ → ℕ
  | 0, n => n
  | k+1,n => if n ≤ 1 then n else
    let p := n.minFac
    let q := n/p
    fastPhi k q * (if q%p = 0 then p else p-1)
def W (i : ℕ) := i * fastPhi 20 i
def shifts (m : ℕ) (j : ℕ) : ℕ :=
  (List.range j).foldl (fun a i => a ||| (m <<< W (i+1))) 0
def multi (m : ℕ) (k : ℕ) :=
  (List.range k).foldl (fun a i =>
     let hit := m <<< (i^4)
     (a.1 ||| hit, a.2 ||| (a.1 &&& hit))) ((0,0) : ℕ × ℕ)
def failx := [0,1,2,6,7,10,11,20,25,26,32,40,82,89,101,105,120,183,305,416,470,500,725,6135,7460,25430,90285].foldl (fun a i => a ||| (1 <<< i)) (0 : ℕ)
def mask (n : ℕ) : ℕ := (1 <<< n)-1

def triangles := (tris 1 12 <<< 1) ||| (tris 4097 11 <<< tri 4097)
def yz := shifts triangles 2000
def exactBits := (multi yz 66).2


lemma fastPhi_eq (k n : ℕ) (hn : n ≤ 2^k) : fastPhi k n = n.totient := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at hn
    interval_cases n <;> simp [fastPhi]
  | succ k ih =>
    rw [fastPhi]
    split_ifs with h
    · interval_cases n <;> simp
    let p := n.minFac
    let q := n/p
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have he : p*q = n := Nat.mul_div_cancel' (Nat.minFac_dvd _)
    have hq : q ≤ 2^k := by
      rw [pow_succ] at hn
      nlinarith [Nat.mul_le_mul_right q hp.two_le]
    change fastPhi k q * (if q%p=0 then p else p-1) = _
    rw [ih q hq]
    split
    next hd =>
      rw [← he, Nat.totient_mul_of_prime_of_dvd hp (Nat.dvd_of_mod_eq_zero hd), mul_comm]
    next hd =>
      have hd' : ¬p ∣ q := fun h' => hd (Nat.mod_eq_zero_of_dvd h')
      rw [← he, Nat.totient_mul (hp.coprime_iff_not_dvd.mpr hd'), Nat.totient_prime hp, mul_comm]

lemma W_eq {y : ℕ} (hy : 0 < y) (hy' : y ≤ 2^20) : W y = (y^2).totient := by
  rw [W, fastPhi_eq _ _ hy', square_weight y hy]

lemma hit_shift {b d n : ℕ} (h : (b <<< d).testBit n = true) :
    ∃ r, b.testBit r = true ∧ r+d = n := by
  simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨n-d,h.2, Nat.sub_add_cancel h.1⟩

lemma hit_tri {i k n : ℕ} (hi : 0 < i) (h : (tris i k).testBit n = true) :
    ∃ z > 0, tri z = n + tri i := by
  induction k generalizing i n with
  | zero =>
    have : n = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
    exact ⟨i,hi,by omega⟩
  | succ k ih =>
    rw [tris, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih hi h
    obtain ⟨r,hr,hr'⟩ := hit_shift h
    obtain ⟨z,hz,hz'⟩ := ih (by positivity) hr
    have hle : tri i ≤ tri (i+2^k) :=
      Nat.div_le_div_right (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.add_le_add_right (Nat.le_add_right _ _) 1))
    exact ⟨z,hz,by omega⟩

lemma triangles_sound {n : ℕ} (h : triangles.testBit n = true) :
    ∃ z > 0, tri z = n := by
  rw [triangles, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨r,hr,hr'⟩ := hit_shift h
    obtain ⟨z,hz,hz'⟩ := hit_tri (by decide) hr
    exact ⟨z,hz, hz'.trans hr'⟩
  · obtain ⟨r,hr,hr'⟩ := hit_shift h
    obtain ⟨z,hz,hz'⟩ := hit_tri (by decide) hr
    exact ⟨z,hz, hz'.trans hr'⟩


lemma shifts_sound {j m n : ℕ} (h : (shifts m j).testBit n = true) :
    ∃ i < j, ∃ r, m.testBit r = true ∧ r+W (i+1) = n := by
  induction j with
  | zero => simp [shifts] at h
  | succ j ih =>
    rw [show shifts m (j+1) = shifts m j ||| (m <<< W (j+1)) by
      simp [shifts,List.range_succ], Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨i,hi,hi'⟩ := ih h
      exact ⟨i,by omega,hi'⟩
    · exact ⟨j,by omega,hit_shift h⟩

lemma layer_sound {x n : ℕ} (h : (yz <<< x^4).testBit n = true) :
    ∃ u ∈ reps n, u.1 = x := by
  obtain ⟨r,hr,hr'⟩ := hit_shift h
  obtain ⟨i,hi,k,hk,hk'⟩ := shifts_sound (j := 2000) (m := triangles) hr
  obtain ⟨z,hz,hz'⟩ := triangles_sound hk
  rw [W_eq (by omega) (by omega)] at hk'
  exact ⟨(x,i+1,z),⟨i.succ_pos,hz,show x^4+((i+1)^2).totient+tri z = n by omega⟩,rfl⟩

lemma multi_succ (m k : ℕ) : multi m (k+1) =
    ((multi m k).1 ||| (m <<< k^4),
     (multi m k).2 ||| ((multi m k).1 &&& (m <<< k^4))) := by
  simp [multi,List.range_succ]

lemma multi_sound {n k : ℕ} :
    ((multi yz k).1.testBit n = true → ∃ u ∈ reps n, u.1 < k) ∧
    ((multi yz k).2.testBit n = true → 1 < a n) := by
  induction k with
  | zero => simp [multi]
  | succ k ih =>
    rw [multi_succ]
    simp only [Nat.testBit_or, Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true]
    constructor
    · rintro (h|h)
      · obtain ⟨u,hu,hu'⟩ := ih.1 h
        exact ⟨u,hu,by omega⟩
      · obtain ⟨u,hu,hu'⟩ := layer_sound h
        exact ⟨u,hu,by omega⟩
    · rintro (h|⟨h₁,h₂⟩)
      · exact ih.2 h
      obtain ⟨u,hu,hu'⟩ := ih.1 h₁
      obtain ⟨v,hv,hv'⟩ := layer_sound h₂
      exact (Set.one_lt_ncard (reps_finite n)).mpr
        ⟨u,hu,v,hv,fun e => by rw [e,hv'] at hu'; omega⟩



def exceptional : Finset ℕ := {2,6,20,26,40,82,89,105,305,416,470,725,6135,25430,90285}

def small : List (ℕ × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [
  (2, (0, 1, 1), (0, 1, 1)),
  (6, (1, 2, 2), (1, 2, 2)),
  (7, (0, 1, 3), (0, 3, 1)),
  (10, (1, 3, 2), (1, 4, 1)),
  (11, (0, 1, 4), (0, 4, 2)),
  (20, (2, 1, 2), (2, 1, 2)),
  (25, (2, 3, 2), (2, 4, 1)),
  (26, (0, 5, 3), (0, 5, 3)),
  (32, (2, 1, 5), (2, 3, 4)),
  (40, (0, 6, 7), (0, 6, 7)),
  (82, (0, 9, 7), (0, 9, 7)),
  (89, (3, 2, 3), (3, 2, 3)),
  (101, (2, 10, 9), (2, 14, 1)),
  (105, (0, 14, 6), (0, 14, 6)),
  (120, (0, 7, 12), (0, 14, 8)),
  (183, (0, 6, 18), (0, 16, 10)),
  (305, (4, 12, 1), (4, 12, 1)),
  (416, (4, 10, 15), (4, 10, 15)),
  (470, (2, 12, 28), (2, 12, 28)),
  (500, (4, 9, 19), (4, 18, 16)),
  (725, (2, 3, 37), (2, 3, 37)),
  (6135, (6, 81, 30), (6, 81, 30)),
  (7460, (5, 35, 109), (5, 130, 34)),
  (25430, (5, 152, 166), (5, 152, 166)),
  (90285, (16, 212, 73), (16, 212, 73))]

def valid (n : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  decide (0 < t.2.1 ∧ t.2.1 ≤ 2^20 ∧ 0 < t.2.2 ∧ t.1^4 + W t.2.1 + tri t.2.2 = n)

lemma valid_mem {n : ℕ} {t : ℕ × ℕ × ℕ} (h : valid n t) : t ∈ reps n := by
  obtain ⟨hy,hy',hz,he⟩ := of_decide_eq_true h
  rw [W_eq hy hy'] at he
  exact ⟨hy,hz,he⟩

def bits : List ℕ → ℕ
  | [] => 0
  | i::l => (1 <<< i) ||| bits l

lemma bits_sound {n : ℕ} {l : List ℕ} (h : (bits l).testBit n = true) : n ∈ l := by
  induction l with
  | nil => simp [bits] at h
  | cons i l ih =>
    rw [bits, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨r,hr,he⟩ := hit_shift h
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hr
      exact List.mem_cons.mpr (.inl (by omega))
    · exact List.mem_cons.mpr (.inr (ih h))

lemma table_check : small.all (fun v => valid v.1 v.2.1 && valid v.1 v.2.2 &&
    decide (v.1 ∈ exceptional ∨ v.2.1 ≠ v.2.2)) = true := by decide +kernel

lemma table_sound {n : ℕ} (hn : 1 < n) (h : failx.testBit n = true) :
    0 < a n ∧ (a n = 1 → n ∈ exceptional) := by
  rw [show failx = bits (0::1::small.map Prod.fst) by decide +kernel] at h
  have hm := bits_sound h
  simp only [List.mem_cons,List.mem_map] at hm
  rcases hm with h|h|⟨⟨i,u,v⟩,hv,he⟩
  · omega
  · omega
  change i = n at he
  subst i
  have hc := List.all_eq_true.mp table_check _ hv
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  have hu := valid_mem hc.1.1
  refine ⟨(Set.ncard_pos (reps_finite n)).mpr ⟨u,hu⟩,fun ha => ?_⟩
  rcases hc.2 with h|h
  · exact h
  · have hgt : 1 < a n := (Set.one_lt_ncard (reps_finite n)).mpr
      ⟨u,hu,v,valid_mem hc.1.2,h⟩
    omega

lemma range_from_bits {b M : ℕ} (hc : ((b ||| failx) &&& mask M) = mask M)
    (hb : ∀ j, b.testBit j = true → 1 < a j)
    (n : ℕ) (hn : 1 < n) (hM : n < M) :
    0 < a n ∧ (a n = 1 → n ∈ exceptional) := by
  have h := congrArg (fun r => Nat.testBit r n) hc
  have ht : (mask M).testBit n = true := by
    rw [mask, Nat.shiftLeft_eq, one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true hM]
  simp only [Nat.testBit_and, Nat.testBit_or, ht,Bool.and_true, Bool.or_eq_true] at h
  rcases h with h|h
  · have := hb n h
    exact ⟨by omega,fun _ => by omega⟩
  · exact table_sound hn h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checked : ((exactBits ||| failx) &&& mask 18000001) = mask 18000001 := by
  decide +kernel

set_option maxRecDepth 30000 in
theorem finite_range (n : ℕ) (hn : 1 < n) (hmax : n ≤ 18000000) :
    0 < a n ∧ (a n = 1 → n ∈ exceptional) :=
  range_from_bits (M := 18000001) (b := exactBits) checked
    (fun j => (multi_sound (n := j) (k := 66)).2) n hn (Nat.lt_succ_of_le hmax)

theorem reduce_to_tail (h : ∀ n : ℕ, 18000000 < n → 1 < a n) :
    ∀ n : ℕ, 1 < n → 0 < a n ∧ (a n = 1 → n ∈ exceptional) := by
  intro n hn
  by_cases hmax : n ≤ 18000000
  · exact finite_range n hn hmax
  · have := h n (by omega)
    exact ⟨by omega,fun _ => by omega⟩
end Certificate
namespace Exact
open Certificate

lemma factor_prod (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p) ≤ 2*(∏ p ∈ s, (p-1))^2 := by
  have h (t : Finset ℕ) (ht : t ⊆ s) (h2 : 2 ∉ t) :
      (∏ p ∈ t, p) ≤ (∏ p ∈ t, (p-1))^2 := by
    rw [← prod_pow]
    refine prod_le_prod' fun i hi => ?_
    have hi' := (hp i (ht hi)).two_le
    have hi'' : i ≠ 2 := fun he => h2 (he ▸ hi)
    have hu : 2 ≤ i-1 := by omega
    nlinarith [show i-1+1=i by omega]
  by_cases ht : 2 ∈ s
  · have h' := h _ (erase_subset 2 s) (by simp)
    rw [← mul_prod_erase s (fun p => p) ht, ← mul_prod_erase s (fun p => p-1) ht]
    simpa using Nat.mul_le_mul_left 2 h'
  · exact (h _ (Subset.refl _) ht).trans (by omega)

lemma totient_bound {y : ℕ} (hy : 0 < y) : y ≤ 2*y.totient^2 := by
  let P := ∏ p ∈ y.primeFactors, p
  let Q := ∏ p ∈ y.primeFactors, (p-1)
  have hp : 0 < P := prod_pos fun p h => (Nat.mem_primeFactors.mp h).1.pos
  have hf : P ≤ 2*Q^2 := factor_prod _ (fun _ h => (Nat.mem_primeFactors.mp h).1)
  have hP : P ≤ y := Nat.le_of_dvd hy y.prod_primeFactors_dvd
  have he : y.totient*P = y*Q := Nat.totient_mul_prod_primeFactors _
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < P^2)
  calc
    _ = y*P*P := by ring
    _ ≤ y*y*(2*Q^2) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hP) hf
    _ = 2*(y*Q)^2 := by ring
    _ = _ := by rw [← he];ring

lemma bounds {n x y z : ℕ} (hn : n ≤ 90285) (h : (x,y,z) ∈ reps n) :
    x < 18 ∧ y ≤ 3000 ∧ z ≤ 512 := by
  obtain ⟨hy,_,h⟩ := h
  change 0 < y at hy
  change x^4+(y^2).totient+tri z = n at h
  rw [square_weight y hy] at h
  have hw : y*y.totient ≤ 90285 := by omega
  have hh : y^3 ≤ 2*90285^2 := by
    nlinarith only [Nat.pow_le_pow_left hw 2,Nat.mul_le_mul_left (y^2) (totient_bound hy)]
  refine ⟨?_,?_,?_⟩
  · by_contra! h'
    have := Nat.pow_le_pow_left h' 4;omega
  · by_contra! h'
    have := Nat.pow_le_pow_left (show 3001 ≤ y from h') 3;omega
  · by_contra! h'
    nlinarith [tri_twice z,show tri z ≤ 90285 by omega]

lemma tris_complete {i k z : ℕ} (hi : i ≤ z) (hu : z < i+2^k) :
    (tris i k).testBit (tri z-tri i) = true := by
  induction k generalizing i with
  | zero =>
    have : z=i := by norm_num at hu;omega
    simp [this,tris]
  | succ k ih =>
    rw [tris,Nat.testBit_or,Bool.or_eq_true]
    rw [pow_succ] at hu
    by_cases hl : z < i+2^k
    · exact Or.inl (ih hi hl)
    right
    have hm : Monotone tri := fun _ _ h => Nat.div_le_div_right
      (Nat.mul_le_mul h (Nat.add_le_add_right h 1))
    have h₁ := hm (show i+2^k ≤ z by omega)
    have h₂ := hm (show i ≤ i+2^k by omega)
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,
      show tri z-tri i-(tri (i+2^k)-tri i) = tri z-tri (i+2^k) by omega]
    exact ⟨decide_eq_true (by omega),ih (by omega) (by omega)⟩


def tBits := tris 1 9 <<< 1
def xBits := (multi tBits 18).1

lemma tBits_hit {z : ℕ} (hz : 0 < z) (hu : z ≤ 512) :
    tBits.testBit (tri z) = true := by
  have h := tris_complete (k := 9) (i := 1) hz (by omega)
  have := tri_twice z
  rw [tBits,Nat.testBit_shiftLeft,Bool.and_eq_true]
  exact ⟨decide_eq_true (by nlinarith),h⟩

lemma xBits_hit {x z : ℕ} (hx : x < 18) (hz : 0 < z) (hu : z ≤ 512) :
    xBits.testBit (x^4+tri z) = true := by
  suffices ∀ k : ℕ, x < k → (multi tBits k).1.testBit (x^4+tri z) = true from this 18 hx
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro h
    rw [multi_succ,Nat.testBit_or,Bool.or_eq_true]
    by_cases he : x=k
    · subst k
      right
      rw [Nat.testBit_shiftLeft,Nat.add_sub_cancel_left,Bool.and_eq_true]
      exact ⟨decide_eq_true (by omega), tBits_hit hz hu⟩
    · exact Or.inl (ih (by omega))

def uniqueXY (n x y : ℕ) : Bool :=
  ((List.range 3000).all (fun i =>
    decide (n < W (i+1)) || !(xBits.testBit (n-W (i+1))) || decide (i+1=y))) &&
  ((List.range 18).all (fun i =>
    decide (n < W y+i^4) || !(tBits.testBit (n-(W y+i^4))) || decide (i=x)))

def excRows := small.filter fun u => decide (u.1 ∈ exceptional)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
lemma onlyCheck : excRows.all (fun v => uniqueXY v.1 v.2.1.1 v.2.1.2.1) = true := by
  decide +kernel

lemma rowsCheck : exceptional = (excRows.map Prod.fst).toFinset := by decide +kernel


lemma sameXY {n x y r s z : ℕ} (hn : n ≤ 90285) (hu : uniqueXY n x y = true)
    (h : (r,s,z) ∈ reps n) : r=x ∧ s=y := by
  obtain ⟨hr,hs,hz⟩ := bounds hn h
  obtain ⟨hs',hz',he⟩ := h
  change 0 < s at hs'
  change 0 < z at hz'
  change r^4+(s^2).totient+tri z=n at he
  rw [← W_eq hs' (by omega)] at he
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true _ _ |>.mp hu
  have hc := List.all_eq_true.mp h₁ (s-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hs',show n-W s = r^4+tri z by omega,xBits_hit hr hz' hz] at hc
  have hw : ¬n < W s := by omega
  simp [hw] at hc
  subst y
  have hc' := List.all_eq_true.mp h₂ r (List.mem_range.mpr hr)
  rw [show n-(W s+r^4) = tri z by omega,tBits_hit hz' hz] at hc'
  have hw' : ¬n < W s+r^4 := by omega
  simp [hw'] at hc'
  exact ⟨hc',rfl⟩

set_option maxRecDepth 15000 in
theorem listed_singleton {n : ℕ} (hn : n ∈ exceptional) : a n = 1 := by
  have hmax : n ≤ 90285 := by
    have : ∀ i ∈ exceptional, i ≤ 90285 := by decide +kernel
    exact this _ hn
  rw [rowsCheck,List.mem_toFinset,List.mem_map] at hn
  obtain ⟨⟨i,⟨x,y,z⟩,v⟩,hi,rfl⟩ := hn
  have hvalid := List.all_eq_true.mp table_check _ (List.mem_filter.mp hi).1
  simp only [Bool.and_eq_true] at hvalid
  have hh : (x,y,z) ∈ reps i := valid_mem hvalid.1.1
  have hc := List.all_eq_true.mp onlyCheck (i,(x,y,z),v) hi
  dsimp only at hc
  change (reps i).ncard = 1
  have he : reps i = {(x,y,z)} := by
    ext ⟨r,s,t⟩
    constructor
    · intro h
      obtain ⟨rfl,rfl⟩ := sameXY hmax hc h
      have h₁ : r^4+(s^2).totient+tri t=i := h.2.2
      have h₂ : r^4+(s^2).totient+tri z=i := hh.2.2
      have hm : StrictMono tri := strictMono_nat_of_lt_succ fun j => by nlinarith [tri_twice (j+1),tri_twice j]
      have := hm.injective (Nat.add_left_cancel (h₁.trans h₂.symm))
      simpa using this
    · intro h
      exact (Set.mem_singleton_iff.mp h).symm ▸ hh
  rw [he,Set.ncard_singleton]

end Exact

theorem unique_in_range {n : ℕ} (hn : 1 < n) (hu : n ≤ 18000000) :
    a n = 1 ↔ n ∈ Certificate.exceptional :=
  ⟨(Certificate.finite_range n hn hu).2, Exact.listed_singleton⟩
end Sun262982

theorem OMA.solution : type_of% @OMA.S_oeis_a262982.main := by
  apply Sun262982.Certificate.reduce_to_tail
  intro n hn
