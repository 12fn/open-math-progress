import Mathlib

/-!
# A262982: Number of ordered ways to write n as x^4 + phi(y^2) + z*(z+1)/2 with x >= 0, y > 0 and z > 0, where phi(.) is Euler's totient function given by A000010.

Source: https://oeis.org/A262982
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A262982 (Zhi-Wei Sun, Oct 06 2015): a(n) > 0 for all n > 1, and a(n) = 1 only for
n = 2, 6, 20, 26, 40, 82, 89, 105, 305, 416, 470, 725, 6135, 25430, 90285.

Conventions:
* The sequence has offset 1 (data 0, 1, 2, 2, 2, 1, 2, 3, 3, 2, 2, 4, ...). `a n` is the number
  of triples (x, y, z) of natural numbers with x >= 0, y > 0, z > 0 and
  n = x^4 + phi(y^2) + z*(z+1)/2, exactly as in the OEIS name.
* phi is `Nat.totient`; z*(z+1)/2 is natural number division, which is exact since
  z*(z+1) is even.
* The set of such triples is finite for every n, so `Set.ncard` is its number of elements.
* Both parts are stated for every n > 1 (the range of the conjecture; a(1) = 0). The second
  part is rendered literally as an only-if: a(n) = 1 implies n is one of the listed values.
-/

namespace OMA.S_oeis_a262982

/-- A262982: number of triples (x, y, z) with y > 0, z > 0 and
x^4 + phi(y^2) + z*(z+1)/2 = n. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {x : ℕ × ℕ × ℕ | 0 < x.2.1 ∧ 0 < x.2.2 ∧
    x.1 ^ 4 + Nat.totient (x.2.1 ^ 2) + x.2.2 * (x.2.2 + 1) / 2 = n}

end OMA.S_oeis_a262982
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
def form (x b z : ℕ) := 2*x^4 + 2*b*(b+1) + z*(z+1)

def LocalRep (n m : ℕ) : Prop :=
  ∃ x b z, form x b z ≡ 2*n [MOD m] ∧ (b+1).Coprime m ∧ (2*b+1).Coprime m

open Polynomial in
lemma conic {p : ℕ} [hp : Fact p.Prime] (h₂ : (2 : ZMod p) ≠ 0)
    (h₃ : (3 : ZMod p) ≠ 0) (c : ZMod p) (hc : c ≠ 0) :
    ∃ t u : ZMod p, 2*t^2 + u^2 = c ∧ t ≠ 0 ∧ t ≠ -1 := by
  have ho : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with rfl | h
    · exact False.elim (h₂ (by simpa using (ZMod.natCast_eq_zero_iff 2 2).mpr (dvd_refl 2)))
    · exact h
  obtain ⟨t,u,hu⟩ := FiniteField.exists_root_sum_quadratic
    (f := C (2 : ZMod p) * X^2) (g := X^2 - C c)
    (by rw [degree_C_mul h₂, degree_X_pow]; rfl)
    (by rw [degree_X_pow_sub_C (by decide)]; rfl) (by rw [ZMod.card, ho])
  have he : 2*t^2 + u^2 = c := by
    simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, ← add_sub_assoc,
      sub_eq_zero] at hu
    exact hu
  suffices ∃ a b : ZMod p, 2*a^2 + b^2 = c ∧ a ≠ 0 by
    obtain ⟨a,b,hab,ha⟩ := this
    by_cases h : a = -1
    · refine ⟨-a,b,by simpa using hab,neg_ne_zero.mpr ha,?_⟩
      rw [h, neg_neg]
      intro h'
      apply h₂
      linear_combination h'
    · exact ⟨a,b,hab,ha,h⟩
  by_cases ht : t = 0
  · rw [ht, zero_pow (by decide), mul_zero, zero_add] at he
    have hn : u ≠ 0 := by intro h; simp [h, Ne.symm hc] at he
    refine ⟨2*u/3,u/3,?_,div_ne_zero (mul_ne_zero h₂ hn) h₃⟩
    rw [← he]
    field_simp
    ring
  · exact ⟨t,u,he,ht⟩


lemma local_prime (n p : ℕ) (hp : p.Prime) : LocalRep n p := by
  by_cases h2 : p = 2
  · subst p
    exact ⟨0,0,0,(Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 2 n)).symm,
      by decide,by decide⟩
  by_cases h3 : p = 3
  · subst p
    have he : ∀ j : Fin 3, ∃ x z : Fin 2, form x 0 z ≡ 2*j.val [MOD 3] := by decide
    obtain ⟨x,z,h⟩ := he ⟨n%3, Nat.mod_lt _ (by decide)⟩
    exact ⟨x,0,z,h.trans ((Nat.mod_modEq _ _).mul_left 2),by decide,by decide⟩
  have : Fact p.Prime := ⟨hp⟩
  have h₂ : (2 : ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp
      (show ¬p ∣ 2 from fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have h₃ : (3 : ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 3 p).mp
      (show ¬p ∣ 3 from fun h => h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h))
  obtain ⟨x,hx⟩ : ∃ x : ℕ, 8*((n:ZMod p)-x^4)+3 ≠ 0 := by
    by_cases h : 8*((n:ZMod p)-0^4)+3 = 0
    · refine ⟨1,?_⟩
      push_cast
      intro h'
      apply pow_ne_zero 3 h₂
      linear_combination h - h'
    · exact ⟨0, by simpa using h⟩
  obtain ⟨t,u,he,ht,ht'⟩ := conic h₂ h₃ _ hx
  let b := (t-1)/2
  let z := (u-1)/2
  have hb : 2*b+1 = t := by unfold b; field_simp; ring
  have hz : 2*z+1 = u := by unfold z; field_simp; ring
  refine ⟨x,b.val,z.val,?_,?_,?_⟩
  · apply (ZMod.natCast_eq_natCast_iff ..).mp
    unfold form
    push_cast
    simp only [ZMod.natCast_zmod_val]
    rw [← hb, ← hz] at he
    apply mul_left_cancel₀ (pow_ne_zero 2 h₂)
    linear_combination he
  · apply (ZMod.isUnit_iff_coprime ..).mp
    simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, isUnit_iff_ne_zero]
    intro h
    apply ht'
    linear_combination 2*h - hb
  · apply (ZMod.isUnit_iff_coprime ..).mp
    push_cast
    simpa only [ZMod.natCast_zmod_val, hb, isUnit_iff_ne_zero] using
      (show IsUnit (2*b+1) from hb.symm ▸ isUnit_iff_ne_zero.mpr ht)


lemma solve_mod (a b : ℕ) {c p : ℕ} (hp : p ≠ 0) (hc : c.Coprime p) :
    ∃ k : ℕ, a+c*k ≡ b [MOD p] := by
  have : NeZero p := ⟨hp⟩
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime c p).mpr hc
  refine ⟨(↑u⁻¹ * ((b:ZMod p) - a)).val, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ← hu, Units.mul_inv_cancel_left,
    add_sub_cancel]

lemma lift_linear {a b m c p : ℕ} (hp : p ≠ 0) (hc : c.Coprime p)
    (h : a ≡ b [MOD m]) :
    ∃ k : ℕ, a + m*k*c ≡ b [MOD m*p] := by
  obtain ⟨k,hk⟩ := solve_mod (a/m) (b/m) hp hc
  refine ⟨k, ?_⟩
  calc
    a + m*k*c = a%m + m*(a/m+c*k) := by
      rw [mul_add, ← add_assoc, Nat.mod_add_div]
      ring
    _ ≡ b%m + m*(b/m) [MOD m*p] := by
      rw [show a%m = b%m from h]
      exact (hk.mul_left' m).add_left _
    _ = b := Nat.mod_add_div _ _

lemma add_vanish (a m p k : ℕ) (hpm : p ∣ m) :
    a + m^2*k ≡ a [MOD m*p] := by
  have h : m*p ∣ m^2*k := by rw [sq]; exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ hpm) _
  simpa using (Nat.modEq_zero_iff_dvd.mpr h).add_left a

lemma coprime_congr {a b m : ℕ} (h : a ≡ b [MOD m]) (hc : b.Coprime m) : a.Coprime m :=
  h.gcd_eq.trans hc

lemma local_lift {n m p : ℕ} (hp : p.Prime) (hm : p ∣ m)
    (h : LocalRep n m) : LocalRep n (m*p) := by
  obtain ⟨x,b,z,hf,hb,hb'⟩ := h
  have h₁ := hb.of_dvd_right hm
  have h₂ := hb'.of_dvd_right hm
  by_cases hp2 : p = 2
  · subst p
    have hd : (2*z+1).Coprime 2 := by
      rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
      omega
    obtain ⟨k,hk⟩ := lift_linear (by decide) hd hf
    refine ⟨x,b,z+m*k,?_,hb.mul_right h₁,hb'.mul_right h₂⟩
    rw [show form x b (z+m*k) = form x b z + m*k*(2*z+1) + m^2*k^2 by unfold form; ring]
    exact (add_vanish _ _ _ _ hm).trans hk
  · have hd : (2*(2*b+1)).Coprime p :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr
        (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)).mul_left h₂
    obtain ⟨k,hk⟩ := lift_linear hp.ne_zero hd hf
    have hbk : b+m*k ≡ b [MOD m] := by
      simp [Nat.ModEq]
    have h1 := coprime_congr (hbk.add_right 1) hb
    have h2 := coprime_congr ((hbk.mul_left 2).add_right 1) hb'
    refine ⟨x,b+m*k,z,?_,h1.mul_right (h1.of_dvd_right hm),h2.mul_right (h2.of_dvd_right hm)⟩
    rw [show form x (b+m*k) z = form x b z + m*k*(2*(2*b+1)) + m^2*(2*k^2) by
      unfold form; ring]
    exact (add_vanish _ _ _ _ hm).trans hk


lemma form_congr {x b z x' b' z' m : ℕ} (hx : x ≡ x' [MOD m])
    (hb : b ≡ b' [MOD m]) (hz : z ≡ z' [MOD m]) :
    form x b z ≡ form x' b' z' [MOD m] :=
  (((hx.pow 4).mul_left 2).add ((hb.mul_left 2).mul (hb.add_right 1))).add (hz.mul (hz.add_right 1))

lemma local_all (n m : ℕ) (hm : m ≠ 0) : LocalRep n m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact ⟨0,0,0,Nat.modEq_one,by decide,by decide⟩
  | prime_pow p j hp hj =>
    clear hm
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hj' : j = 0
      · simpa [hj'] using local_prime n p hp
      · rw [pow_succ]
        exact local_lift hp (dvd_pow_self p hj') (ih (by omega))
  | coprime a b ha hb hab iha ihb =>
    obtain ⟨x,r,z,hf,hr,hr'⟩ := iha (by omega)
    obtain ⟨y,s,w,hg,hs,hs'⟩ := ihb (by omega)
    obtain ⟨X,hx,hy⟩ := Nat.chineseRemainder hab x y
    obtain ⟨B,hb₁,hb₂⟩ := Nat.chineseRemainder hab r s
    obtain ⟨Z,hz,hw⟩ := Nat.chineseRemainder hab z w
    exact ⟨X,B,Z,(Nat.modEq_and_modEq_iff_modEq_mul hab).mp
      ⟨(form_congr hx hb₁ hz).trans hf,(form_congr hy hb₂ hw).trans hg⟩,
      (coprime_congr (hb₁.add_right 1) hr).mul_right (coprime_congr (hb₂.add_right 1) hs),
      (coprime_congr ((hb₁.mul_left 2).add_right 1) hr').mul_right
        (coprime_congr ((hb₂.mul_left 2).add_right 1) hs')⟩

lemma first_prime (n d : ℕ) (hd : d ≠ 0) :
    ∃ x b z, form x b z ≡ 2*n [MOD d] ∧ (b+1).Prime ∧
      (b+1).Coprime d ∧ (2*b+1).Coprime d := by
  obtain ⟨x,c,z,hf,hc,hc'⟩ := local_all n d hd
  obtain ⟨_ | b, hq, hq', he⟩ := Nat.forall_exists_prime_gt_and_modEq 0 hd hc
  · omega
  have hb : b ≡ c [MOD d] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) he
  exact ⟨x,b,z,(form_congr (.refl _) hb (.refl _)).trans hf,hq',
    coprime_congr he hc,coprime_congr ((hb.mul_left 2).add_right 1) hc'⟩

lemma second_prime (b z d B : ℕ) (hd : d ≠ 0) (hb : (b+1).Coprime d)
    (hb' : (2*b+1).Coprime d) :
    ∃ w, B < w ∧ (b+d*w+1).Prime ∧ w*(2*b+1+d*w) ≡ 2*z+1 [MOD d] := by
  obtain ⟨L,hL⟩ := solve_mod 0 (2*z+1) hd hb'
  rw [zero_add] at hL
  have hres : b+1+d*L ≡ b+1 [MOD d] := by
    simp [Nat.ModEq]
  obtain ⟨P,hP,hprime,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (b+1+d*B)
    (pow_ne_zero 2 hd) ((Nat.coprime_pow_right_iff (by decide : 0 < 2) _ _).mpr
      (coprime_congr hres hb))
  have hq : b+1 ≡ P [MOD d] :=
    (hmod.of_dvd (dvd_pow_self d (by decide)) |>.trans hres).symm
  obtain ⟨w,hw⟩ := (Nat.modEq_iff_dvd' (by omega : b+1 ≤ P)).mp hq
  have he : P = b+1+d*w := by omega
  rw [he, sq] at hmod
  have hew : w ≡ L [MOD d] :=
    Nat.ModEq.mul_left_cancel' hd (Nat.ModEq.add_left_cancel (.refl _) hmod)
  refine ⟨w, ?_, ?_, ?_⟩
  · by_contra! h
    have := Nat.mul_le_mul_left d h
    omega
  · rwa [show b+d*w+1 = P by omega]
  · have h : 2*b+1+d*w ≡ 2*b+1 [MOD d] := by
      simp [Nat.ModEq]
    rw [mul_comm]
    exact (h.mul hew).trans hL


lemma triangular_shift {m z W : ℕ} (hm : 0 < m) (hW : 2*z+1+2*(4*m) < W)
    (he : W ≡ 2*z+1 [MOD 4*m]) :
    ∃ s, 0 < s ∧ W = 2*s + 2*(4*m)+1 ∧ s+2*(4*m) ≡ z [MOD 2*m] := by
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' (show 2*z+1 ≤ W by omega)).mp he.symm
  have h2 : 2 < t := by
    by_contra! h
    have := Nat.mul_le_mul_left (4*m) h
    omega
  refine ⟨z+2*m*(t-2),?_,?_,?_⟩
  · have : 0 < t-2 := by omega
    positivity
  · have ht' : W = 2*z+1+4*m*t := by omega
    conv_lhs => rw [ht', ← Nat.sub_add_cancel h2.le]
    ring
  · rw [add_assoc, show 2*m*(t-2)+2*(4*m) = 2*m*(t-2+4) by ring]
    simp [Nat.ModEq]

lemma collision {b d w s : ℕ} (h : w*(2*b+1+d*w) = 2*s+2*d+1) :
    (b+d*w+1)*(b+d*w)+tri s = (b+1)*b+tri (s+2*d) := by
  have ht := tri_twice (s+2*d)
  have hs := tri_twice s
  have hw := congrArg (fun a => d*a) h
  nlinarith only [ht, hs, hw]

lemma prime_weight {b : ℕ} (hb : (b+1).Prime) :
    ((b+1)^2).totient = (b+1)*b := by
  rw [square_weight _ hb.pos, Nat.totient_prime hb, Nat.add_sub_cancel]

theorem two_in_progression (n m B : ℕ) (hm : 0 < m) :
    ∃ N > B, N ≡ n [MOD m] ∧ 1 < a N := by
  let d := 4*m
  have hd : 0 < d := by unfold d; omega
  obtain ⟨x,b,z,hf,hq,hb,hb'⟩ := first_prime n d hd.ne'
  obtain ⟨w,hw,hP,hmod⟩ := second_prime b z d (2*z+1+2*d+B) hd.ne' hb hb'
  have hw' : 2*z+1+2*d < w*(2*b+1+d*w) :=
    lt_of_lt_of_le (by omega : 2*z+1+2*d < w) (Nat.le_mul_of_pos_right w (by omega))
  obtain ⟨s,hs,hW,hsz⟩ := triangular_shift hm hw' hmod
  let N := x^4 + (b+1)*b + tri (s+2*d)
  have he : x^4 + (b+d*w+1)*(b+d*w) + tri s = N := by
    unfold N
    rw [add_assoc, collision hW, ← add_assoc]
  refine ⟨N,?_,?_,?_⟩
  · have h1 := Nat.le_mul_of_pos_left w hd
    have h2 := Nat.le_mul_of_pos_left (b+d*w) (by omega : 0 < b+d*w+1)
    omega
  · apply Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0)
    rw [show 2*N = form x b (s+2*d) by
      unfold N form
      rw [mul_add, tri_twice]
      ring]
    exact (form_congr (.refl _) (.refl _) hsz).trans
      (hf.of_dvd (show 2*m ∣ d from ⟨2, by unfold d; ring⟩))
  · apply (Set.one_lt_ncard (reps_finite N)).mpr
    refine ⟨(x,b+1,s+2*d),⟨hq.pos,by change 0 < s+2*d; omega,?_⟩,
      (x,b+d*w+1,s),⟨hP.pos,hs,?_⟩,?_⟩
    · change x^4+((b+1)^2).totient+tri (s+2*d) = N
      rw [prime_weight hq]
    · change x^4+((b+d*w+1)^2).totient+tri s = N
      rwa [prime_weight hP]
    · intro h
      have : s+2*d = s := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) h
      omega


lemma floor_aux (f : ℕ → ℕ) (hf : f 0 = 0) (hs : ∀ i, f i < f (i+1))
    (r t : ℕ) (hr : r ≤ f t) :
    ∃ i ≤ t, f i ≤ r ∧ r < f (i+1) := by
  induction t with
  | zero => exact ⟨0,le_rfl, by omega, hr.trans_lt (hs 0)⟩
  | succ t ih =>
    by_cases h : r < f (t+1)
    · by_cases h' : r ≤ f t
      · obtain ⟨i,hi,hi'⟩ := ih h'
        exact ⟨i,by omega,hi'⟩
      · exact ⟨t,by omega,by omega,h⟩
    · exact ⟨t+1, le_rfl, by omega, hr.trans_lt (hs _)⟩

lemma tri_succ (z : ℕ) : tri (z+1) = tri z + z + 1 := by
  nlinarith [tri_twice (z+1), tri_twice z]

lemma fourth_gap {r t : ℕ} (ht : 0 < t) (hr : r ≤ t^4) :
    ∃ x e, x^4 + e = r ∧ e < 4*t^3 := by
  obtain ⟨x,hx,h₁,h₂⟩ := floor_aux (· ^ 4) (by decide)
    (fun i => Nat.pow_lt_pow_left (Nat.lt_succ_self i) (by decide)) r t hr
  refine ⟨x,r-x^4,Nat.add_sub_of_le h₁,?_⟩
  by_cases h : x = t
  · rw [h,Nat.sub_eq_zero_of_le hr]; positivity
  · have hx' : x+1 ≤ t := by omega
    have : (x+1)^4 ≤ x^4 + 4*(x+1)^3 := by nlinarith [Nat.zero_le (x^2)]
    have := Nat.pow_le_pow_left hx' 3
    omega

lemma greedy {n t y : ℕ} (ht : 0 < t) (hn : n ≤ tri (t^4)) (hy : y^2 < n) :
    ∃ x z e, 0 < z ∧ e < 4*t^3 ∧ x^4 + (y^2).totient + tri z + e = n := by
  have h := (Nat.totient_le (y^2)).trans_lt hy
  obtain ⟨z,hz,h₁,h₂⟩ := floor_aux tri (by decide)
    (by intro i; rw [tri_succ]; omega) (n-(y^2).totient) (t^4) (by omega)
  rw [tri_succ] at h₂
  have hz' : 0 < z := by
    by_contra! hz'
    rw [show z = 0 by omega, show tri 0 = 0 by decide] at h₂
    omega
  obtain ⟨x,e,he,he'⟩ := fourth_gap ht
    (show n-(y^2).totient-tri z ≤ t^4 by omega)
  exact ⟨x,z,e,hz',he',by omega⟩

open Finset in
theorem short_interval {n t Y k : ℕ} (ht : 0 < t) (hn : n ≤ tri (t^4))
    (hY : Y^2 < n) (hk : 4*t^3*k < Y) :
    ∃ N ≤ n, n < N + 4*t^3 ∧ k < a N := by
  classical
  have h : ∀ y ∈ Icc 1 Y, ∃ x z e,
      0 < z ∧ e < 4*t^3 ∧ x^4+(y^2).totient+tri z+e = n := by
    intro y hy
    exact greedy ht hn ((Nat.pow_le_pow_left (mem_Icc.mp hy).2 2).trans_lt hY)
  choose! x z e he using h
  obtain ⟨i,hi,hcard⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := Icc 1 Y) (t := range (4*t^3)) (f := e) (n := k)
    (fun y hy => mem_range.mpr (he y hy).2.1) (by simpa using hk)
  have hi' := mem_range.mp hi
  refine ⟨n-i,by omega,by omega,lt_of_lt_of_le hcard ?_⟩
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun y => (x y,y,z y)) ?_ ?_ (reps_finite (n-i))
  · intro y hy
    obtain ⟨hm,hi''⟩ := mem_filter.mp hy
    obtain ⟨hz,_,heq⟩ := he y hm
    exact ⟨(mem_Icc.mp hm).1,hz,show x y ^ 4 + (y ^ 2).totient + tri (z y) = n-i by omega⟩
  · exact fun _ _ _ _ h => congrArg (fun v : ℕ × ℕ × ℕ => v.2.1) h



open Finset

def weight (x y : ℕ) := x^4 + (y^2).totient
abbrev Triple := ℕ × ℕ × ℕ
def value (u : Triple) := weight u.1 u.2.1 + tri u.2.2
def xs (t : ℕ) := Ico t (2*t)
def ys (t : ℕ) := Icc 1 (t^2)
def box (t : ℕ) := xs t ×ˢ ys t ×ˢ ys t
def hits (t : ℕ) := ((box t) ×ˢ (box t)).filter fun uv => value uv.1 = value uv.2
def diagonal (t : ℕ) := (hits t).filter fun uv => uv.1.2.2 = uv.2.2.2
def offdiag (t : ℕ) := (hits t).filter fun uv => uv.1.2.2 ≠ uv.2.2.2

lemma xs_card (t : ℕ) : #(xs t) = t := by simp [xs]; omega
lemma ys_card (t : ℕ) : #(ys t) = t^2 := by simp [ys]
lemma box_card (t : ℕ) : #(box t) = t^5 := by simp [box, xs_card, ys_card]; ring

lemma box_mem {t x y z : ℕ} : (x,y,z) ∈ box t ↔
    (t ≤ x ∧ x < 2*t) ∧ (1 ≤ y ∧ y ≤ t^2) ∧ 1 ≤ z ∧ z ≤ t^2 := by
  simp [box,xs,ys]

lemma weight_le {t x y : ℕ} (hx : x ∈ xs t) (hy : y ∈ ys t) :
    weight x y ≤ 17*t^4 := by
  have h := Nat.pow_le_pow_left (mem_Ico.mp hx).2.le 4
  have h' := (Nat.totient_le _).trans (Nat.pow_le_pow_left (mem_Icc.mp hy).2 2)
  unfold weight
  nlinarith only [h,h']

lemma box_value {t : ℕ} {u : Triple} (h : u ∈ box t) :
    t^4 ≤ value u ∧ value u ≤ 18*t^4 := by
  obtain ⟨x,y,z⟩ := u
  obtain ⟨hx,hy,hz⟩ := box_mem.mp h
  change t^4 ≤ weight x y + tri z ∧ weight x y + tri z ≤ 18*t^4
  constructor
  · unfold weight
    exact le_trans (Nat.pow_le_pow_left hx.1 4) (by omega)
  · have ht : tri z ≤ z^2 := by nlinarith [tri_twice z,hz.1]
    have hw := weight_le (t := t) (x := x) (y := y) (mem_Ico.mpr hx) (mem_Icc.mpr hy)
    nlinarith only [hw, ht, Nat.pow_le_pow_left hz.2 2]

def DivBound (t D : ℕ) := ∀ n ≤ 36*t^4, #n.divisors ≤ D

lemma diag_bound {t D : ℕ} (h : DivBound t D) : #(diagonal t) ≤ D*t^6 := by
  rw [show t^6 = #(box t ×ˢ xs t) by rw [card_product,box_card,xs_card];ring]
  refine card_le_mul_card_image_of_maps_to
    (f := fun uv => (uv.1,uv.2.1)) ?_ D ?_
  · rintro ⟨u,v⟩ huv
    obtain ⟨hm,_⟩ := mem_filter.mp (mem_filter.mp huv).1
    exact mem_product.mpr ⟨(mem_product.mp hm).1, (mem_product.mp (mem_product.mp hm).2).1⟩
  rintro ⟨⟨x,y,z⟩,x'⟩ hu
  have hle : value (x,y,z) ≤ 18*t^4 := (box_value (mem_product.mp hu).1).2
  apply le_trans _ (h (value (x,y,z) - (x'^4+tri z)) (by omega))
  refine card_le_card_of_injOn (fun uv => uv.2.2.1) ?_ ?_
  · rintro ⟨⟨a,b,c⟩,⟨e,f,g⟩⟩ hm
    simp only [mem_coe, mem_filter, hits, diagonal, mem_product,
      Prod.mk.injEq] at hm
    rcases hm with ⟨⟨⟨⟨_,hv⟩,he⟩,rfl⟩,⟨⟨rfl,rfl,rfl⟩,rfl⟩⟩
    have hf : 0 < f := (box_mem.mp hv).2.1.1
    rw [he]
    simp only [value, weight, square_weight f hf]
    rw [show e^4+f*f.totient+tri c-(e^4+tri c) = f*f.totient by omega]
    exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,(Nat.mul_pos hf (Nat.totient_pos.mpr hf)).ne'⟩
  · rintro ⟨⟨a,b,c⟩,⟨e,f,g⟩⟩ h₁ ⟨⟨i,j,k⟩,⟨l,o,p⟩⟩ h₂ he
    simp only [mem_coe, mem_filter, diagonal, Prod.mk.injEq] at h₁ h₂
    change f = o at he
    simp only [Prod.mk.injEq]
    grind


lemma tri_diff {a b z w : ℕ} (he : a+tri z = b+tri w) :
    (z+w+1)*z + 2*a = (z+w+1)*w + 2*b := by
  nlinarith only [tri_twice z, tri_twice w, he]

lemma tri_divisor {a b z w : ℕ} (he : a+tri z = b+tri w) (hne : z ≠ w) :
    z+w+1 ∈ (2*(a-b+(b-a))).divisors := by
  have ht := tri_diff he
  apply Nat.mem_divisors.mpr
  rcases lt_or_gt_of_ne hne with h | h
  · have hp := Nat.mul_lt_mul_of_pos_left h (by omega : 0 < z+w+1)
    refine ⟨⟨w-z, ?_⟩,by omega⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  · have hp := Nat.mul_lt_mul_of_pos_left h (by omega : 0 < z+w+1)
    refine ⟨⟨z-w, ?_⟩,by omega⟩
    rw [Nat.mul_sub_left_distrib]
    omega

lemma tri_unique {a b z w u v : ℕ} (he : a+tri z = b+tri w) (he' : a+tri u = b+tri v)
    (hs : z+w+1 = u+v+1) : z = u ∧ w = v := by
  have h := tri_diff he
  have h' := tri_diff he'
  rw [← hs] at h'
  have heq : (z+w+1)*(z+v) = (z+w+1)*(u+w) := by rw [mul_add,mul_add]; omega
  have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < z+w+1) heq
  omega

lemma off_bound {t D : ℕ} (h : DivBound t D) : #(offdiag t) ≤ D*t^6 := by
  rw [show t^6 = #((xs t ×ˢ ys t) ×ˢ (xs t ×ˢ ys t)) by
    simp only [card_product, xs_card,ys_card]; ring]
  refine card_le_mul_card_image_of_maps_to
    (f := fun uv => ((uv.1.1,uv.1.2.1),(uv.2.1,uv.2.2.1))) ?_ D ?_
  · rintro ⟨u,v⟩ huv
    simp only [offdiag,hits,mem_filter,mem_product,box] at huv ⊢
    tauto
  rintro ⟨⟨x,y⟩,⟨a,b⟩⟩ hu
  simp only [mem_product] at hu
  have h1 := weight_le hu.1.1 hu.1.2
  have h2 := weight_le hu.2.1 hu.2.2
  apply le_trans _ (h (2*(weight x y-weight a b+(weight a b-weight x y))) (by omega))
  refine card_le_card_of_injOn (fun uv => uv.1.2.2+uv.2.2.2+1) ?_ ?_
  · rintro ⟨⟨i,j,z⟩,⟨k,l,w⟩⟩ hm
    simp only [mem_coe,mem_filter,hits,offdiag,Prod.mk.injEq] at hm
    rcases hm with ⟨⟨⟨_,he⟩,hne⟩,⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩⟩
    exact tri_divisor he hne
  · rintro ⟨⟨i,j,z⟩,⟨k,l,w⟩⟩ hm ⟨⟨c,d,u⟩,⟨e,f,v⟩⟩ hn he
    simp only [mem_coe,mem_filter,hits,offdiag,Prod.mk.injEq] at hm hn
    rcases hm with ⟨⟨⟨_,h₁⟩,_⟩,⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩⟩
    rcases hn with ⟨⟨⟨_,h₂⟩,_⟩,⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩⟩
    simp only [value] at h₁ h₂
    obtain ⟨rfl,rfl⟩ := tri_unique h₁ h₂ he
    rfl

lemma hits_bound {t D : ℕ} (h : DivBound t D) : #(hits t) ≤ 2*(D*t^6) := by
  have he : #(diagonal t) + #(offdiag t) = #(hits t) :=
    card_filter_add_card_filter_not ..
  have := diag_bound h
  have := off_bound h
  omega


lemma collision_cs (t : ℕ) (s : Finset ℕ) :
    #{u ∈ box t | value u ∈ s}^2 ≤ #s * #(hits t) := by
  rw [← sum_card_fiberwise_eq_card_filter]
  apply le_trans (b := #s * ∑ i ∈ s, #{u ∈ box t | value u = i}^2)
  · simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) s 1
      (fun i => #{u ∈ box t | value u = i})
  · apply Nat.mul_le_mul_left
    have he (i : ℕ) :
        #{u ∈ box t | value u = i}^2 = #{uv ∈ hits t | value uv.1 = i} := by
      rw [sq, ← card_product]
      congr 1
      ext ⟨u,v⟩
      simp only [hits, mem_product,mem_filter]
      grind
    simp_rw [he]
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le .. 

noncomputable def abundant (t k : ℕ) := (Icc (t^4) (18*t^4)).filter fun i => k < a i

lemma few_small {t k : ℕ} (ht : 0 < t) :
    #{u ∈ box t | value u ∉ abundant t k} ≤ k*(18*t^4) := by
  have he : 18*t^4 = #(Icc 1 (18*t^4)) := by simp
  rw [he]
  refine card_le_mul_card_image_of_maps_to (f := value) ?_ k ?_
  · intro u hu
    obtain ⟨hl,hr⟩ := box_value (mem_filter.mp hu).1
    exact mem_Icc.mpr ⟨le_trans (by positivity : 0 < t^4) hl,hr⟩
  intro i _
  by_cases hi : k < a i
  · rw [filter_eq_empty_iff.mpr ?_,card_empty]
    · exact Nat.zero_le _
    intro u hu hval
    obtain ⟨hm,hne⟩ := mem_filter.mp hu
    apply hne
    exact mem_filter.mpr ⟨mem_Icc.mpr (box_value hm),hval.symm ▸ hi⟩
  · apply le_trans _ (le_of_not_gt hi)
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ (reps_finite i)
    rintro ⟨x,y,z⟩ h
    obtain ⟨hu,hval⟩ := mem_filter.mp h
    obtain ⟨_,hy,hz⟩ := box_mem.mp (mem_filter.mp hu).1
    exact ⟨hy.1,hz.1,hval⟩

theorem abundance {t k D : ℕ} (ht : 0 < t) (hk : 36*k ≤ t) (hD : DivBound t D) :
    t^4 ≤ 8*D*#(abundant t k) := by
  let s := abundant t k
  have h1 : t^5 ≤ 2*#{u ∈ box t | value u ∈ s} := by
    have he : #{u ∈ box t | value u ∈ s} + #{u ∈ box t | value u ∉ s} = t^5 :=
      (card_filter_add_card_filter_not _).trans (box_card t)
    have h' := few_small (k := k) ht
    change #{u ∈ box t | value u ∉ s} ≤ k*(18*t^4) at h'
    nlinarith only [he,h',Nat.mul_le_mul_right (t^4) hk]
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < t^6)
  calc
    t^4 * t^6 = (t^5)^2 := by ring
    _ ≤ (2*#{u ∈ box t | value u ∈ s})^2 := Nat.pow_le_pow_left h1 _
    _ = 4 * #{u ∈ box t | value u ∈ s}^2 := by ring
    _ ≤ 4 * (#s * (2*(D*t^6))) := Nat.mul_le_mul_left _
      ((collision_cs t s).trans (Nat.mul_le_mul_left _ (hits_bound hD)))
    _ = 8*D*#(abundant t k)*t^6 := by unfold s; ring



lemma prime_power_bound (p e j : ℕ) (hp : 2 ≤ p) (hj : 0 < j) :
    (e+1)^j ≤ (if p < 2^j then j^j else 1) * p^e := by
  split_ifs with h
  · have he : e+1 ≤ j*(2^(e/j)) := by
      apply le_trans _ (Nat.mul_le_mul_left j (show e/j+1 ≤ 2^(e/j) from Nat.lt_two_pow_self))
      rw [mul_add, mul_one]
      have := Nat.mod_add_div e j
      have := Nat.mod_lt e hj
      omega
    calc
      (e+1)^j ≤ (j*2^(e/j))^j := Nat.pow_le_pow_left he _
      _ = j^j*2^(e/j*j) := by rw [mul_pow,pow_mul]
      _ ≤ j^j*p^e := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right
        (by decide : 0 < 2) (Nat.div_mul_le_self e j)).trans (Nat.pow_le_pow_left hp _))
  · rw [one_mul]
    calc
      (e+1)^j ≤ (2^e)^j := Nat.pow_le_pow_left Nat.lt_two_pow_self _
      _ = (2^j)^e := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ p^e := Nat.pow_le_pow_left (by omega) _

lemma divisor_power (n j : ℕ) (hj : 0 < j) :
    (#n.divisors)^j ≤ (j^j)^(2^j)*n := by
  by_cases hn : n = 0
  · simp [hn,hj.ne']
  have he : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hn
  have hsmall : #{p ∈ n.primeFactors | p < 2^j} ≤ 2^j := by
    apply le_trans (b := #(range (2^j))) (card_le_card ?_) (by simp)
    intro p hp
    exact mem_range.mpr (mem_filter.mp hp).2
  rw [Nat.card_divisors hn, ← prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < 2^j then j^j else 1)*p^n.factorization p :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp =>
        prime_power_bound p _ _ (Nat.prime_of_mem_primeFactors hp).two_le hj
    _ = (j^j)^#{p ∈ n.primeFactors | p < 2^j}*n := by
      rw [prod_mul_distrib,he,← prod_filter,prod_const]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) hsmall)

theorem abundance_power {t k j : ℕ} (ht : 0 < t) (hk : 36*k ≤ t) (hj : 0 < j) :
    (t^4)^(j-1) ≤ 8^j*(j^j)^(2^j)*36*(#(abundant t k))^j := by
  obtain ⟨n,hn,hmax⟩ := (range (36*t^4+1)).exists_max_image
    (fun i => #i.divisors) (nonempty_range_add_one)
  have hD : DivBound t (#n.divisors) := fun i hi => hmax i (mem_range.mpr (by omega))
  have hdiv := (divisor_power n j hj).trans
    (Nat.mul_le_mul_left _ (show n ≤ 36*t^4 from Nat.le_of_lt_succ (mem_range.mp hn)))
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < t^4)
  calc
    _ = (t^4)^j := by rw [← pow_succ, Nat.sub_add_cancel hj]
    _ ≤ (8 * #n.divisors * #(abundant t k))^j := Nat.pow_le_pow_left (abundance ht hk hD) j
    _ = 8^j * (#n.divisors)^j * (#(abundant t k))^j := by rw [mul_pow,mul_pow]
    _ ≤ 8^j * ((j^j)^(2^j)*(36*t^4)) * (#(abundant t k))^j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdiv)
    _ = _ := by ring


#print axioms Certificate.reduce_to_tail
#print axioms two_in_progression
#print axioms short_interval
#print axioms abundance_power
end Sun262982
