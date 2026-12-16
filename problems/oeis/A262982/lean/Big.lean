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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checked : ((exactBits ||| failx) &&& mask 18000001) = mask 18000001 := by
  decide +kernel
#print axioms checked
