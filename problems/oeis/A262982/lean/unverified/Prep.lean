import LocalProof
open OMA.S_oeis_a262982 Finset
namespace Sun262982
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

end Certificate
namespace Exact
open Certificate
