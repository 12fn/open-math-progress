import Mathlib
namespace OMA.S_oeis_a262944

/-- The condition in the name of A262944 on a tuple, for a given n. -/
def P (n : ℕ) (x y : ℕ) : Prop :=
  0 < y ∧
  ∃ k : ℕ, x ^ 4 + y * (y + 1) / 2 + k ^ 2 = n ∨ x ^ 4 + y * (y + 1) / 2 + k * (3 * k - 1) / 2 = n

/-- A262944: the number of representations of n described in the OEIS name. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : ℕ × ℕ | P n t.1 t.2}

end OMA.S_oeis_a262944
open OMA.S_oeis_a262944
namespace QuarticShift
lemma finitePairs (n : ℕ) : Set.Finite {t : ℕ × ℕ | P n t.1 t.2} := by
  apply (Set.finite_Iic (n,n)).subset
  rintro ⟨x,y⟩ ⟨hy,k,hk⟩
  change x ≤ n ∧ y ≤ n
  have hx : x ≤ x^4 := Nat.le_self_pow (by decide) _
  have ht : 2*y ≤ y*(y+1) := by nlinarith
  rcases hk with h|h <;> dsimp at h <;> omega


namespace Binary

def bases : ℕ → ℕ
  | 0 => 0
  | k+1 => bases k ||| (1 <<< (k^2)) ||| (1 <<< (k*(3*k-1)/2))

def join (a b : ℕ × ℕ) : ℕ × ℕ :=
  (a.1 ||| b.1, a.2 ||| b.2 ||| (a.1 &&& b.1))

def shifts (a : ℕ × ℕ) (f : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | i+1 => join (shifts a f i) (a.1 <<< (f i), a.2 <<< (f i))

def tri (i : ℕ) := (i+1)*(i+2)/2

def cover (k y x : ℕ) := shifts (shifts (bases k,0) tri y) (· ^ 4) x

def exc : ℕ :=
  1 ||| (1 <<< 1) ||| (1 <<< 9) ||| (1 <<< 63) ||| (1 <<< 69) |||
    (1 <<< 489) ||| (1 <<< 714) ||| (1 <<< 1089)

def cert (k y x N : ℕ) : Bool :=
  let a := cover k y x
  let mask := (1 <<< N) - 1
  (((a.1 ||| 1) &&& mask) == mask) && (((a.2 ||| exc) &&& mask) == mask)

lemma base_sound {k n : ℕ} (h : (bases k).testBit n) :
    ∃ j : ℕ, j^2 = n ∨ j*(3*j-1)/2 = n := by
  induction k with
  | zero => simp [bases] at h
  | succ k ih =>
    simp only [bases,Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,
      Nat.testBit_two_pow,decide_eq_true_eq] at h
    rcases h with (h|h)|h
    · exact ih h
    · exact ⟨k,.inl h⟩
    · exact ⟨k,.inr h⟩

lemma first {a : ℕ × ℕ} {f : ℕ → ℕ} {m n : ℕ}
    (h : (shifts a f m).1.testBit n) :
    ∃ i < m, ∃ r, f i + r = n ∧ a.1.testBit r := by
  induction m with
  | zero => simp [shifts] at h
  | succ m ih =>
    simp only [shifts,join,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h|⟨hle,h⟩
    · obtain ⟨i,hi,r,hr,hb⟩ := ih h
      exact ⟨i,by omega,r,hr,hb⟩
    · exact ⟨m,by omega,n-f m,by omega,h⟩

lemma second {a : ℕ × ℕ} {f : ℕ → ℕ} {m n : ℕ}
    (h : (shifts a f m).2.testBit n) :
    (∃ i r, f i + r = n ∧ a.2.testBit r) ∨
    (∃ i j r s, i ≠ j ∧ f i + r = n ∧ f j + s = n ∧ a.1.testBit r ∧ a.1.testBit s) := by
  induction m with
  | zero => simp [shifts] at h
  | succ m ih =>
    simp only [shifts,join,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,
      Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with (h|⟨hle,h⟩)|⟨hprev,hle,h⟩
    · exact ih h
    · exact .inl ⟨m,n-f m,by omega,h⟩
    · obtain ⟨i,hi,r,hr,hb⟩ := first hprev
      exact .inr ⟨i,m,r,n-f m,by omega,hr,by omega,hb,h⟩

lemma realize {x k i r n : ℕ} (he : x^4 + (tri i + r) = n) (hb : (bases k).testBit r) :
    P n x (i+1) := by
  obtain ⟨j,hj⟩ := base_sound hb
  refine ⟨by omega,j,?_⟩
  unfold tri at he
  rcases hj with h|h
  · exact .inl (by rw [add_assoc,h]; exact he)
  · exact .inr (by rw [add_assoc,h]; exact he)

lemma realizeTri {x k y r n : ℕ} (he : x^4+r = n)
    (hb : (shifts (bases k,0) tri y).1.testBit r) :
    ∃ i, P n x i := by
  obtain ⟨i,_,s,hs,h⟩ := first hb
  exact ⟨i+1,realize (by rw [hs]; exact he) h⟩

lemma positive {k y x n : ℕ} (h : (cover k y x).1.testBit n) : 0 < a n := by
  obtain ⟨u,_,r,hr,hb⟩ := first h
  obtain ⟨i,hi⟩ := realizeTri hr hb
  exact (Set.ncard_pos (finitePairs n)).mpr ⟨(u,i),hi⟩

lemma multiple {k y x n : ℕ} (h : (cover k y x).2.testBit n) : 1 < a n := by
  apply (Set.one_lt_ncard_iff (finitePairs n)).mpr
  rcases second h with ⟨u,r,hr,hb⟩ | ⟨u,v,r,s,huv,hr,hs,hb,hc⟩
  · rcases second hb with ⟨i,t,ht,hf⟩ | ⟨i,j,t,w,hij,ht,hw,htb,hwb⟩
    · simp at hf
    · refine ⟨(u,i+1),(u,j+1),realize (by rw [ht]; exact hr) htb,
        realize (by rw [hw]; exact hr) hwb,by simp [hij]⟩
  · obtain ⟨i,hi⟩ := realizeTri hr hb
    obtain ⟨j,hj⟩ := realizeTri hs hc
    exact ⟨(u,i),(v,j),hi,hj,by simp [huv]⟩

lemma cert_sound {k y x N : ℕ} (hc : cert k y x N) (n : ℕ) (hn : 0 < n) (hlt : n < N) :
    (0 < n → 0 < a n) ∧ (a n = 1 →
      n ∈ ({1, 9, 63, 69, 489, 714, 1089} : Finset ℕ)) := by
  simp only [cert,Bool.and_eq_true,beq_iff_eq,Nat.one_shiftLeft] at hc
  have hbit (b : ℕ) (h : b &&& (2^N-1) = 2^N-1) : b.testBit n := by
    have ht := congrArg (fun z : ℕ => z.testBit n) h
    simpa [Nat.testBit_and,Nat.testBit_two_pow_sub_one,hlt] using ht
  constructor
  · intro _
    have ht := hbit _ hc.1
    rw [Nat.testBit_or,Nat.testBit_eq_false_of_lt
      (show 1 < 2^n from one_lt_pow₀ (by decide) hn.ne'),Bool.or_false] at ht
    exact positive ht
  · intro ha
    have ht := hbit _ hc.2
    rw [Nat.testBit_or,Bool.or_eq_true] at ht
    rcases ht with ht | ht
    · exact False.elim ((multiple ht).ne ha.symm)
    · simp only [exc,Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,
        Nat.testBit_two_pow,decide_eq_true_eq,Nat.testBit_eq_false_of_lt
        (show 1 < 2^n from one_lt_pow₀ (by decide) hn.ne')] at ht
      simp only [Finset.mem_insert,Finset.mem_singleton]
      simp only [Bool.false_eq_true,false_or] at ht
      omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma checked : cert 1024 1448 32 1048576 := by decide +kernel

lemma prefixRange (n : ℕ) (hn : 0 < n) (hlt : n < 1048576) :
    (0 < n → 0 < a n) ∧ (a n = 1 →
      n ∈ ({1, 9, 63, 69, 489, 714, 1089} : Finset ℕ)) :=
  cert_sound checked n hn hlt

end Binary
