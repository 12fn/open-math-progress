import Mathlib
namespace OMA.S_oeis_a242292

/-- p is a primitive prime divisor of 2^n - n: a prime dividing 2^n - n and no 2^k - k with
0 < k < n. -/
def Prim (n p : ℕ) : Prop := p.Prime ∧ p ∣ 2 ^ n - n ∧ ∀ k : ℕ, 0 < k → k < n → ¬ p ∣ 2 ^ k - k
end OMA.S_oeis_a242292
namespace PrimeCollision
open OMA.S_oeis_a242292

def term (n : ℕ) := 2^n-n

def blockProd (s : ℕ) : ℕ → ℕ
  | 0 => term s
  | d+1 => blockProd s d * blockProd (s+2^d) d

def sweep (s : ℕ) : ℕ → ℕ → Bool
  | 0, w => s == 1 || s == 5 || s == 16 ||
      (Nat.gcd w (term s))^s % (term s) != 0
  | d+1, w =>
    let left := blockProd s d
    let t := s+2^d
    sweep s d (w % left) && sweep t d (w * left % blockProd t d)

theorem term_dvd_block {n s d : ℕ} (h : s ≤ n) (h' : n < s+2^d) :
    term n ∣ blockProd s d := by
  induction d generalizing s with
  | zero =>
    rw [pow_zero] at h'
    rw [show n = s by omega, blockProd]
  | succ d ih =>
    rw [blockProd]
    rw [pow_succ] at h'
    by_cases hn : n < s+2^d
    · exact dvd_mul_of_dvd_left (ih h hn) _
    · exact dvd_mul_of_dvd_right (ih (le_of_not_gt hn) (by omega)) _

theorem leaf_certificate {w n : ℕ} (h : ¬∃ p : ℕ, Prim n p)
    (hw : ∀ p : ℕ, p.Prime → p ∣ term n →
      (∃ k, 0 < k ∧ k < n ∧ p ∣ term k) → p ∣ w) :
    (Nat.gcd w (term n))^n % term n = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p v hp hd
  rcases Nat.eq_zero_or_pos v with rfl|hv
  · simp
  have hpn := dvd_trans (dvd_pow_self p hv.ne') hd
  have hprim : ∃ k, 0 < k ∧ k < n ∧ p ∣ term k := by
    by_contra! hh
    exact h ⟨p,hp,hpn,hh⟩
  have hw' := Nat.dvd_gcd (hw p hp hpn hprim) hpn
  have hpos : 0 < term n := Nat.sub_pos_of_lt Nat.lt_two_pow_self
  have hvn : v ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (((Nat.pow_le_pow_left hp.two_le v).trans (Nat.le_of_dvd hpos hd)).trans (Nat.sub_le _ _))
  exact (Nat.pow_dvd_pow _ hvn).trans (pow_dvd_pow_of_dvd hw' _)


theorem sweep_sound {n s d w : ℕ}
    (hlo : s ≤ n) (hhi : n < s+2^d)
    (hw : ∀ p k, p ∣ term n → 0 < k → k < s → p ∣ term k → p ∣ w)
    (hs : sweep s d w = true) (h : ¬∃ p : ℕ, Prim n p) :
    n ∈ ({1,5,16} : Finset ℕ) := by
  induction d generalizing s w with
  | zero =>
    rw [pow_zero] at hhi
    have hsn : s = n := by omega
    subst s
    have h0 : (Nat.gcd w (term n))^n % term n = 0 := by
      refine leaf_certificate h ?_
      rintro p _ hp ⟨k,hk,hkn,hd⟩
      exact hw p k hp hk hkn hd
    simpa [sweep,h0,or_assoc] using hs
  | succ d ih =>
    rw [sweep] at hs
    obtain ⟨hsL,hsR⟩ := Bool.and_eq_true_iff.mp hs
    rw [pow_succ] at hhi
    by_cases hmid : n < s+2^d
    · refine ih hlo hmid ?_ hsL
      intro p k hp hk hks hd
      exact (Nat.dvd_mod_iff (hp.trans (term_dvd_block hlo hmid))).mpr (hw p k hp hk hks hd)
    · have ht := le_of_not_gt hmid
      have hu : n < s+2^d+2^d := by omega
      refine ih ht hu ?_ hsR
      intro p k hp hk hks hd
      apply (Nat.dvd_mod_iff (hp.trans (term_dvd_block ht hu))).mpr
      by_cases hl : k < s
      · exact dvd_mul_of_dvd_left (hw p k hp hk hl hd) _
      · exact dvd_mul_of_dvd_right (hd.trans (term_dvd_block (le_of_not_gt hl) hks)) _


theorem prefix_by_sweep {d : ℕ} (hd : sweep 1 d 1 = true) {n : ℕ}
    (hn : 0 < n) (hup : n ≤ 2^d) (h : ¬∃ p : ℕ, Prim n p) :
    n ∈ ({1,5,16} : Finset ℕ) :=
  sweep_sound hn (by omega : n < 1 + 2^d)
    (by intro p k _ hk h1; omega) hd h

def fastLeaf (m g n : ℕ) : Bool :=
  (decide (g < m) && Nat.gcd (m/g) g == 1) || g^n % m != 0

def fastSweep (s : ℕ) : ℕ → ℕ → Bool
  | 0, w => s == 1 || s == 5 || s == 16 ||
      fastLeaf (term s) (Nat.gcd w (term s)) s
  | d+1, w =>
    let left := blockProd s d
    let t := s+2^d
    fastSweep s d (w % left) && fastSweep t d (w * left % blockProd t d)
theorem fastLeaf_false {g m n : ℕ} (hgm : g ∣ m)
    (h : g^n % m = 0) : fastLeaf m g n = false := by
  have hnot : g < m → Nat.gcd (m/g) g ≠ 1 := by
    intro hlt hcop
    have hc : (m/g).Coprime g := hcop
    have hdv : m/g ∣ g^n := (Nat.div_dvd_of_dvd hgm).trans (Nat.dvd_of_mod_eq_zero h)
    have h1 := (hc.pow_right n).eq_one_of_dvd hdv
    have he := Nat.mul_div_cancel' hgm
    rw [h1, mul_one] at he
    exact hlt.ne he
  simpa [fastLeaf,h] using hnot

theorem fast_implies_sweep {s d w : ℕ} (h : fastSweep s d w = true) :
    sweep s d w = true := by
  induction d generalizing s w with
  | zero =>
    simp only [fastSweep, sweep, Bool.or_eq_true] at h ⊢
    rcases h with h|h
    · exact Or.inl h
    right
    by_contra! he
    simp only [bne_iff_ne, ne_eq, not_not] at he
    rw [fastLeaf_false (Nat.gcd_dvd_right _ _) he] at h
    contradiction
  | succ d ih =>
    rw [fastSweep] at h
    rw [sweep]
    exact Bool.and_eq_true_iff.mpr ⟨ih (Bool.and_eq_true_iff.mp h).1,
      ih (Bool.and_eq_true_iff.mp h).2⟩
def mergeRem (P A B : ℕ) : ℕ := ((A % P)*(B % P)) % P

def w49 : ℕ := mergeRem (blockProd 49153 13) (blockProd 1 15) (blockProd 32769 14)
def w57 : ℕ :=
  let P := blockProd 57345 13
  mergeRem P (mergeRem P (blockProd 1 15) (blockProd 32769 14)) (blockProd 49153 13)

theorem mergeRem_dvd {p P A B : ℕ} (hp : p ∣ P) (h : p ∣ A ∨ p ∣ B) :
    p ∣ mergeRem P A B := by
  apply (Nat.dvd_mod_iff hp).mpr
  rcases h with h|h
  · exact dvd_mul_of_dvd_left ((Nat.dvd_mod_iff hp).mpr h) _
  · exact dvd_mul_of_dvd_right ((Nat.dvd_mod_iff hp).mpr h) _

theorem checked_upper_aux
    (h32 : fastSweep 32769 14 (blockProd 1 15) = true)
    (h49 : fastSweep 49153 13 w49 = true)
    (h57 : fastSweep 57345 13 w57 = true)
    {n : ℕ} (hn : 32769 ≤ n) (hup : n ≤ 65536)
    (h : ¬∃ p : ℕ, Prim n p) : n ∈ ({1,5,16} : Finset ℕ) := by
  by_cases h1 : n < 49153
  · refine sweep_sound hn (by omega : n < 32769+2^14) ?_ (fast_implies_sweep h32) h
    intro p k _ hk hks hd
    exact hd.trans (term_dvd_block hk (by omega))
  by_cases h2 : n < 57345
  · have hn' : 49153 ≤ n := by omega
    have hhi : n < 49153+2^13 := by omega
    refine sweep_sound hn' hhi ?_ (fast_implies_sweep h49) h
    intro p k hpn hk hks hd
    apply mergeRem_dvd (hpn.trans (term_dvd_block hn' hhi))
    by_cases hlow : k < 32769
    · exact Or.inl (hd.trans (term_dvd_block hk (by omega)))
    · exact Or.inr (hd.trans (term_dvd_block (by omega) (by omega)))
  · have hn' : 57345 ≤ n := by omega
    have hhi : n < 57345+2^13 := by omega
    refine sweep_sound hn' hhi ?_ (fast_implies_sweep h57) h
    intro p k hpn hk hks hd
    have hp := hpn.trans (term_dvd_block hn' hhi)
    apply mergeRem_dvd hp
    by_cases hlow : k < 49153
    · left
      apply mergeRem_dvd hp
      by_cases h0 : k < 32769
      · exact Or.inl (hd.trans (term_dvd_block hk (by omega)))
      · exact Or.inr (hd.trans (term_dvd_block (by omega) (by omega)))
    · exact Or.inr (hd.trans (term_dvd_block (by omega) (by omega)))
