import Range
namespace PiPrefix.Window
open Polynomial OMA.S_oeis_a175799

structure Point where
  v : ℕ
  w : ℕ
  deriving DecidableEq

def Point.step (s : Point) (b p k a : ℕ) : Point :=
  ⟨s.v+(p*b)*a,s.w+p*((k+1)*a)⟩

def Good (b : ℕ) (s : Point) : Bool :=
  let g := s.v.gcd s.w
  decide (0 < g ∧ g ≤ b-10)

def Models (b k : ℕ) (s : Point) : Prop :=
  (s.v : ℤ) = (integerPrefix k).eval (b : ℤ) ∧
  (s.w : ℤ) = (integerPrefix k).derivative.eval (b : ℤ)

theorem initial_models (b : ℕ) : Models b 0 ⟨3,0⟩ := by
  have h : integerPrefix 0 = C (3:ℤ) := by simp [integerPrefix, decimal_zero]
  simp [Models,h]

theorem step_models {b k : ℕ} {s : Point} (h : Models b k s) :
    Models b (k+1) (s.step b (b^k) k (d (k+1))) := by
  obtain ⟨hv,hw⟩ := h
  simp only [Models, Point.step, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one,
    hv,hw, eval_succ, deriv_eval_succ,pow_succ]
  constructor <;> ring

theorem separable_of_good {n b : ℕ} {s : Point} (hb : 11 ≤ b)
    (hs : Models b n s) (hg : Good b s = true) : (P n).Separable := by
  obtain ⟨hv, hw⟩ := hs
  apply prefix_separable_of_gcd _ b hb
  dsimp only
  rw [← hv, ← hw, Int.gcd_natCast_natCast]
  exact of_decide_eq_true hg

def scan (b c D : ℕ) : ℕ → ℕ → ℕ → ℕ → Point → Point → Option (Point × Point)
  | 0, _, _, _, s, t => some (s,t)
  | r+1, k, p, q, s, t =>
    let a := D / 10^r % 10
    let s' := s.step b p k a
    let t' := t.step c q k a
    if Good b s' || Good c t' then scan b c D r (k+1) (p*b) (q*c) s' t' else none

theorem scan_sound {b c D : ℕ} (hb : 11 ≤ b) (hc : 11 ≤ c) (r k : ℕ)
    (s t u v : Point) (hs : Models b k s) (ht : Models c k t)
    (hd : ∀ i < r, D / 10^i % 10 = d (k+r-i))
    (h : scan b c D r k (b^k) (c^k) s t = some (u,v)) :
    Models b (k+r) u ∧ Models c (k+r) v ∧
    ∀ n, k < n → n ≤ k+r → (P n).Separable := by
  induction r generalizing k s t with
  | zero =>
    simp only [scan,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨hs,ht,by omega⟩
  | succ r ih =>
    have ha : D / 10^r % 10 = d (k+1) := by simpa [show k+(r+1)-r=k+1 by omega] using hd r (by omega)
    simp only [scan,ha] at h
    split at h
    · rename_i hg
      have hs' := step_models hs
      have ht' := step_models ht
      have htail := ih (k+1) _ _ hs' ht' (fun i hi => by
        convert hd i (by omega) using 1 <;> congr 1 <;> omega) (by simpa [pow_succ] using h)
      rw [show k+(r+1)=(k+1)+r by omega]
      refine ⟨htail.1, htail.2.1, ?_⟩
      intro n hn hn'
      by_cases he : n=k+1
      · subst n
        exact (Bool.or_eq_true_iff.mp hg).elim (separable_of_good hb hs') (separable_of_good hc ht')
      · exact htail.2.2 n (by omega) hn'
    · contradiction

def endDigits (M N width j : ℕ) := M / 10^(N-(j+1)*width)

theorem window_digits {M N width j : ℕ} (hf : ⌊Real.pi * 10^N⌋₊ = M) (he : (j+1)*width ≤ N)
    (i : ℕ) (hi : i < width) : endDigits M N width j / 10^i % 10 = d (j*width+width-i) := by
  have hx : (j+1)*width = j*width+width := Nat.succ_mul _ _
  rw [decimal_from_floor (N := N) (by omega) hf, endDigits, Nat.div_div_eq_div_mul, ← pow_add]
  congr 3
  omega

def seed (b width : ℕ) (inc : ℕ → Point) : ℕ → Point
  | 0 => ⟨3,0⟩
  | j+1 =>
    let s := seed b width inc j
    let p := b^(j*width)
    ⟨s.v + p*(inc j).v, s.w+p*(inc j).w⟩

def verifies (b c M N width : ℕ) (a e : ℕ → Point) (j : ℕ) : Prop :=
  scan b c (endDigits M N width j) width (j*width) (b^(j*width)) (c^(j*width))
    (seed b width a j) (seed c width e j) =
      some (seed b width a (j+1),seed c width e (j+1))

instance (b c M N width : ℕ) (a e : ℕ → Point) (j : ℕ) :
    Decidable (verifies b c M N width a e j) := inferInstanceAs (Decidable (_ = _))

theorem verified_prefixes {b c M N width q : ℕ} (a e : ℕ → Point) (hb : 11≤b) (hc : 11≤c)
    (hf : ⌊Real.pi*10^N⌋₊ = M) (hq : q*width ≤ N)
    (h : ∀j<q, verifies b c M N width a e j) :
    ∀ n, 1 ≤ n → n ≤ q*width → (P n).Separable := by
  have hs (j : ℕ) (hj : j ≤ q) :
      Models b (j*width) (seed b width a j) ∧ Models c (j*width) (seed c width e j) ∧
      ∀ n, 1 ≤ n → n ≤ j*width → (P n).Separable := by
    induction j with
    | zero => exact ⟨by simpa [seed] using initial_models b,by simpa [seed] using initial_models c,by omega⟩
    | succ j ih =>
      obtain ⟨hs,ht,earlier⟩ := ih (by omega)
      have he : (j+1)*width ≤ N := (Nat.mul_le_mul_right _ hj).trans hq
      have hblock := scan_sound hb hc width (j*width) _ _ _ _ hs ht
        (window_digits hf he) (h j (by omega))
      rw [Nat.succ_mul]
      exact ⟨hblock.1,hblock.2.1,fun n hn hn' =>
        if hprev : n ≤ j*width then earlier n hn hprev else hblock.2.2 n (by omega) hn'⟩
  exact (hs q le_rfl).2.2
end PiPrefix.Window
