import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open Finset
namespace HillTail

/-- The two Euler product estimates, with integer powers. -/
theorem products (q : ℕ) (hq : 0 < q) :
    q^5 ≤ (3 * q.totient)^6 ∧ (2^q.primeFactors.card)^3 < 27*q := by
  let s := q.primeFactors
  have prime (p : ℕ) (hp : p ∈ s) := Nat.prime_of_mem_primeFactors hp
  have rad : (∏ p ∈ s, p) ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have pos : 0 < (∏ p ∈ s, p) := prod_pos fun p hp => (prime p hp).pos
  let b : Finset ℕ := {2,3,5,7}
  have small : ∀ u ∈ b.powerset,
      (∏ p ∈ u, p^5) ≤ 3^6 * ∏ p ∈ u, (p-1)^6 ∧
      (∏ _p ∈ u, 8) < 27 * ∏ p ∈ u, p := by
    unfold b
    decide +kernel
  obtain ⟨e,f⟩ := small (s ∩ b) (mem_powerset.mpr inter_subset_right)
  have large (p : ℕ) (hp : p ∈ s \ b) : 8 ≤ p := by
    have h := prime p (mem_sdiff.mp hp).1
    have g := (mem_sdiff.mp hp).2
    by_contra! lt
    interval_cases p <;> solve | norm_num [b] at g | norm_num at h
  have le : (∏ p ∈ s \ b, p^5) ≤ ∏ p ∈ s \ b, (p-1)^6 := by
    refine prod_le_prod' fun p hp => ?_
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (large p hp)
    rw [show 8+k-1 = 7+k by omega]
    nlinarith [Nat.zero_le k, Nat.zero_le (k^2), Nat.zero_le (k^3),
      Nat.zero_le (k^4), Nat.zero_le (k^5), Nat.zero_le (k^6)]
  have split (g : ℕ → ℕ) : (∏ p ∈ s, g p) =
      (∏ p ∈ s ∩ b, g p) * ∏ p ∈ s \ b, g p := by
    rw [← prod_union (disjoint_left.mpr fun p hp h => (mem_sdiff.mp h).2 (mem_inter.mp hp).2)]
    congr 1
    ext
    simp
    tauto
  constructor
  · have part : (∏ p ∈ s, p)^5 ≤ 3^6 * (∏ p ∈ s, (p-1))^6 := by
      rw [← prod_pow, ← prod_pow, split, split (fun p => (p-1)^6), ← mul_assoc]
      exact Nat.mul_le_mul e le
    apply Nat.le_of_mul_le_mul_right _ (pow_pos pos 6)
    rw [← mul_pow, mul_assoc, Nat.totient_mul_prod_primeFactors, mul_pow, mul_pow]
    calc
      _ = q^5 * (∏ p ∈ s, p) * (∏ p ∈ s, p)^5 := by ring
      _ ≤ q^5 * q * (3^6 * (∏ p ∈ s, (p-1))^6) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ rad) part
      _ = _ := by dsimp [s]; ring
  · have le8 : (∏ _p ∈ s \ b, 8) ≤ ∏ p ∈ s \ b, p := prod_le_prod' large
    calc
      _ = ∏ _p ∈ s, 8 := by rw [prod_const, ← pow_mul, mul_comm, pow_mul]; rfl
      _ < 27 * ∏ p ∈ s, p := by
        rw [split, split (fun p => p), ← mul_assoc]
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right f (by positivity))
          (Nat.mul_le_mul_left _ le8)
      _ ≤ _ := Nat.mul_le_mul_left _ rad

def window (q : ℕ) := (range q).filter fun p => 12*q < 100*p ∧ 100*p < 13*q

def sift (q d : ℕ) (s : Finset ℕ) :=
  (window q).filter fun n => d ∣ n ∧ ∀ p ∈ s, ¬ p ∣ n

theorem multiples {q d : ℕ} (hq : 0 < q) (hd : 0 < d) :
    |((sift q d ∅).card : ℝ) - q / (100 * (d:ℝ))| ≤ 1 := by
  let a := 12*q/(100*d)
  let b := (13*q-1)/(100*d)
  have hd' : 0 < 100*d := by omega
  have hcond (k : ℕ) : k ∈ Ioc a b ↔ 12*q < 100*(k*d) ∧ 100*(k*d) < 13*q := by
    rw [mem_Ioc, Nat.div_lt_iff_lt_mul hd', Nat.le_div_iff_mul_le hd',
        show k*(100*d) = 100*(k*d) by ring]
    omega
  have size : (sift q d ∅).card = b-a := by
    rw [← Nat.card_Ioc, eq_comm]
    apply card_bij (fun k _ => k*d)
    · intro k hk
      obtain ⟨l,r⟩ := (hcond k).mp hk
      have ks : k*d < q := by omega
      simp [sift,window,l,r,ks]
    · intro i hi j hj eq
      exact Nat.eq_of_mul_eq_mul_right hd eq
    · intro n hn
      simp only [sift,window,mem_filter] at hn
      obtain ⟨k,hk⟩ := hn.2.1
      refine ⟨k,(hcond k).mpr ?_,?_⟩
      · rw [mul_comm k d, ← hk]
        exact hn.1.2
      · rw [mul_comm k d, ← hk]
  have ab : a ≤ b := Nat.div_le_div_right (by omega)
  have l₁ : a * (100*d) ≤ 12*q := Nat.div_mul_le_self _ _
  have l₂ : 12*q < 100*d * (a+1) := Nat.lt_mul_div_succ _ hd'
  have r₁ : b * (100*d) < 13*q :=
    lt_of_le_of_lt (Nat.div_mul_le_self (13*q-1) (100*d)) (by omega)
  have r₂ : 13*q ≤ 100*d * (b+1) := by
    have : 13*q-1 < 100*d * (b+1) := Nat.lt_mul_div_succ _ hd'
    omega
  rw [size, Nat.cast_sub ab, abs_le]
  have hdR : (0:ℝ) < 100*d := by positivity
  have l : (a:ℝ) * (100*d) ≤ 12*q := by exact_mod_cast l₁
  have L : 12*(q:ℝ) < 100*d * (a+1:ℝ) := by exact_mod_cast l₂
  have r : (b:ℝ) * (100*d) < 13*q := by exact_mod_cast r₁
  have R : 13*(q:ℝ) ≤ 100*d * (b+1:ℝ) := by exact_mod_cast r₂
  constructor
  · rw [le_sub_iff_add_le', ← le_sub_iff_add_le, div_le_iff₀ hdR]
    linarith
  · rw [sub_le_comm, le_div_iff₀ hdR]
    linarith

/-- Inclusion-exclusion with the multiples parameter in the induction. -/
theorem discrepancy {q : ℕ} (hq : 0 < q) (s : Finset ℕ)
    (pr : ∀ p ∈ s, Nat.Prime p) (d : ℕ) (hd : 0 < d)
    (cop : ∀ p ∈ s, d.Coprime p) :
    |((sift q d s).card : ℝ) - q / (100 * (d:ℝ)) * ∏ p ∈ s, (1 - (p:ℝ)⁻¹)| ≤ 2^s.card := by
  induction s using Finset.induction_on generalizing d with
  | empty => simpa using multiples hq hd
  | @insert p s hp ih =>
    have prp := pr p (mem_insert_self p s)
    have pri := fun r (hr : r ∈ s) => pr r (mem_insert_of_mem hr)
    have c := fun r (hr : r ∈ s) => cop r (mem_insert_of_mem hr)
    have cp := cop p (mem_insert_self p s)
    have ih₁ := ih pri d hd c
    have ih₂ := ih pri (d*p) (Nat.mul_pos hd prp.pos) (by
      intro r hr
      apply (c r hr).mul_left
      exact (Nat.coprime_primes prp (pri r hr)).mpr (fun eq => hp (eq ▸ hr)))
    have rem : (sift q d s).filter (fun n => p ∣ n) = sift q (d*p) s := by
      ext n
      simp only [sift, mem_filter]
      constructor
      · rintro ⟨⟨h,hdn,rest⟩,hpn⟩
        exact ⟨h,cp.mul_dvd_of_dvd_of_dvd hdn hpn,rest⟩
      · rintro ⟨h,hm,rest⟩
        exact ⟨⟨h,dvd_of_mul_right_dvd hm,rest⟩,dvd_of_mul_left_dvd hm⟩
    have keep : (sift q d s).filter (fun n => ¬ p ∣ n) = sift q d (insert p s) := by
      ext n
      simp [sift]
      tauto
    have cnt := card_filter_add_card_filter_not (s := sift q d s) (fun n => p ∣ n)
    rw [rem, keep] at cnt
    have dif : ((sift q d (insert p s)).card : ℝ) =
        (sift q d s).card - ((sift q (d*p) s).card : ℝ) := by
      have : ((sift q (d*p) s).card : ℝ) + (sift q d (insert p s)).card =
        (sift q d s).card := by exact_mod_cast cnt
      linarith
    rw [dif, prod_insert hp, card_insert_of_notMem hp, pow_succ, mul_two]
    refine le_trans (le_of_eq ?_) (le_trans (abs_sub _ _) (add_le_add ih₁ ih₂))
    congr 1
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

def candidates (q : ℕ) := sift q 1 q.primeFactors

theorem in_window {q n : ℕ} (hq : 0 < q) (hn : n ∈ candidates q) :
    12*(q:ℝ)/100 < n ∧ (n:ℝ) < 13*q/100 ∧ n.Coprime q := by
  simp only [candidates,sift,window,mem_filter] at hn
  obtain ⟨⟨_,l,r⟩,_,s⟩ := hn
  refine ⟨?_,?_,Nat.coprime_of_dvd (fun p hp hd h => ?_)⟩
  · rw [div_lt_iff₀ (by norm_num : (0:ℝ)<100), mul_comm (n:ℝ)]
    exact_mod_cast l
  · rw [lt_div_iff₀ (by norm_num : (0:ℝ)<100), mul_comm (n:ℝ)]
    exact_mod_cast r
  · exact s p (Nat.mem_primeFactors.mpr ⟨hp,h,hq.ne'⟩) hd

/-- For t = q^(1/6) the reduced count strictly exceeds t^4/50 + 2. -/
theorem many {q : ℕ} (hq : 0 < q) (t : ℝ) (ht : 14 ≤ t) (pow : t^6 = q) :
    t^4/50 + 2 < ((candidates q).card : ℝ) := by
  have tot := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors q)
  push_cast at tot
  have cnt := discrepancy hq q.primeFactors
    (fun _ h => Nat.prime_of_mem_primeFactors h) 1 zero_lt_one
    (fun r _ => Nat.coprime_one_left r)
  have lower : (q.totient : ℝ)/100 - 2^q.primeFactors.card ≤ (candidates q).card := by
    rw [tot]
    unfold candidates
    push_cast at cnt
    linarith [(abs_le.mp cnt).1]
  have ht0 : 0 < t := by linarith
  obtain ⟨e,f⟩ := products q hq
  have φ : t^5 ≤ 3*(q.totient : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 6 ≠ 0)).mp
    rw [← pow_mul, mul_comm 5 6, pow_mul, pow]
    exact_mod_cast e
  have ω : (2:ℝ)^q.primeFactors.card < 3*t^2 := by
    apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [mul_pow, ← pow_mul t, show (2:ℕ)*3=6 by rfl, pow]
    norm_num
    exact_mod_cast f
  have h : 196 ≤ t^2 := by nlinarith
  have j : 196*t^2 ≤ t^4 := by nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg t)]
  nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ t^4 by positivity)]

/-- Compare successive pairs in the ordered candidate list, skipping
one entry at a time. -/
theorem close_triple {q : ℕ} (hq : 0 < q) (t : ℝ) (ht : 14 ≤ t) (pow : t^6 = q) :
    ∃ a ∈ candidates q, ∃ b ∈ candidates q, ∃ c ∈ candidates q,
      a < b ∧ b < c ∧ ((c:ℝ)-a)^3 ≤ q := by
  let s := candidates q
  have size : t^4/50 + 2 < (s.card : ℝ) := many hq t ht pow
  let v := s.orderEmbOfFin rfl
  have mem (i : Fin s.card) : v i ∈ candidates q := s.orderEmbOfFin_mem rfl i
  have lo (i : Fin s.card) := (in_window hq (mem i)).1
  have hi (i : Fin s.card) := (in_window hq (mem i)).2.1
  by_contra! bad
  have steps (i : ℕ) (h : i < s.card) :
      ((i:ℝ)-1)*t^2 ≤ 2*((v ⟨i,h⟩:ℝ)-12*q/100) := by
    induction i using Nat.twoStepInduction with
    | zero => push_cast; nlinarith [lo ⟨0,h⟩,sq_nonneg t]
    | one => push_cast; linarith [lo ⟨1,h⟩]
    | more i ih _ =>
      let a : Fin s.card := ⟨i, by omega⟩
      let b : Fin s.card := ⟨i+1, by omega⟩
      let c : Fin s.card := ⟨i+2, h⟩
      have ab : v a < v b := v.strictMono (show i < i+1 by omega)
      have bc : v b < v c := v.strictMono (show i+1 < i+2 by omega)
      have sep : (q:ℝ) < ((v c:ℝ)-v a)^3 :=
        bad _ (mem a) _ (mem b) _ (mem c) ab bc
      have gap : t^2 < (v c:ℝ)-v a := by
        have ac : (v a:ℝ) < v c := by exact_mod_cast ab.trans bc
        apply (pow_lt_pow_iff_left₀ (sq_nonneg t) (sub_nonneg.mpr ac.le)
          (by decide : 3 ≠ 0)).mp
        rw [← pow_mul, show (2:ℕ)*3=6 by rfl, pow]
        exact sep
      dsimp only [a,c] at gap
      push_cast
      linarith [ih (by omega)]
  have two : (2:ℝ) < s.card := by nlinarith [sq_nonneg (t^2)]
  have pos : 2 < s.card := by exact_mod_cast two
  have last : s.card-1 < s.card := by omega
  have edge := steps (s.card-1) last
  rw [Nat.cast_sub (by omega), Nat.cast_one] at edge
  have tm : 0 < t := by linarith
  nlinarith [hi ⟨s.card-1,last⟩,mul_lt_mul_of_pos_right size (show 0 < t^2 by positivity)]

-- Secant argument from base/Counting.lean. Here we apply it to the
-- ordered triple obtained above.
open Set
/-- MVT on a subinterval, in a form without division. -/
theorem chord {f g : ℝ → ℝ} {a c x y : ℝ}
    (h : ∀ t ∈ Icc a c, HasDerivAt f (g t) t)
    (ax : a ≤ x) (yc : y ≤ c) (xy : x < y) :
    ∃ z ∈ Ioo x y, g z * (y-x) = f y - f x := by
  have sub : Icc x y ⊆ Icc a c := Icc_subset_Icc ax yc
  obtain ⟨z,hz,eq⟩ := exists_hasDerivAt_eq_slope f g xy
    (fun t ht => (h t (sub ht)).continuousAt.continuousWithinAt)
    (fun t ht => h t (sub (Ioo_subset_Icc_self ht)))
  exact ⟨z,hz,(eq_div_iff (sub_ne_zero.mpr xy.ne')).mp eq⟩

/-- No three lattice hits in a strip of horizontal width at most q^(1/3).
Take f(t)=q Y(t/q). This proof uses two secants and a third MVT on f'. -/
theorem three {q : ℝ} (hq : 0 < q)
    (a b c i j k : ℤ) (ab : (a:ℝ) < b) (bc : (b:ℝ) < c)
    {f g h : ℝ → ℝ}
    (df : ∀ t ∈ Icc (a:ℝ) c, HasDerivAt f (g t) t)
    (dg : ∀ t ∈ Icc (a:ℝ) c, HasDerivAt g (h t) t)
    (curv : ∀ t ∈ Icc (a:ℝ) c, -4/q < h t ∧ h t < 0)
    (fa : f a = i) (fb : f b = j) (fc : f c = k) :
    q < ((c:ℝ)-a)^3 := by
  obtain ⟨u,hu,eu⟩ := chord df le_rfl bc.le ab
  obtain ⟨v,hv,ev⟩ := chord df ab.le le_rfl bc
  obtain ⟨w,hw,ew⟩ := chord dg hu.1.le hv.2.le (hu.2.trans hv.1)
  obtain ⟨lo,hi⟩ := curv w ⟨(hu.1.trans hw.1).le,(hw.2.trans hv.2).le⟩
  rw [fa,fb] at eu
  rw [fb,fc] at ev
  let d : ℤ := (j-i)*(c-b) - (k-j)*(b-a)
  have eq : (d:ℝ) = -h w*(v-u)*((b:ℝ)-a)*(c-b) := by
    dsimp [d]
    push_cast
    rw [← eu,← ev,neg_mul,ew]
    ring
  have h₁ : 0 < (b:ℝ)-a := sub_pos.mpr ab
  have h₂ : 0 < (c:ℝ)-b := sub_pos.mpr bc
  have h₃ : 0 < v-u := sub_pos.mpr (hu.2.trans hv.1)
  have h₄ : 0 < (c:ℝ)-a := sub_pos.mpr (ab.trans bc)
  have pos : 0 < (d:ℝ) := by
    rw [eq]
    exact mul_pos (mul_pos (mul_pos (neg_pos.mpr hi) h₃) h₁) h₂
  have one : (1:ℝ) ≤ d := by
    have : 0 < d := by exact_mod_cast pos
    exact_mod_cast (show 1 ≤ d by omega)
  have l : q*(-h w) < 4 := by linarith [(div_lt_iff₀ hq).mp lo]
  have width : v-u ≤ (c:ℝ)-a := by linarith [hu.1,hv.2]
  have amgm : 4*((b:ℝ)-a)*(c-b) ≤ ((c:ℝ)-a)^2 := by
    nlinarith [sq_nonneg ((b:ℝ)-a-(c-b))]
  calc
    q ≤ q*d := le_mul_of_one_le_right hq.le one
    _ = q*(-h w)*((v-u)*((b:ℝ)-a)*(c-b)) := by rw [eq]; ring
    _ < 4*((v-u)*((b:ℝ)-a)*(c-b)) :=
      mul_lt_mul_of_pos_right l (mul_pos (mul_pos h₃ h₁) h₂)
    _ = (v-u)*(4*((b:ℝ)-a)*(c-b)) := by ring
    _ ≤ ((c:ℝ)-a)*((c-a:ℝ)^2) :=
      mul_le_mul width amgm (by positivity) h₄.le
    _ = _ := by ring

/-- The infinite tail in §8. Supply f(t) = q Y(t/q), g = f', h = f''. -/
theorem tail (q : ℕ) (hq : 8000000 ≤ q) (f g h : ℝ → ℝ)
    (df : ∀ x ∈ Set.Ioo (12*(q:ℝ)/100) (13*q/100), HasDerivAt f (g x) x)
    (dg : ∀ x ∈ Set.Ioo (12*(q:ℝ)/100) (13*q/100), HasDerivAt g (h x) x)
    (curv : ∀ x ∈ Set.Ioo (12*(q:ℝ)/100) (13*q/100), -4/(q:ℝ) < h x ∧ h x < 0) :
    ∃ p : ℕ, 12*(q:ℝ)/100 < p ∧ (p:ℝ) < 13*q/100 ∧ p.Coprime q ∧
      ∀ z : ℤ, f p ≠ z := by
  have pos : 0 < q := by omega
  have pos' : (0:ℝ) < q := by exact_mod_cast pos
  let t := (q:ℝ) ^ ((6:ℕ):ℝ)⁻¹
  have ht := Real.rpow_nonneg pos'.le ((6:ℕ):ℝ)⁻¹
  have pow : t^6 = q := Real.rpow_inv_natCast_pow pos'.le (by decide : 6 ≠ 0)
  have ht' : 14 ≤ t := by
    apply (pow_le_pow_iff_left₀ (by norm_num) ht (by decide : 6 ≠ 0)).mp
    rw [pow]
    exact_mod_cast (show 14^6 ≤ q by omega)
  obtain ⟨a,ha,b,hb,c,hc,ab,bc,short⟩ := close_triple pos t ht' pow
  by_contra! all_int
  have hit (n : ℕ) (hn : n ∈ candidates q) : ∃ z : ℤ, f n = z := by
    obtain ⟨l,r,cp⟩ := in_window pos hn
    exact all_int n l r cp
  obtain ⟨i,fa⟩ := hit a ha
  obtain ⟨j,fb⟩ := hit b hb
  obtain ⟨k,fc⟩ := hit c hc
  have wide : (q:ℝ) < ((c:ℝ)-a)^3 := by
    have sub : Set.Icc (a:ℝ) (c:ℝ) ⊆ Set.Ioo (12*(q:ℝ)/100) (13*q/100) :=
      fun x hx => ⟨lt_of_lt_of_le (in_window pos ha).1 hx.1,
        lt_of_le_of_lt hx.2 (in_window pos hc).2.1⟩
    have tri := three pos' a b c i j k
    push_cast at tri
    exact tri (by exact_mod_cast ab) (by exact_mod_cast bc)
      (fun x hx => df x (sub hx)) (fun x hx => dg x (sub hx))
      (fun x hx => curv x (sub hx)) fa fb fc
  exact wide.not_ge short

end HillTail
#print axioms HillTail.products
#print axioms HillTail.discrepancy
#print axioms HillTail.close_triple
#print axioms HillTail.tail
