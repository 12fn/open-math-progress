import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

open Finset
namespace HillCount

/-- A list of n distinct displacements. The total length is in the
one-norm, with both axes oriented in order of travel. -/
theorem pack (n q R : ℕ) (pos : 0 < R) (d : ℕ → ℕ × ℕ)
    (inj : Set.InjOn d (range n : Set ℕ))
    (length : ∑ i ∈ range n, ((d i).1 + (d i).2) ≤ q) :
    n ≤ R^2 + q/R := by
  let w (i : ℕ) := (d i).1 + (d i).2
  let small := (range n).filter fun i => w i < R
  let big := (range n).filter fun i => ¬ w i < R
  have s : small.card ≤ R^2 := by
    rw [sq, ← card_range R, ← card_product]
    apply card_le_card_of_injOn d
    · intro i hi
      have h := (mem_filter.mp hi).2
      unfold w at h
      exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
    · exact inj.mono (filter_subset _ _)
  have b : big.card ≤ q/R := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    calc
      big.card * R = ∑ _i ∈ big, R := by simp
      _ ≤ ∑ i ∈ big, w i := sum_le_sum fun i hi => le_of_not_gt (mem_filter.mp hi).2
      _ ≤ ∑ i ∈ range n, w i := sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ q := length
  have h : small.card + big.card = n :=
    (card_filter_add_card_filter_not (s := range n) fun i => w i < R).trans (card_range n)
  omega

/-- Integer points in an open graph interval. We can flip the vertical
coordinate before applying the lemma, to make the ordinates increasing.
Injectivity of the derivative suffices, with no bound on its size. -/
theorem lattice {a b : ℝ} {q R : ℕ} (pos : 0 < R)
    (f g : ℝ → ℝ) (df : ∀ z ∈ Set.Ioo a b, HasDerivAt f (g z) z)
    (dg : Set.InjOn g (Set.Ioo a b)) (s : Finset ℕ) (y : ℕ → ℕ)
    (hit : ∀ i ∈ s, (i : ℝ) ∈ Set.Ioo a b ∧ f i = y i ∧ i + y i ≤ q)
    (mon : MonotoneOn y (s : Set ℕ)) : s.card ≤ 1 + R^2 + q/R := by
  by_cases empty : s.card = 0
  · simp [empty]
  let n := s.card-1
  let v := s.orderEmbOfFin rfl
  let x (i : ℕ) := if h : i < s.card then v ⟨i,h⟩ else 0
  have mem (i : ℕ) (hi : i ≤ n) : x i ∈ s := by
    have h : i < s.card := by unfold n at hi; omega
    simp only [x,dif_pos h]
    exact s.orderEmbOfFin_mem rfl _
  have xs (i j : ℕ) (lt : i < j) (hj : j ≤ n) : x i < x j := by
    have h : j < s.card := by unfold n at hj; omega
    simp only [x,dif_pos h,dif_pos (lt.trans h)]
    exact v.strictMono lt
  let d (i : ℕ) := (x (i+1)-x i, y (x (i+1))-y (x i))
  have step (i : ℕ) (hi : i < n) :
      x i < x (i+1) ∧ y (x i) ≤ y (x (i+1)) := by
    have h := xs i _ (Nat.lt_succ_self i) hi
    exact ⟨h,mon (mem i hi.le) (mem _ hi) h.le⟩
  have length : ∑ i ∈ range n, ((d i).1 + (d i).2) ≤ q := by
    have aux (j : ℕ) (hj : j ≤ n) :
        ∑ i ∈ range j, ((d i).1 + (d i).2) ≤ x j + y (x j) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [sum_range_succ]
        obtain ⟨h₁,h₂⟩ := step j hj
        have old := ih (by omega)
        dsimp only [d] at old ⊢
        omega
    exact (aux n le_rfl).trans (hit _ (mem _ le_rfl)).2.2
  have point (i : ℕ) (hi : i < n) :
      ∃ u ∈ Set.Ioo (x i : ℝ) (x (i+1)), u ∈ Set.Ioo a b ∧
        g u * (d i).1 = (d i).2 := by
    obtain ⟨h₁,h₂⟩ := step i hi
    obtain ⟨l,fl,_⟩ := hit _ (mem i hi.le)
    obtain ⟨r,fr,_⟩ := hit _ (mem _ hi)
    have sub : Set.Icc (x i : ℝ) (x (i+1)) ⊆ Set.Ioo a b :=
      fun _ h => ⟨l.1.trans_le h.1, h.2.trans_lt r.2⟩
    have ab : (x i : ℝ) < x (i+1) := by exact_mod_cast h₁
    obtain ⟨z,hz,eq⟩ := exists_hasDerivAt_eq_slope f g ab
      (fun t ht => (df t (sub ht)).continuousAt.continuousWithinAt)
      (fun t ht => df t (sub (Set.Ioo_subset_Icc_self ht)))
    refine ⟨z,hz,sub (Set.Ioo_subset_Icc_self hz),?_⟩
    dsimp only [d]
    rw [Nat.cast_sub h₁.le, Nat.cast_sub h₂, ← fl, ← fr]
    exact (eq_div_iff (sub_ne_zero.mpr ab.ne')).mp eq
  have diff (i j : ℕ) (lt : i < j) (hj : j < n) : d i ≠ d j := by
    obtain ⟨u,hu,ua,eu⟩ := point i (lt.trans hj)
    obtain ⟨w,hw,wa,ew⟩ := point j hj
    have between : (x (i+1) : ℝ) ≤ x j := by
      rcases (show i+1 ≤ j by omega).eq_or_lt with e|e
      · rw [e]
      · exact_mod_cast (xs _ _ e hj.le).le
    have lt' : u < w := (hu.2.trans_le between).trans hw.1
    intro eq
    rw [eq] at eu
    have dx : (0:ℝ) < (d j).1 := by
      exact_mod_cast Nat.sub_pos_of_lt (step j hj).1
    exact lt'.ne (dg ua wa (mul_right_cancel₀ dx.ne' (eu.trans ew.symm)))
  have inj : Set.InjOn d (range n : Set ℕ) := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with lt|e|gt
    · exact (diff _ _ lt (mem_range.mp hj) eq).elim
    · exact e
    · exact (diff _ _ gt (mem_range.mp hi) eq.symm).elim
  have bound := pack n q R pos d inj length
  unfold n at bound
  omega

noncomputable section
open scoped Classical

def window (a b : ℝ) := Ioo ⌊a⌋₊ ⌈b⌉₊

def sift (a b : ℝ) (d : ℕ) (s : Finset ℕ) :=
  (window a b).filter fun n => d ∣ n ∧ ∀ p ∈ s, ¬ p ∣ n

theorem inside {a b : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    n ∈ window a b ↔ (n : ℝ) ∈ Set.Ioo a b := by
  simp only [window,mem_Ioo,Nat.floor_lt ha,Nat.lt_ceil,Set.mem_Ioo]

theorem multiples {a b : ℝ} (ha : 0 ≤ a) (ab : a < b) {d : ℕ} (hd : 0 < d) :
    |((sift a b d ∅).card : ℝ) - (b-a) / d| ≤ 1 := by
  have pos : (0:ℝ) < d := by exact_mod_cast hd
  have h0 := div_nonneg ha pos.le
  have h1 := div_pos (ha.trans_lt ab) pos
  have h2 := div_lt_div_of_pos_right ab pos
  have hcond (k : ℕ) : k ∈ window (a/d) (b/d) ↔ k*d ∈ window a b := by
    rw [inside h0,inside ha,Set.mem_Ioo,Set.mem_Ioo,
        div_lt_iff₀ pos,lt_div_iff₀ pos,Nat.cast_mul]
  have size : (sift a b d ∅).card = (window (a/d) (b/d)).card := by
    symm
    apply card_bij (fun k _ => k*d)
    · intro k hk
      simp [sift, (hcond k).mp hk]
    · intro i hi j hj eq
      exact Nat.eq_of_mul_eq_mul_right hd eq
    · intro n hn
      simp only [sift,mem_filter] at hn
      obtain ⟨k,hk⟩ := hn.2.1
      refine ⟨k,(hcond k).mpr ?_,?_⟩
      · rw [mul_comm k d, ← hk]
        exact hn.1
      · rw [mul_comm k d, ← hk]
  have e := Nat.floor_lt_ceil_of_lt_of_pos h2 h1
  rw [size,window,Nat.card_Ioo,Nat.cast_sub (by omega),Nat.cast_sub e.le,
      Nat.cast_one,sub_div,abs_le]
  constructor <;> linarith [Nat.le_ceil (b/d),Nat.floor_le h0,
    Nat.lt_floor_add_one (a/d),Nat.ceil_lt_add_one h1.le]

-- Inclusion-exclusion adapted from base/Tail.lean to arbitrary real endpoints.
theorem discrepancy {a b : ℝ} (ha : 0 ≤ a) (ab : a < b) (s : Finset ℕ)
    (pr : ∀ p ∈ s, Nat.Prime p) (d : ℕ) (hd : 0 < d)
    (cop : ∀ p ∈ s, d.Coprime p) :
    |((sift a b d s).card : ℝ) - (b-a) / d * ∏ p ∈ s, (1 - (p:ℝ)⁻¹)| ≤ 2^s.card := by
  induction s using Finset.induction_on generalizing d with
  | empty => simpa using multiples ha ab hd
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
    have rem : (sift a b d s).filter (fun n => p ∣ n) = sift a b (d*p) s := by
      ext n
      simp only [sift, mem_filter]
      constructor
      · rintro ⟨⟨h,hdn,rest⟩,hpn⟩
        exact ⟨h,cp.mul_dvd_of_dvd_of_dvd hdn hpn,rest⟩
      · rintro ⟨h,hm,rest⟩
        exact ⟨⟨h,dvd_of_mul_right_dvd hm,rest⟩,dvd_of_mul_left_dvd hm⟩
    have keep : (sift a b d s).filter (fun n => ¬ p ∣ n) = sift a b d (insert p s) := by
      ext n
      simp [sift]
      tauto
    have cnt := card_filter_add_card_filter_not (s := sift a b d s) (fun n => p ∣ n)
    rw [rem, keep] at cnt
    have dif : ((sift a b d (insert p s)).card : ℝ) =
        (sift a b d s).card - ((sift a b (d*p) s).card : ℝ) := by
      have : ((sift a b (d*p) s).card : ℝ) + (sift a b d (insert p s)).card =
        (sift a b d s).card := by exact_mod_cast cnt
      linarith
    rw [dif, prod_insert hp, card_insert_of_notMem hp, pow_succ, mul_two]
    refine le_trans (le_of_eq ?_) (le_trans (abs_sub _ _) (add_le_add ih₁ ih₂))
    congr 1
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

def reduced (a b : ℝ) (q : ℕ) :=
  (window a b).filter fun n => n.Coprime q

theorem mass {a b : ℝ} (ha : 0 ≤ a) (ab : a < b) {q : ℕ} (hq : 0 < q) :
    |((reduced a b q).card : ℝ) - (b-a)/q * q.totient| ≤ 2^q.primeFactors.card := by
  have eq : reduced a b q = sift a b 1 q.primeFactors := by
    ext n
    simp only [reduced,sift,mem_filter,one_dvd,true_and]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · intro cop p hp dn
      obtain ⟨pr,dq,_⟩ := Nat.mem_primeFactors.mp hp
      exact pr.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd dn dq)
    · intro h
      exact Nat.coprime_of_dvd fun p hp dn dq =>
        h p (Nat.mem_primeFactors.mpr ⟨hp,dq,hq.ne'⟩) dn
  have tot := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors q)
  push_cast at tot
  have cnt := discrepancy ha ab q.primeFactors
    (fun _ h => Nat.prime_of_mem_primeFactors h) 1 zero_lt_one
    (fun r _ => Nat.coprime_one_left r)
  rw [eq,tot, ← mul_assoc, div_mul_cancel₀ _ (by positivity : (q:ℝ) ≠ 0)]
  simpa using cnt

def qualifying (a b : ℝ) (q : ℕ) (f : ℝ → ℝ) :=
  (reduced a b q).filter fun (n : ℕ) => ¬ ∃ j : ℕ, f n = (j:ℝ)

/-- Per-arc estimate for a simultaneous elliptic piece, in dilated
coordinates. Use f(t)=q Y(t/q), or floor(q/2)-q Y(t/q) for a
decreasing graph. In the latter case every integral ordinate is
still nonnegative. -/
theorem arc {a b : ℝ} (ha : 0 ≤ a) (ab : a < b) {q R : ℕ}
    (hq : 0 < q) (hr : 0 < R) (f g : ℝ → ℝ)
    (df : ∀ z ∈ Set.Ioo a b, HasDerivAt f (g z) z)
    (dg : Set.InjOn g (Set.Ioo a b)) (mon : MonotoneOn f (Set.Ioo a b))
    (ub : ∀ z ∈ Set.Ioo a b, z + f z ≤ q) :
    |((qualifying a b q f).card : ℝ) - (b-a)/q * q.totient| ≤
       2^q.primeFactors.card + (1 + R^2 + q/R : ℕ) := by
  let s := (reduced a b q).filter fun (n : ℕ) => ∃ j : ℕ, f n = (j:ℝ)
  let y (n : ℕ) := ⌊f n⌋₊
  have hit (i : ℕ) (hi : i ∈ s) :
      (i:ℝ) ∈ Set.Ioo a b ∧ f i = y i ∧ i + y i ≤ q := by
    obtain ⟨r,j,hj⟩ := mem_filter.mp hi
    have win := (inside ha i).mp (mem_filter.mp r).1
    have e : f i = y i := by simp [y,hj]
    have l := ub i win
    rw [e] at l
    exact ⟨win,e,by exact_mod_cast l⟩
  have ym : MonotoneOn y (s : Set ℕ) := by
    intro i hi j hj le
    exact Nat.floor_mono (mon (hit i hi).1 (hit j hj).1 (by exact_mod_cast le))
  have cnt : (s.card:ℝ) ≤ (↑(1+R^2+q/R : ℕ) : ℝ) :=
    Nat.cast_le.mpr (lattice hr f g df dg s y hit ym)
  have eq : s.card + (qualifying a b q f).card = (reduced a b q).card :=
    card_filter_add_card_filter_not (s := reduced a b q) fun (n : ℕ) => ∃ j : ℕ, f n = (j:ℝ)
  have sum : (s.card:ℝ) + (qualifying a b q f).card = (reduced a b q).card :=
    by exact_mod_cast eq
  obtain ⟨low,high⟩ := abs_le.mp (mass ha ab hq)
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) s.card]

/-- Nonvanishing of the second derivative gives the required injectivity. -/
theorem from_sign {a b : ℝ} {g g' : ℝ → ℝ}
    (dg : ∀ z ∈ Set.Ioo a b, HasDerivAt g (g' z) z)
    (sign : ∀ z ∈ Set.Ioo a b, g' z ≠ 0) :
    Set.InjOn g (Set.Ioo a b) := by
  have sep (x y : ℝ) (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b)
      (lt : x < y) : g x ≠ g y := by
    have sub : Set.Icc x y ⊆ Set.Ioo a b :=
      fun _ h => ⟨hx.1.trans_le h.1, h.2.trans_lt hy.2⟩
    obtain ⟨z,hz,eq⟩ := exists_hasDerivAt_eq_slope g g' lt
      (fun t ht => (dg t (sub ht)).continuousAt.continuousWithinAt)
      (fun t ht => dg t (sub (Set.Ioo_subset_Icc_self ht)))
    intro h
    apply sign z (sub (Set.Ioo_subset_Icc_self hz))
    simpa [h] using eq
  intro x hx y hy eq
  exact le_antisymm (le_of_not_gt fun gt => sep _ _ hy hx gt eq.symm)
    (le_of_not_gt fun lt => sep _ _ hx hy lt eq)

/-- Explicit choice of the chord cutoff, with t the real cube root. -/
theorem cutoff {q : ℕ} {t : ℝ} (ht : 1 ≤ t) (h : t^3 = q) :
    0 < ⌈t⌉₊ ∧ (↑(1+⌈t⌉₊^2+q/⌈t⌉₊ : ℕ) : ℝ) ≤ 6*t^2 := by
  have ht0 : 0 < t := by linarith
  have l := Nat.le_ceil t
  have r := Nat.ceil_lt_add_one ht0.le
  have p : 0 < ⌈t⌉₊ := by exact_mod_cast ht0.trans_le l
  have e : (↑(q/⌈t⌉₊ : ℕ) : ℝ)*⌈t⌉₊ ≤ q := by
    exact_mod_cast Nat.div_mul_le_self q ⌈t⌉₊
  have u : (↑(q/⌈t⌉₊ : ℕ) : ℝ) ≤ t^2 := by
    apply le_of_mul_le_mul_right _ ht0
    calc
      _ ≤ (↑(q/⌈t⌉₊ : ℕ) : ℝ)*⌈t⌉₊ := mul_le_mul_of_nonneg_left l (by positivity)
      _ ≤ q := e
      _ = t^2*t := by rw [← h]; ring
  refine ⟨p,?_⟩
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
  have u₂ : (⌈t⌉₊:ℝ)^2 ≤ (2*t)^2 := by
    gcongr
    linarith
  nlinarith

/-- Sum per-piece discrepancies, allowing up to four endpoint pairs.
Each piece has its own label, with no disjointness condition on images. -/
theorem total {ι : Type*} [Fintype ι] {q : ℕ} {t : ℝ}
    (ht : 1 ≤ t) (h : t^3 = q)
    (count : ι → ℕ) (variation : ι → ℝ) (ends : ℕ) (he : ends ≤ 4)
    (local_est : ∀ i, |(count i : ℝ) - variation i * q.totient| ≤
       2^q.primeFactors.card + (1 + ⌈t⌉₊^2 + q/⌈t⌉₊ : ℕ)) :
    |(↑(ends + ∑ i, count i) : ℝ) - (∑ i, variation i) * q.totient| ≤
       4 + Fintype.card ι * ((2:ℝ)^q.primeFactors.card + 6*t^2) := by
  have bound := (cutoff ht h).2
  rw [Nat.cast_add,Nat.cast_sum,sum_mul,add_sub_assoc,← sum_sub_distrib]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (by positivity)]
    exact_mod_cast he
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    have u (i : ι) (_hi : i ∈ (univ : Finset ι)) :
        |(count i : ℝ) - variation i * q.totient| ≤
          (2:ℝ)^q.primeFactors.card + 6*t^2 :=
      (local_est i).trans (add_le_add (le_refl _) bound)
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum u

end
end HillCount
#print axioms HillCount.pack
#print axioms HillCount.lattice
#print axioms HillCount.mass
#print axioms HillCount.arc
#print axioms HillCount.from_sign
#print axioms HillCount.cutoff
#print axioms HillCount.total
