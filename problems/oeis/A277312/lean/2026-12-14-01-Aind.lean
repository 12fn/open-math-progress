import Aavoid
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma Independent.subset {S T : Finset ℕ} (h : Independent S) (ht : T ⊆ S) :
    Independent T := by
  intro p hp
  obtain ⟨hpr,hp'⟩ := h p (ht hp)
  refine ⟨hpr,fun hw => ?_⟩
  obtain ⟨k,hk,he,hd⟩ := hp' hw
  exact ⟨k,hk,he,hd.mono_right ht⟩

lemma Independent.bounded {S : Finset ℕ} (hi : Independent S) {R : ℕ}
    (h : ∀ p ∈ S, scale p ≤ R) : S ⊆ Nat.primesLE (sizeR R) := by
  intro p hp
  have hx := (scale_le p).trans (size_mono (h p hp))
  exact Nat.mem_primesLE.mpr ⟨by omega,(hi p hp).1⟩

lemma mass_le_primeMass {S : Finset ℕ} {P : ℕ → Prop} {R : ℕ}
    (h : S ⊆ Nat.primesLE (sizeR R)) (hp : ∀ p ∈ S, P p) : mass S ≤ primeMass P R := by
  classical
  exact mass_mono (fun p h' => mem_filter.mpr ⟨h h',hp p h'⟩)

lemma log_nat_nonneg (n : ℕ) : 0 ≤ Real.log n := by
  by_cases hn : n = 0
  · simp [hn]
  exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn)

lemma log_nat_step (n : ℕ) : Real.log n ≤ Real.log (n+1 : ℕ) := by
  by_cases hn : n = 0
  · simp [hn]
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)

noncomputable def errRate (n : ℕ) := 4 * (1 / (n:ℝ)^2)

lemma mass_inductive {R₀ : ℕ}
    (hh : ∀ R ≥ R₀, ∀ S : Finset ℕ, Independent S → Rich S R →
      mass (S.filter (fun p => scale p = R)) ≤ errRate R)
    (T : ℕ) {S : Finset ℕ} (hi : Independent S) (ht : ∀ p ∈ S, scale p ≤ T) :
    mass S ≤ 10 * Real.log T + 2 + mass (Nat.primesLE (sizeR R₀)) +
      ∑ n ∈ range (T+1), errRate n := by
  have hbasic (t : ℕ) {A : Finset ℕ} (hi : Independent A)
      (hA : ∀ p ∈ A, scale p ≤ t) (he : t ≤ R₀) :
      mass A ≤ 10 * Real.log t + 2 + mass (Nat.primesLE (sizeR R₀)) +
        ∑ n ∈ range (t+1), errRate n := by
    have hm := mass_mono (hi.bounded (R := R₀) fun p hp => (hA p hp).trans he)
    have hn : 0 ≤ ∑ n ∈ range (t+1), errRate n := sum_nonneg fun _ _ => by
      unfold errRate; positivity
    linarith [log_nat_nonneg t]
  induction T generalizing S with
  | zero => exact hbasic 0 hi ht (Nat.zero_le _)
  | succ t ih =>
    by_cases hb : t+1 ≤ R₀
    · exact hbasic _ hi ht hb
    by_cases hr : Rich S (t+1)
    · have hf := hh (t+1) (by omega) S hi hr
      have hg := ih (hi.subset (filter_subset (fun p => ¬ scale p = t+1) S)) (by
        intro p hp
        obtain ⟨hm,hn⟩ := mem_filter.mp hp
        have := ht p hm
        omega)
      have hs := sum_filter_add_sum_filter_not S (fun p => scale p = t+1) (fun p => 1 / (p:ℝ))
      rw [sum_range_succ]
      unfold mass at *
      linarith only [hg,hf,hs,log_nat_step t]
    · have hm := (mass_le_primeMass (P := (· ∈ S)) (hi.bounded ht) (fun _ h => h)).trans
        (le_of_not_gt hr)
      have hn : 0 ≤ ∑ n ∈ range (t+1+1), errRate n := sum_nonneg fun _ _ => by
        unfold errRate; positivity
      linarith only [hm,hn,mass_nonneg (Nat.primesLE (sizeR R₀))]

theorem independent_bound
    (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) :
    ∃ C : ℝ, ∀ T : ℕ, ∀ S : Finset ℕ, Independent S → (∀ p ∈ S, scale p ≤ T) →
      mass S ≤ 10 * Real.log T + C := by
  obtain ⟨_,hb⟩ := witness_if_finite hf
  obtain ⟨R₀,hR⟩ := eventually_atTop.mp (independent_block hb)
  refine ⟨2 + mass (Nat.primesLE (sizeR R₀)) + ∑' n, errRate n,fun T S hi ht => ?_⟩
  have hsum : Summable errRate :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 4
  have hs := hsum.sum_le_tsum (range (T+1)) fun n _ => by unfold errRate; positivity
  linarith only [hs,mass_inductive hR T hi ht]

theorem main_of_independent
    (h : ∀ C : ℝ, ∃ T : ℕ, ∃ S : Finset ℕ, Independent S ∧ (∀ p ∈ S, scale p ≤ T) ∧
      10 * Real.log T + C < mass S) :
    {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Infinite := by
  by_contra hf
  rw [Set.not_infinite] at hf
  obtain ⟨C,hC⟩ := independent_bound hf
  obtain ⟨T,S,hi,ht,hm⟩ := h C
  exact hm.not_ge (hC T S hi ht)

#print axioms main_of_independent
