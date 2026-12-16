import Phase
namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

open Sift (badOrder badCount)
lemma bad_add {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    badCount (a*b) = badCount a + badCount b := by
  have he : (a*b).primeFactors = a.primeFactors ∪ b.primeFactors :=
    Nat.primeFactors_mul ha hb
  have he' (x : ℕ) (s : Finset ℕ) (hs : x.primeFactors ⊆ s) :
      badCount x = ∑ p ∈ s,badOrder x p := by
    apply sum_subset hs
    intro p _ hp
    have hz : x.factorization p = 0 := by
      by_contra h
      exact hp (by rw [←Nat.support_factorization];exact Finsupp.mem_support_iff.mpr h)
    simp [badOrder,hz]
  rw [he' a _ (show a.primeFactors ⊆ (a*b).primeFactors by rw [he];exact subset_union_left),
    he' b _ (show b.primeFactors ⊆ (a*b).primeFactors by rw [he];exact subset_union_right),
    ←sum_add_distrib,badCount]
  refine sum_congr rfl fun p hp => ?_
  simp only [badOrder,Nat.factorization_mul ha hb,Finsupp.add_apply]
  split <;> simp

open scoped Classical in
def twist (B j m : ℕ) : ℂ := if ∀ p ∈ small B, ¬p ∣ m then (zeta^badCount m)^j else 0

lemma twist_mul (B j : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    twist B j (a*b) = twist B j a * twist B j b := by
  classical
  have he : (∀ p ∈ small B, ¬p ∣ a*b) ↔ (∀ p ∈ small B, ¬p ∣ a) ∧
      (∀ p ∈ small B, ¬p ∣ b) := by
    constructor
    · intro h
      exact ⟨fun p hp hd => h _ hp (dvd_mul_of_dvd_left hd _),
        fun p hp hd => h _ hp (dvd_mul_of_dvd_right hd _)⟩
    · rintro ⟨h₁,h₂⟩ p hp hd
      exact ((small_spec.mp hp).2.1.1.dvd_mul.mp hd).elim (h₁ p hp) (h₂ p hp)
  simp only [twist,he,bad_add ha hb,pow_add,mul_pow]
  split_ifs <;> simp_all

lemma twist_unit (B j : ℕ) : twist B j 1 = 1 := by
  have h : ∀ p ∈ small B, ¬ p ∣ 1 :=
    fun p hp => (small_spec.mp hp).2.1.1.not_dvd_one
  rw [twist,if_pos h];simp [badCount]

lemma twist_bound (B j m : ℕ) : ‖twist B j m‖ ≤ 1 := by
  unfold twist
  split <;> simp [norm_pow,zeta_root.norm'_eq_one (by decide)]

def oscillation (n t a j : ℕ) : ℝ :=
  ∑ i ∈ (range (extent t)).filter (fun i => i ≡ a [MOD 5]),
    (twist (t^92) j (shift n (i+1)).toNat).re

lemma oscillation_eq {n t : ℕ} (hn : range_for n t) (a j : ℕ) :
    oscillation n t a j = ∑ i ∈ rough n t a,wave (countAt n i) j := by
  classical
  have h : rough n t a =
      ((range (extent t)).filter (fun i => i ≡ a [MOD 5])).filter (Avoids n (small (t^92))) := by
    ext i
    simp only [rough,mem_survivors,mem_filter,mem_range,and_assoc]
  rw [oscillation,h];conv_rhs => rw [sum_filter]
  refine sum_congr rfl fun i hi => ?_
  have hm := positive_window hn.1 (mem_range.mp (mem_filter.mp hi).1)
  have he : (∀ p ∈ small (t^92), ¬ p ∣ (shift n (i+1)).toNat) ↔
      Avoids n (small (t^92)) i := by
    simp only [Avoids,←Int.natCast_dvd_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ shift n (i+1))]
  simp only [twist,he]
  split <;> simp [wave,countAt]


def clearOn (n t a : ℕ) := (rough n t a).filter (fun i => countAt n i = 0)

lemma projection {n t a : ℕ} (ht : 1 < t) (hn : range_for n t) (ha : nonsquare n a) :
    ((rough n t a).card:ℝ) + 2*oscillation n t a 1 + 2*oscillation n t a 2 +
      2*oscillation n t a 3 + 2*oscillation n t a 4 + oscillation n t a 5 =
      ↑(clearOn n t a).card * 10 := by
  have h := sum_congr (s₁ := rough n t a) rfl fun i hi =>
    fold_wave (at_rough ht hn ha hi).1 (at_rough ht hn ha hi).2.1
  simp only [sum_add_distrib,←mul_sum,←sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  simp only [oscillation_eq hn,clearOn]
  exact h

lemma two_clear {n t a : ℕ} (ht : 1 < t) (hn : range_for n t) (ha : nonsquare n a)
    (hc : 1 < (clearOn n t a).card) : DoubleRep n := by
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp hc
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  obtain ⟨u,hu,eu⟩ := (at_rough ht hn ha hi).2.2 hi'
  obtain ⟨v,hv,ev⟩ := (at_rough ht hn ha hj).2.2 hj'
  exact ⟨u,v,hu,hv,by intro he;rw [he,ev] at eu;omega⟩


theorem strong_bias {n t a : ℕ} (ht : 1 < t) (hn : range_for n t) (ha : nonsquare n a)
    (hf : ¬DoubleRep n) :
    ∃ j ∈ Icc 1 5, 9*oscillation n t a j ≤ 10 - ((rough n t a).card:ℝ) := by
  have hc : (clearOn n t a).card ≤ 1 := le_of_not_gt (fun h => hf (two_clear ht hn ha h))
  have hc' : ((clearOn n t a).card:ℝ) ≤ 1 := by exact_mod_cast hc
  by_contra! h
  linarith only [projection ht hn ha,hc',h 1 (by decide),h 2 (by decide),
    h 3 (by decide),h 4 (by decide),h 5 (by decide)]

theorem five_frequencies : ∀ᶠ n : ℕ in atTop, ¬DoubleRep n →
    ∃ t ≥ 200000, range_for n t ∧ ∃ a : ℕ, nonsquare n a ∧
    ∃ j ∈ Icc 1 5, oscillation n t a j ≤ -((rough n t a).card:ℝ)/10 ∧
      (t:ℝ)^455 / 100 ≤ (rough n t a).card := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (rough_bound.and (eventually_ge_atTop 200000))
  filter_upwards [covering k] with n hn
  intro hf
  obtain ⟨t,ht,hr⟩ := hn
  obtain ⟨a,ha⟩ := choose_progression n
  obtain ⟨hs,ht'⟩ := hk t ht
  obtain ⟨j,hj,hb⟩ := strong_bias (by omega) hr (show nonsquare n a from ha) hf
  have hl : (200000:ℝ) ≤ (t:ℝ)^455 := by
    exact_mod_cast ht'.trans (Nat.le_self_pow (by decide) t)
  exact ⟨t,ht',hr,a,ha,j,hj,by linarith [hs n a],hs n a⟩

#print axioms five_frequencies

end
end A270706.Grid
