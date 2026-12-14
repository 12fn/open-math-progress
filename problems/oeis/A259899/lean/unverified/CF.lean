import salvage
namespace HeightSwitch.Records
open Real
noncomputable section
open OMA.S_oeis_a259899

def Best (x : ℝ) (m : ℕ) (p : ℤ) : Prop :=
  -1/2 < m*x-p ∧ m*x-p < 1 ∧
    ∀ j : ℕ, 0 < j → j < m → ∀ z : ℤ, |m*x-p| < |j*x-z|

lemma first_best {x : ℝ} {p : ℤ} (h : Best x 1 p) :
    ∃ n : ℕ, (p:ℚ)/((1:ℕ):ℚ) = x.convergent n := by
  obtain ⟨hl,hr,_⟩ := h
  rw [Nat.cast_one,one_mul] at hl hr
  by_cases ht : (p:ℝ) ≤ x
  · have he := Int.floor_eq_iff.mpr (show (p:ℝ) ≤ x ∧ x < (p:ℝ)+1 from ⟨ht,by linarith⟩)
    exact ⟨0,by simp [he]⟩
  · have he : ⌊x⌋ = p-1 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hf : 1/2 < Int.fract x := by rw [Int.fract,he]; push_cast; linarith
    have hh : 0 < Int.fract x := by linarith
    have hu : ⌊(Int.fract x)⁻¹⌋ = 1 := by
      rw [Int.floor_eq_iff,Int.cast_one,inv_eq_one_div,le_div_iff₀ hh,div_lt_iff₀ hh]
      constructor <;> linarith [Int.fract_lt_one x]
    exact ⟨1,by simp [hu,he]⟩

lemma best_step {x : ℝ} {p : ℤ} {m : ℕ} (hm : 1 < m) (h : Best x m p) :
    ∃ r : ℕ, 0 < r ∧ r < m ∧ (r:ℤ) = p-m*⌊x⌋ ∧
      Best (Int.fract x)⁻¹ r (m:ℤ) := by
  let t := Int.fract x
  let R := p-(m:ℤ)*⌊x⌋
  let E : ℝ := m*x-p
  have ht : 0 ≤ t := Int.fract_nonneg _
  have ht' : t < 1 := Int.fract_lt_one _
  have hr : E = m*t-R := by unfold E t R Int.fract; push_cast; ring
  have he : |E| < t := by
    have hh := h.2.2 1 (by decide) hm ⌊x⌋
    rw [Nat.cast_one,one_mul] at hh
    change |E| < |t| at hh
    rw [abs_of_nonneg ht] at hh
    exact hh
  have he' : |E| < 1-t := by
    have hh := h.2.2 1 (by decide) hm (⌊x⌋+1)
    rw [Nat.cast_one,one_mul,Int.cast_add,Int.cast_one,
      show x-((⌊x⌋:ℝ)+1) = t-1 by unfold t Int.fract; ring,abs_of_neg (by linarith : t-1 < 0)] at hh
    linarith
  have hm' : (1:ℝ) < m := by exact_mod_cast hm
  have ht0 : 0 < t := (abs_nonneg _).trans_lt he
  have hR : (0:ℝ) < R := by nlinarith [(abs_lt.mp he).2]
  have hR' : (R:ℝ) < m := by nlinarith [(abs_lt.mp he').1]
  let r := R.toNat
  have hr' : (r:ℤ) = R := Int.toNat_of_nonneg (by exact_mod_cast hR.le)
  have hh : (r:ℝ) = R := by exact_mod_cast hr'
  have hr0 : 0 < r := by exact_mod_cast (show (0:ℝ) < r by linarith)
  have hr1 : r < m := by exact_mod_cast (show (r:ℝ) < m by linarith)
  refine ⟨r,hr0,hr1,hr',?_⟩
  have ht2 : E < t/2 := by
    have hw := h.2.2 (m-1) (by omega) (by omega) (p-⌊x⌋)
    rw [Nat.cast_sub (by omega),Nat.cast_one,Int.cast_sub,
      show ((m:ℝ)-1)*x-((p:ℝ)-⌊x⌋) = E-t by unfold E t Int.fract; ring,
      abs_of_neg (show E-t < 0 by linarith [(abs_lt.mp he).2])] at hw
    change |E| < _ at hw
    linarith [le_abs_self E]
  have hE : r*t⁻¹-(m:ℤ) = -E/t := by
    push_cast
    field_simp
    linarith
  change Best t⁻¹ r _
  rw [Best,hE]
  refine ⟨(lt_div_iff₀ ht0).mpr (by linarith),
    (div_lt_iff₀ ht0).mpr (by linarith [(abs_lt.mp he).1]),?_⟩
  intro j hj hj' z
  by_contra! hy
  rw [show (j:ℝ)*t⁻¹-z = (j-z*t)/t by field_simp,abs_div,abs_div,abs_neg,
    div_le_div_iff_of_pos_right (abs_pos.mpr ht0.ne')] at hy
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hj2 : (j:ℝ)+1 ≤ r := by exact_mod_cast hj'
  have hz : (0:ℝ) < z := by
    apply pos_of_mul_pos_left _ ht0.le
    linarith [(abs_le.mp hy).2]
  have hz' : (z:ℝ) < m := by
    apply lt_of_mul_lt_mul_right _ ht0.le
    linarith [(abs_le.mp hy).1, (neg_le_abs E)]
  have hzz := Int.toNat_of_nonneg (show 0 ≤ z by exact_mod_cast hz.le)
  have hz1 : (z.toNat:ℝ) = (z:ℝ) := by exact_mod_cast hzz
  have hz2 : 0 < z.toNat := by exact_mod_cast (show (0:ℝ) < z.toNat by linarith)
  have hz3 : z.toNat < m := by exact_mod_cast (show (z.toNat:ℝ) < m by linarith)
  have hw := h.2.2 _ hz2 hz3 (z*⌊x⌋+j)
  rw [hz1, Int.cast_add,Int.cast_mul,Int.cast_natCast,
    show (z:ℝ)*x-(z*⌊x⌋+j) = -(j-z*t) by unfold t Int.fract; ring, abs_neg] at hw
  exact hw.not_ge hy

lemma best_convergent {x : ℝ} {p : ℤ} {m : ℕ} (hm : 0 < m) (h : Best x m p) :
    ∃ n : ℕ, (p:ℚ)/m = x.convergent n := by
  induction m using Nat.strong_induction_on generalizing x p with
  | h m ih =>
    rcases eq_or_lt_of_le (show 1 ≤ m from hm) with he|he
    · have hh : m = 1 := by omega
      subst m
      exact first_best h
    obtain ⟨r,hr,hr',hp,hh⟩ := best_step he h
    obtain ⟨n,hn⟩ := ih r hr' hr hh
    refine ⟨n+1,?_⟩
    rw [Real.convergent_succ,← hn,Int.cast_natCast,inv_div]
    have ht : (r:ℚ) = p-(m:ℚ)*⌊x⌋ := by exact_mod_cast hp
    rw [ht]
    field_simp
    ring

theorem record_convergent {x : ℝ} {m : ℕ} (hm : 1 < m) (h : Record x m) :
    ∃ n : ℕ, (x.convergent n).den = m := by
  have hh : Best x m (num x m) := by
    have ht : err x m < 1/2 := (h.2 1 (by decide) hm).trans_le (abs_sub_round _)
    unfold err at ht
    refine ⟨by linarith [(abs_lt.mp ht).1], by linarith [(abs_lt.mp ht).2], ?_⟩
    exact fun j hj hj' z => (h.2 j hj hj').trans_le (round_le _ _)
  obtain ⟨n,hn⟩ := best_convergent h.1 hh
  have hd := Rat.den_div_eq_of_coprime (b := (m:ℤ)) (a := num x m)
    (by exact_mod_cast h.1) (by simpa using (record_coprime h).symm)
  rw [Int.cast_natCast,hn] at hd
  exact ⟨n,by exact_mod_cast hd⟩

theorem convergent_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ t : ℕ, let m := ((1/K^2:ℝ).convergent t).den
      10^198 < m → Record (1/K^2) m → ∀ j : ℕ,
        (∀ n, Record (1/K^2) n → m < n → 3*m*j < m+n) → Check (K^2) m j := by
  rw [final_criterion hk hm]
  constructor
  · exact fun ht t => ht _
  · intro ht m hl hr
    obtain ⟨t,rfl⟩ := record_convergent (by omega : 1 < m) hr
    exact ht t hl hr

theorem sufficient_nonsquare {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (H : ∀ t : ℕ, let m := ((1/K^2:ℝ).convergent t).den
      10^198 < m → Record (1/K^2) m → ∀ j : ℕ,
        (∀ n, Record (1/K^2) n → m < n → 3*m*j < m+n) →
          Candidate (K^2) m (indexSquare (K^2) m j) →
            ¬ IsSquare (indexSquare (K^2) m j)) :
    Law := by
  rw [convergent_criterion hk hm]
  intro t m hl hr j hj
  unfold Check
  intro X h he hh
  have hc : Candidate (K^2) m X := he ▸ hh.2.1
  exact (H t hl hr j hj hc ⟨h+2,he.symm.trans (pow_two _)⟩).elim
#print axioms HeightSwitch.Records.convergent_criterion
#print axioms HeightSwitch.Records.sufficient_nonsquare
