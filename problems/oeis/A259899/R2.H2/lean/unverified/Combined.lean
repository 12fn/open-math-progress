import RFinal
import Rank

namespace HeightSwitch.Last
open OMA.S_oeis_a259899 Descent Records Endpoints Threshold Rapid Rapid.Fast Rapid.Data
noncomputable section
attribute [local instance] High.config High.quality

def den := cut 19295
def top := (state 19294).num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma certificate :
    den.Coprime top ∧ 18*(10^200)^50 < den ∧ den < 19*(10^200)^50 ∧
    -(S:ℤ) ≤ 20*((10:ℤ)^200)^50*((top:ℤ)*sl-den*S) ∧
    20*((10:ℤ)^200)^50*((top:ℤ)*su-den*S) ≤ S ∧
    -(S:ℤ) ≤ (den:ℤ)*((top:ℤ)*sl-den*S) ∧
    (den:ℤ)*((top:ℤ)*su-den*S) ≤ S := by decide +kernel

variable {K : ℝ} {m j : ℕ}

lemma den_error (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    (den:ℝ)*|(top:ℝ)*K^2-den| ≤ 1 := by
  have hs := (Rapid.fine_bounds High.valid hk hm).1
  change (sl:ℝ) ≤ K^2*S ∧ K^2*(S:ℝ) ≤ su at hs
  obtain ⟨_,_,_,_,_,hl,hr⟩ := certificate
  have hl' : -(S:ℝ) ≤ (den:ℝ)*((top:ℝ)*sl-den*S) := by exact_mod_cast hl
  have hr' : (den:ℝ)*((top:ℝ)*su-den*S) ≤ S := by exact_mod_cast hr
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) den),← abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) den),abs_le]
  have hq : 0 ≤ (den:ℝ)*top := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  constructor
  · apply le_of_mul_le_mul_right _ S_pos
    linarith only [hl',mul_le_mul_of_nonneg_left hs.1 hq]
  · apply le_of_mul_le_mul_right _ S_pos
    linarith only [hr',mul_le_mul_of_nonneg_left hs.2 hq]
lemma lower {s : ℝ} {b a m Y : ℕ} (hs : 2 ≤ s) (hc : b.Coprime a)
    (ha : (b:ℝ)*|(a:ℝ)*s-b| ≤ 1) (hm : 0 < m)
    (hY : b ≤ Y) (he : (3*(Y:ℝ)+1)*err (1/s) m ≤ 1) :
    b ≤ m := by
  by_contra! hl
  have h : (0:ℝ) < s := by linarith
  let p := num (1/s) m
  have h1 : (b:ℝ)*|m*(1/s)-(p:ℝ)| ≤ 1/3 := by
    have h' : 3*(b:ℝ) ≤ 3*(Y:ℝ)+1 := by
      linarith only [show (b:ℝ) ≤ Y by exact_mod_cast hY]
    change (b:ℝ)*err (1/s) m ≤ 1/3
    have hn : 0 ≤ err (1/s) m := abs_nonneg _
    linarith only [he,mul_le_mul_of_nonneg_right h' hn]
  have h2 : (m:ℝ)*|b*(1/s)-(a:ℝ)| ≤ 1/2 := by
    rw [show b*(1/s)-(a:ℝ) = -(a*s-(b:ℝ))/s by field_simp; ring,
      abs_div,abs_neg,abs_of_pos h,← mul_div_assoc,div_le_iff₀ h]
    have ht : (m:ℝ) ≤ b := by exact_mod_cast hl.le
    linarith only [hs,ha,mul_le_mul_of_nonneg_right ht (abs_nonneg (a*s-(b:ℝ)))]
  have hb : |(m:ℝ)*a-b*(p:ℝ)| < 1 := by
    rw [show (m:ℝ)*a-b*(p:ℝ) =
        b*(m*(1/s)-(p:ℝ))-m*(b*(1/s)-(a:ℝ)) by ring]
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) b),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
    linarith only [h1,h2]
  have hz : |(m:ℤ)*a-b*p| < 1 := by exact_mod_cast hb
  have hf : (m:ℤ)*a=b*p := by rw [abs_lt] at hz; omega
  have hd := hc.dvd_of_dvd_mul_right
    (show b ∣ m*a by rw [← Int.natCast_dvd_natCast,Nat.cast_mul]; exact ⟨p,hf⟩)
  exact hl.not_ge (Nat.le_of_dvd hm hd)

def Keep (s : ℝ) (m h : ℕ) : Prop :=
  Required s m h ∧ den ≤ (h+2)^2 ∧ Minimum s (h+2) ∧ grid s h < cutoff 2

def EndCheck (s : ℝ) (m h : ℕ) : Prop :=
  Keep s m h ∧ ((∀ i, Keep s m i → h ≤ i) ∨ (∀ i, Keep s m i → i ≤ h))

lemma monotone_class (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hmp : 0 < m) (hd : 0 ≤ deviationAt (1/K^2) m) {i j : ℕ}
    (hi : Keep (K^2) m i) (hj : Keep (K^2) m j) (hij : i < j) : False := by
  have hi' := hi.1.1
  have hf := hj.2.2.1 (i+2) (by omega)
  rw [same_rem hk hm i (by omega),same_rem hk hm j (by omega)] at hf
  have hpos : (0:ℝ) < m := by exact_mod_cast hmp
  exact (mul_lt_mul_of_pos_left hf hpos).not_ge (by
    rw [class_eq hk hm hi.1,class_eq hk hm hj.1]
    exact add_le_add (mul_le_mul_of_nonneg_right (Xmono hij).le hd) le_rfl)

lemma restricted (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hr : Record (1/K^2) m) (hl : 10^198 < m)
    (ht : ∀ i, EndCheck (K^2) m i → lateTest (K^2) i)
    (hh : Keep (K^2) m j) : lateTest (K^2) j := by
  classical
  have hf : {i | Keep (K^2) m i}.Finite :=
    (finite_step hk hm m hr).subset fun _ h => h.1
  let T := hf.toFinset
  have mem (i) : i ∈ T ↔ Keep (K^2) m i := Set.Finite.mem_toFinset _
  have H : j ∈ T := (mem _).mpr hh
  have ht' : T.Nonempty := ⟨_,H⟩
  let i := T.min' ht'
  let k := T.max' ht'
  have hi : Keep (K^2) m i := (mem _).mp (T.min'_mem ht')
  have hk' : Keep (K^2) m k := (mem _).mp (T.max'_mem ht')
  have ti := ht i ⟨hi,.inl (fun j hj => T.min'_le _ ((mem j).mpr hj))⟩
  have tk := ht k ⟨hk',.inr (fun j hj => T.le_max' _ ((mem j).mpr hj))⟩
  rcases (T.min'_le _ H).eq_or_lt with he|he
  · exact he ▸ ti
  rcases (T.le_max' _ H).eq_or_lt with he'|he'
  · exact he'.symm ▸ tk
  exact interior hk hm hr hl hi.1 hh.1 hk'.1 he he' ti tk

theorem criterion (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    OMA.R_oeis_a259899_R2.H2 ↔
      ∀ m : ℕ, den ≤ m → Record (1/K^2) m →
        ∀ j, EndCheck (K^2) m j → lateTest (K^2) j := by
  constructor
  · intro h m _ _ j hj
    have := hj.1.1.1
    exact (law_iff_late hk hm).mp (law_iff_h2.mpr h) j (by omega)
  intro ht
  apply (h2_iff_minima hk hm).mpr
  intro j hj hmin
  by_cases hl : (j+2)^2 < den
  · apply (late_bounds hk hm (by omega : 100 < j)).2
    exact Rapid.Fast.grid_prefix High.valid 19295 pass19295 hk hm j (by omega) hl
  rcases lt_or_ge (grid (K^2) j) (cutoff 2) with hg|hg
  · have hb : grid (K^2) j < 0.11 := hg.trans (by linarith only [edge_bounds.2.2.2])
    obtain ⟨m,hm',hr,hc⟩ := candidate_exists hk hm hj hb
    have hden := lower (scale_bounds hk hm).1 certificate.1 (den_error hk hm) hr.1
      (le_of_not_gt hl) hc.2.1
    exact restricted hk hm hr hm' (ht _ hden hr) ⟨⟨hj,hc,hb⟩,le_of_not_gt hl,hmin,hg⟩
  · exact (sharp_late hk hm hj tight_cert).2 hg

theorem final_test (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    OMA.R_oeis_a259899_R2.H2 ↔
      ∀ t : ℕ, let m := ((1/K^2:ℝ).convergent t).den
        den ≤ m → Record (1/K^2) m → ∀ j : ℕ, EndCheck (K^2) m j →
          cutoff (-2) < grid (K^2) j ∧
          dyckHeightCount (previous (K^2) j) (j+1) ≤ dyckHeightCount (previous (K^2) j) j := by
  rw [criterion hk hm]
  constructor
  · intro h t m hl hr j hj
    have ht := h _ hl hr j hj
    have h₁ := hj.1.1.1
    exact ⟨(sharp_late hk hm h₁ tight_cert).1 ht,(late_iff hk hm (by omega : 100 < j)).mp ht⟩
  · intro h m hl hr j hj
    have h₁ := hj.1.1.1
    have hu : 1 < den := lt_trans (by decide +kernel : 1 < 18*(10^200)^50) certificate.2.1
    obtain ⟨t,he⟩ := record_convergent (hu.trans_le hl) hr
    have hh := h t
    dsimp only at hh
    rw [he] at hh
    exact (late_iff hk hm (by omega : 100 < j)).mpr (hh hl hr j hj).2

end
end HeightSwitch.Last
