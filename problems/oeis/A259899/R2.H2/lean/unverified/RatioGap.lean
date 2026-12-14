import Edge

namespace HeightSwitch.Runs
open OMA.S_oeis_a259899 Threshold
noncomputable section

def Y (n : ℕ) : ℤ := (((modalHeight n - 1 : ℕ) : ℤ) + 2)^2
def R (s : ℝ) (n : ℕ) : ℝ := Y n - s*n - shiftQ s
def Small (s : ℝ) (n : ℕ) : Prop := 0 < n ∧ 0 < R s n ∧ n * R s n < 0.105

lemma miss_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n : ℕ} (hn : 1 ≤ n) (he : (modalHeight n:ℤ) ≠ guess (K^2) n) :
    Small (K^2) n := by
  let h := modalHeight n - 1
  obtain ⟨⟨hl,_⟩,hp⟩ := Isolation.miss_position hk hm hn he
  change 18*10^99 < h + 2 at hl
  change n = previous (K^2) h at hp
  have hg : grid (K^2) h < 0.105 := by
    by_contra! hbad
    have hcut := edge_bounds.2.2.2
    have ht := (sharp_late hk hm hl tight_cert).2 (by linarith only [hcut,hbad])
    have hw := (late_iff hk hm (by omega : 100 < h)).mp ht
    rw [←hp] at hw
    have hi : modalHeight n = h + 1 := by unfold h at *; omega
    have hstrict := mode_strict n h hn (by omega) (by omega)
    rw [hi] at hstrict
    exact hstrict.not_ge hw
  obtain ⟨_,hr,_,hres,_⟩ := grid_facts hk hm h (by omega)
  rw [←hp] at hres
  have heq : R (K^2) n = residual (K^2) n h := by simp [R,Y,residual,h]
  have hpos := mul_pos (sq_pos_of_pos hk) hr
  refine ⟨hn,heq.symm ▸ (hres.symm ▸ hpos : 0 < residual (K^2) n h),?_⟩
  rw [heq,hres,mul_left_comm,← mul_assoc]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hr.le) hg
  unfold residual at hres
  linarith only [hres, hpos, (sharp_shift hk hm).1]

lemma numeric {B C t d u v w : ℝ}
    (hB : 0 < B) (hC : 0 < C) (ht : 0 < t) (hd : 0 < d)
    (hB' : B ≤ 4) (hC' : C ≤ 1-t/4) (ht' : t ≤ 3) (hd' : d ≤ 3/4)
    (hBd : B ≤ 1+4*d)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hu' : u < 0.105) (hv' : v < 0.105) (hw' : w < 0.105)
    (z : ℤ) (hz : (z:ℝ) = B*t*u+C*d*w-(t+d)*v) :
    z = 0 ∨ (z = 1 ∧ 2 < B ∧ 0.08 < u ∧ v < 0.08) := by
  have hc : C ≤ 1 := by linarith
  have hc' : 0 ≤ 1-t/4 := hC.le.trans hC'
  have ht₁ : C*d*w ≤ 1*(3/4)*0.105 := by gcongr
  have ht₂ : B*t*u ≤ 4*3*0.105 := by gcongr
  have ht₃ : (t+d)*v ≤ (3+3/4)*0.105 := by gcongr
  have hpos : 0 < (t+d)*v := by positivity
  have hl : (-1:ℤ) < z := by
    have he : (-1:ℝ) < z := by
      linarith only [hz, ht₃, show 0 < B*t*u by positivity, show 0 < C*d*w by positivity]
    exact_mod_cast he
  have hr : z < (2:ℤ) := by
    have he : (z:ℝ) < 2 := by linarith only [hz,ht₁,ht₂,hpos]
    exact_mod_cast he
  by_cases h : z = 0
  · exact Or.inl h
  have he : z = 1 := by omega
  rw [he,Int.cast_one] at hz
  refine Or.inr ⟨he,?_,?_,?_⟩
  · by_contra! hf
    have hh : B*t*u ≤ 2*3*0.105 := by gcongr
    linarith only [hz,ht₁,hh,hpos]
  · by_contra! hf
    have hh : B*t*u ≤ 4*t*0.08 := by gcongr
    have hj : C*d*w ≤ (1-t/4)*(3/4)*0.105 := by gcongr
    linarith only [hz,hh,hj,hpos,ht']
  · by_contra! hf
    have hh : B*t*u ≤ (1+4*d)*t*0.105 := by gcongr
    have hj : C*d*w ≤ (1-t/4)*d*0.105 := by gcongr
    have hm : (t+d)*0.08 ≤ (t+d)*v := by gcongr
    have hk : d*t ≤ (3/4)*3 := by gcongr
    linarith only [hz,hh,hj,hm,hk,hd',ht']

def det (a b c : ℕ) : ℤ :=
  ((b:ℤ)-a)*(Y c-Y b)-((c:ℤ)-b)*(Y b-Y a)

lemma det_eq (s : ℝ) (a b c : ℕ) :
    (det a b c:ℝ) = ((c:ℝ)-b)*R s a + ((b:ℝ)-a)*R s c - ((c:ℝ)-a)*R s b := by
  unfold det R
  push_cast
  ring

lemma triple {s : ℝ} {a b c : ℕ} (ha : Small s a) (hb : Small s b) (hc : Small s c)
    (hab : a < b) (hbc : b < c) (hba : b ≤ 4*a) (hcb : c ≤ 4*b) :
    det a b c = 0 ∨ (det a b c = 1 ∧ 2*a < b ∧
      0.08 < a * R s a ∧ b * R s b < 0.08) := by
  have A : (0:ℝ) < a := by exact_mod_cast ha.1
  have B : (0:ℝ) < b := by exact_mod_cast hb.1
  have C : (0:ℝ) < c := by exact_mod_cast hc.1
  have H : (a:ℝ) < b := by exact_mod_cast hab
  have J : (b:ℝ) < c := by exact_mod_cast hbc
  have H' : (b:ℝ) ≤ 4*a := by exact_mod_cast hba
  have J' : (c:ℝ) ≤ 4*b := by exact_mod_cast hcb
  have h₁ : (b:ℝ)/c ≤ 1-((c:ℝ)-b)/b/4 := by
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr J.le) (sub_nonneg.mpr J')]
  have h₂ : (b:ℝ)/a ≤ 1+4*(((b:ℝ)-a)/b) := by
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr H.le) (sub_nonneg.mpr H')]
  have h₃ : ((c:ℝ)-b)/b ≤ 3 := by rw [div_le_iff₀ B]; linarith
  have h₄ : ((b:ℝ)-a)/b ≤ 3/4 := by rw [div_le_iff₀ B]; linarith
  have hx := numeric (by positivity) (by positivity) (div_pos (sub_pos.mpr J) B)
    (div_pos (sub_pos.mpr H) B) ((div_le_iff₀ A).mpr H') h₁ h₃ h₄ h₂
    (mul_pos A ha.2.1) (mul_pos B hb.2.1) (mul_pos C hc.2.1)
    ha.2.2 hb.2.2 hc.2.2 (det a b c) (by rw [det_eq s]; field_simp; ring)
  rcases hx with h|⟨h,h',h''⟩
  · exact Or.inl h
  · have hh := (lt_div_iff₀ A).mp h'
    exact Or.inr ⟨h,by exact_mod_cast hh,h''⟩

theorem four {s : ℝ} {a b c z : ℕ} (ha : Small s a) (hb : Small s b)
    (hc : Small s c) (hz : Small s z) (hab : a < b) (hbc : b < c) (hcz : c < z)
    (hba : b ≤ 4*a) (hcb : c ≤ 4*b) (hzc : z ≤ 4*c) :
    det b c z = 0 := by
  rcases triple hb hc hz hbc hcz hcb hzc with h|⟨h,h',hu,_⟩
  · exact h
  rcases triple ha hb hc hab hbc hba hcb with e|⟨_,_,_,hv⟩
  · have hd : ((c:ℤ)-b) ∣ ((b:ℤ)-a) := by
      refine ⟨((b:ℤ)-a)*(Y z-Y c)-((z:ℤ)-c)*(Y b-Y a),?_⟩
      unfold det at e h
      linear_combination -((b:ℤ)-a)*h - ((z:ℤ)-c)*e
    have := Int.le_of_dvd (by omega) hd
    omega
  · exact False.elim (hu.not_ge hv.le)

lemma extend_line {s m q : ℝ} {a b c : ℕ} (hab : a < b) (h : det a b c = 0)
    (ha : R s a = m*a+q) (hb : R s b = m*b+q) : R s c = m*c+q := by
  have e := det_eq s a b c
  rw [h,Int.cast_zero,ha,hb] at e
  apply mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt (show (a:ℝ)<b by exact_mod_cast hab)))
  linear_combination -e

lemma linear_impossible {s m q : ℝ}
    (h : ∀ N : ℕ, ∃ k ≥ N, Small s k ∧ R s k = m*k+q) : False := by
  obtain ⟨b,_,hb,hb'⟩ := h 0
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / R s b)
  obtain ⟨c,hc,hc',hc''⟩ := h (max N b)
  have hc₁ : (N:ℝ) ≤ c := by exact_mod_cast (le_of_max_le_left hc)
  have hc₂ : (b:ℝ) ≤ c := by exact_mod_cast (le_of_max_le_right hc)
  have hmc : m < 0 := by
    by_contra! hf
    have hq : R s b ≤ R s c := by rw [hb',hc'']; gcongr
    have hu := (div_lt_iff₀ hb.2.1).mp (hN.trans_le hc₁)
    linarith only [hu, hc'.2.2, mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg c)]
  obtain ⟨M,hM⟩ := exists_nat_gt (q/(-m))
  obtain ⟨z,hz,hz',hz''⟩ := h M
  have hu := (div_lt_iff₀ (neg_pos.mpr hmc)).mp
    (hM.trans_le (show (M:ℝ) ≤ z by exact_mod_cast hz))
  linarith only [hu,hz'.2.1,hz'']

theorem empty_interval (s : ℝ) (N : ℕ) :
    ∃ n > N, ∀ k : ℕ, n < k → k ≤ 4*n → ¬ Small s k := by
  by_contra! hits
  obtain ⟨a,ha,_,sa⟩ := hits (N+1) (by omega)
  obtain ⟨b,hab,hba,sb⟩ := hits a (by omega)
  obtain ⟨c,hbc,hcb,sc⟩ := hits b (by omega)
  let m := (R s c - R s b)/((c:ℝ)-b)
  let q := R s b - m*b
  have rb : R s b = m*b+q := by unfold q; ring
  have rc : R s c = m*c+q := by
    have hne : (c:ℝ)-b ≠ 0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast hbc))
    unfold q m
    field_simp
    ring
  have seq (r : ℕ) : ∃ i j k : ℕ, r ≤ k ∧ N < k ∧ i < j ∧ j < k ∧
      j ≤ 4*i ∧ k ≤ 4*j ∧ Small s i ∧ Small s j ∧ Small s k ∧
      R s j = m*j+q ∧ R s k = m*k+q := by
    induction r with
    | zero => exact ⟨a,b,c,by omega,by omega,hab,hbc,hba,hcb,sa,sb,sc,rb,rc⟩
    | succ r ih =>
      obtain ⟨i,j,k,hr,hk,hij,hjk,hji,hkj,si,sj,sk,rj,rk⟩ := ih
      obtain ⟨l,hkl,hlk,sl⟩ := hits k hk
      have hdet := four si sj sk sl hij hjk hkl hji hkj hlk
      exact ⟨j,k,l,by omega,by omega,hjk,hkl,hkj,hlk,sj,sk,sl,rk,
        extend_line hjk hdet rj rk⟩
  apply linear_impossible (s := s) (m := m) (q := q)
  intro r
  obtain ⟨_,_,k,hk,_,_,_,_,_,_,_,sk,_,rk⟩ := seq r
  exact ⟨k,hk,sk,rk⟩

theorem exact_intervals {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (N : ℕ) :
    ∃ n > N, ∀ k : ℕ, n < k → k ≤ 4*n →
      0 ≤ K^2*k+shiftQ (K^2) ∧
      (modalHeight k:ℤ) = ⌊Real.sqrt (K^2*k+shiftQ (K^2)) + (-1)⌋ := by
  obtain ⟨n,hn,h⟩ := empty_interval (K^2) N
  refine ⟨n,hn,?_⟩
  intro k hnk hkn
  have hq : 0 < shiftQ (K^2) := by linarith [(sharp_shift hk hm).1]
  refine ⟨by positivity,?_⟩
  rw [← sub_eq_add_neg]
  change (modalHeight k:ℤ) = guess (K^2) k
  by_contra hf
  exact h k hnk hkn (miss_small hk hm (by omega) hf)

end
end HeightSwitch.Runs
