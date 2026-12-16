import Offsets
namespace HeightSwitch.Periods
open OMA.S_oeis_a259899 Discrete Endpoints
noncomputable section
variable {K : ℝ} {h n : ℕ}

lemma strict_lower (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 1000 ≤ h) (hc : Cross h n) : (n:ℝ) < x (K^2) h := by
  obtain ⟨δ,hδ,he⟩ := buffer hk hm h
  exact lt_of_lt_of_le (lt_add_of_pos_right _ hδ) (he h n (by omega) le_rfl hc)

lemma lock_parity (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {δ : ℝ} (hd : 0 < δ) (n : ℕ) :
    ∃ N : ℕ, ∀ l m : ℕ, 1000 ≤ l → N ≤ l → Cross l m →
      ∀ z : ℤ, δ ≤ x (K^2) l - n - 2*z → x (K^2) l - n - 2*z ≤ 1 →
        (m:ℤ) = n + 2*z := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  refine ⟨N,?_⟩
  intro l m hl hn hc z hu hv
  have hx : (N:ℝ) ≤ X l := by
    have ht : (N:ℝ) ≤ l := by exact_mod_cast hn
    unfold X
    nlinarith
  have hδ := (div_lt_iff₀ hd).mp (hN.trans_le hx)
  have hp : x (K^2) l-((m:ℝ)+1) < δ := by
    apply lt_of_mul_lt_mul_right _ (Xpos l).le
    linarith only [hδ,upper_gap hk hm hl hc]
  have h₁ : (m:ℤ) < (n:ℤ)+2*z+1 := by
    have he : (m:ℝ) < (n:ℝ)+2*z+1 := by linarith only [strict_lower hk hm hl hc,hv]
    exact_mod_cast he
  have h₂ : (n:ℤ)+2*z < (m:ℤ)+1 := by
    have he : (n:ℝ)+2*z < (m:ℝ)+1 := by linarith only [hu,hp]
    exact_mod_cast he
  omega

def Pattern (h n B : ℕ) : Prop :=
  ∀ L : ℕ, ∃ t ≥ L, ∃ a b : ℤ, ∀ j m : ℕ, j ≤ B → Cross (h+j*t) m →
    (m:ℤ) = n + 2*((j:ℤ)*a+(j:ℤ)^2*b)

lemma same_cross (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 1000 ≤ h) {m : ℕ} (hc : Cross h n) (hc' : Cross h m) : m = n := by
  have ha := cross_region hk hm (by omega) hc
  have hb := cross_region hk hm (by omega) hc'
  have he : n+1 ≠ m := by
    intro he
    exact hc'.2.1.not_gt (he ▸ hc.2.2)
  have hf : m+1 ≠ n := by
    intro hf
    exact hc.2.1.not_gt (hf ▸ hc'.2.2)
  unfold SwitchRow at *
  omega

lemma pattern_of_shift (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 1000 ≤ h) (hc : Cross h n) {δ : ℝ} (hd : 0 < δ) {B : ℕ}
    (hs : ∀ N : ℕ, ∃ t ≥ N, ∃ a b : ℤ, ∀ j : ℕ, 1 ≤ j → j ≤ B →
      δ ≤ x (K^2) (h+j*t) - n - 2*(j*(a:ℝ)+(j:ℝ)^2*b) ∧
      x (K^2) (h+j*t) - n - 2*(j*(a:ℝ)+(j:ℝ)^2*b) ≤ 1) :
    Pattern h n B := by
  obtain ⟨N,hN⟩ := lock_parity hk hm hd n
  intro L
  obtain ⟨t,ht,a,b,hf⟩ := hs (N+L)
  refine ⟨t,by omega,a,b,?_⟩
  intro j m hj hc'
  by_cases hz : j = 0
  · subst j
    simp only [zero_mul,add_zero] at hc'
    simp [same_cross hk hm hh hc hc']
  have ht' : t ≤ j*t := Nat.le_mul_of_pos_left _ (by omega)
  apply hN (h+j*t) m (by omega) (by omega) hc'
  · push_cast
    exact (hf j (by omega) hj).1
  · push_cast
    exact (hf j (by omega) hj).2

lemma pattern_of_correct (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 1000 ≤ h) (hc : Cross h n) (hu : x (K^2) h ≤ (n:ℝ)+1) (B : ℕ) :
    Pattern h n B := by
  let δ := (x (K^2) h-n)/2
  have hd : 0 < δ := half_pos (sub_pos.mpr (strict_lower hk hm hh hc))
  apply pattern_of_shift hk hm hh hc hd
  intro N
  let H := h+2*B
  obtain ⟨t,ht,a,b,hlo,hhi⟩ := simultaneous (K^2)⁻¹ N
    (show 0 < δ/(2*((H:ℝ)+1)^2) by positivity) (show 1 ≤ 2*((H:ℝ)+2) by linarith)
  refine ⟨2*t,by omega,2*((h:ℤ)+2)*a,2*b,?_⟩
  intro j _ hj
  have ha := drift_bounds hd (show h ≤ H by unfold H; omega)
    (show 2*j ≤ H by unfold H; omega) hlo hhi
  rw [← drift_eq,show 2*j*t = j*(2*t) by ring] at ha
  unfold step at ha
  unfold δ at ha ⊢
  push_cast at ha ⊢
  constructor <;> linarith only [hu,ha.1,ha.2]

theorem long_patterns (h n : ℕ) (hh : 1000 ≤ h) (hc : Cross h n) :
    Pattern h n (10^30) := by
  obtain ⟨K,⟨hk,hm⟩,_⟩ := scale_unique
  rcases le_or_gt (x (K^2) h) ((n:ℝ)+1) with hu|he
  · exact pattern_of_correct hk hm hh hc hu _
  apply pattern_of_shift hk hm hh hc (show (0:ℝ) < 1/2 by norm_num)
  intro N
  obtain ⟨t,ht,a,b,hs⟩ := find_offset hk hm h N
  refine ⟨2*t,by omega,a,2*b,?_⟩
  intro j hj hu
  have ha := offset_shift hs hj hu
  have hx : x (K^2) (h+j*(2*t)) = x (K^2) h +
      2*((h:ℝ)+2)*(j*(2*t:ℝ))*(K^2)⁻¹+(j*(2*t:ℝ))^2*(K^2)⁻¹ := by
    unfold x X
    push_cast
    simp only [div_eq_mul_inv]
    ring
  have hf : x (K^2) h ≤ (n:ℝ)+1+1/10^130 :=
    (fine_gap hk hm hh hc).trans (add_le_add le_rfl
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide))))
  rw [hx]
  push_cast
  constructor <;> linarith only [he,hf,ha.1,ha.2]

theorem long_parity (h n : ℕ) (hh : 1000 ≤ h) (hc : Cross h n) (N : ℕ) :
    ∃ t ≥ N, ∀ j m : ℕ, j ≤ 10^30 → Cross (h+j*t) m → m%2 = n%2 := by
  obtain ⟨t,ht,a,b,he⟩ := long_patterns h n hh hc N
  refine ⟨t,ht,?_⟩
  intro j m hj hm
  have := he j m hj hm
  omega

end
end HeightSwitch.Periods
