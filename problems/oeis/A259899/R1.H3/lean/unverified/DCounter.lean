import DBoxes
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Finset Real Filter Topology
namespace HeightSwitch.RationalTest
open Threshold

def cutQ (i : ℤ) := ((Threshold.digits:ℚ)+i)/(10:ℚ)^160

def forbidden (h n : ℕ) (l u r v : ℚ) (a b k : ℕ) : Prop :=
  let X := ((h:ℚ)+2)^2
  let Y := X*(X-l*n-r)
  18*10^2047 < h+2 ∧ h < n ∧ n ≤ (h+2)^2 ∧
    Test l u r v a b k ∧ u*n+v < X ∧ Y < l*cutQ 2 ∧
    (Y < l*cutQ (-2) ∨ signTest n h < 0)

instance (h n : ℕ) (l u r v : ℚ) (a b k : ℕ) :
    Decidable (forbidden h n l u r v a b k) := by
  unfold forbidden
  infer_instance

noncomputable section

lemma cutQ_real (i : ℤ) : (cutQ i:ℝ) = cutoff i := by
  unfold cutQ cutoff
  push_cast
  rfl

lemma from_residual {K : ℝ} (hk : 0 < K) 
    {h n : ℕ} 
    (h₀ : K^2*n+shiftQ (K^2) < ((h:ℝ)+2)^2)
    (h₁ : ((h:ℝ)+2)^2 * residual (K^2) n h < K^2*cutoff 2) :
    n = previous (K^2) h := by
  have hs := sq_pos_of_pos hk
  have he : residual (K^2) n h < K^2 := by
    have h2 : cutoff 2 < ((h:ℝ)+2)^2 := by nlinarith only [sq_nonneg (h:ℝ),edge_bounds.1,Nat.cast_nonneg (α := ℝ) h]
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ ((h:ℝ)+2)^2 by positivity)
    linarith only [h₁,mul_lt_mul_of_pos_left h2 hs]
  have hl : ¬ boundary (K^2) (shiftQ (K^2)) h ≤ n := by
    rw [boundary_le hs]; exact h₀.not_ge
  have hu : boundary (K^2) (shiftQ (K^2)) h ≤ n+1 := by
    rw [boundary_le hs,Nat.cast_succ]
    unfold residual at he
    linarith
  unfold previous
  omega

lemma grid_cross {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h n : ℕ} (hh : 2 ≤ h) (hn : n = previous (K^2) h) (c : ℝ) :
    ((h:ℝ)+2)^2 * residual (K^2) n h < K^2*c ↔ grid (K^2) h < c := by
  rw [hn,(grid_facts hk hm h hh).2.2.2.1,grid,mul_left_comm,mul_lt_mul_iff_right₀ (sq_pos_of_pos hk)]

lemma transfer_upper {K l r t : ℝ} 
    (hl : l ≤ K^2) (hr : r ≤ shiftQ (K^2)) (ht : 0 ≤ t)
    {h n : ℕ} (hu : ((h:ℝ)+2)^2*(((h:ℝ)+2)^2-l*n-r) < l*t) :
    ((h:ℝ)+2)^2 * residual (K^2) n h < K^2*t := by
  have he : residual (K^2) n h ≤ ((h:ℝ)+2)^2-l*n-r := by
    unfold residual
    linarith only [hr,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) n)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (sq_nonneg _))
    (hu.trans_le (mul_le_mul_of_nonneg_right hl ht))

lemma excludes {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h n : ℕ} {l u r v : ℚ} {a b k : ℕ} (hf : forbidden h n l u r v a b k) : ¬ H3 := by
  intro ht
  obtain ⟨hh,hn,_,hb,h₁,h₂,h₃⟩ := hf
  obtain ⟨hl,hu,hr,hv⟩ := ((cast_test ..).mp hb).correct hk hm
  have h₀ : K^2*n+shiftQ (K^2) < ((h:ℝ)+2)^2 := by
    apply lt_trans (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right hu.le
      (Nat.cast_nonneg (α := ℝ) n)) hv)
    exact_mod_cast h₁
  have hle (i : ℤ) (hi : 0 ≤ cutoff i)
      (he : ((h:ℚ)+2)^2*(((h:ℚ)+2)^2-l*n-r) < l*cutQ i) :
      ((h:ℝ)+2)^2 * residual (K^2) n h < K^2*cutoff i := by
    apply transfer_upper hl.le hr.le hi
    rw [← cutQ_real]
    exact_mod_cast he
  have hp := Envelope.slope_bounds.1
  have hi := hle 2 (by linarith only [hp,width_cutoff]) h₂
  have he := from_residual hk h₀ hi
  have h2 : 2 ≤ h := by omega
  obtain ⟨hl',hu'⟩ := (Wide.integer_test hk hm).mp ht h hh
  rcases h₃ with hd|hd
  · exact hl'.not_ge ((grid_cross hk hm h2 he _).mp (hle (-2) hp.le hd)).le
  · have ha := hu' ((grid_cross hk hm h2 he _).mp hi)
    unfold lateTest at ha
    rw [← he] at ha
    exact hd.not_ge ha

lemma perturb {s q t N X : ℝ} (h₀ : s*N+q < X) (h₁ : X*(X-s*N-q)<s*t) :
    ∃ ε : ℝ, 0 < ε ∧ (s+ε)*N+(q+ε) < X ∧ X*(X-(s-ε)*N-(q-ε)) < (s-ε)*t := by
  have ha : Continuous (fun e : ℝ => (s+e)*N+(q+e)) := by fun_prop
  have hb : Continuous (fun e : ℝ => X*(X-(s-e)*N-(q-e))-(s-e)*t) := by fun_prop
  have ht : ∀ᶠ e : ℝ in 𝓝 0, (s+e)*N+(q+e) < X ∧ X*(X-(s-e)*N-(q-e)) < (s-e)*t := by
    have h := (ha.tendsto 0).eventually (gt_mem_nhds (show (s+0)*N+(q+0) < X by simpa))
    have h' := (hb.tendsto 0).eventually (gt_mem_nhds
      (show X*(X-(s-0)*N-(q-0))-(s-0)*t < 0 by simpa using sub_neg.mpr h₁))
    filter_upwards [h,h'] with e he he'
    exact ⟨he,sub_neg.mp he'⟩
  have hpos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨ε,hε,hw⟩ := (hpos.and (ht.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨ε,hε,hw⟩

lemma rational_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h n : ℕ} {i : ℤ} (hi : 0 ≤ cutoff i)
    (h₀ : K^2*n+shiftQ (K^2) < ((h:ℝ)+2)^2)
    (h₁ : ((h:ℝ)+2)^2 * residual (K^2) n h < K^2*cutoff i) :
    ∃ l u r v : ℚ, ∃ a b k : ℕ, Test l u r v a b k ∧
      u*n+v < ((h:ℚ)+2)^2 ∧
      ((h:ℚ)+2)^2*(((h:ℚ)+2)^2-l*n-r) < l*cutQ i := by
  obtain ⟨ε,he,hlo,hup⟩ := perturb h₀ h₁
  obtain ⟨l,u,r,v,a,b,k,hb,hl,hu,hr,hv⟩ := arbitrary_precision hk hm he
  refine ⟨l,u,r,v,a,b,k,hb,?_,?_⟩
  · have ht : (u:ℝ)*n+v < ((h:ℝ)+2)^2 :=
      (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg _)) hv).trans hlo
    exact_mod_cast ht
  · have hL : ((h:ℝ)+2)^2-l*n-r ≤ ((h:ℝ)+2)^2-(K^2-ε)*n-(shiftQ (K^2)-ε) := by
      linarith only [hr,mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg (α := ℝ) n)]
    have ht := (mul_le_mul_of_nonneg_left hL (sq_nonneg ((h:ℝ)+2))).trans_lt
      (hup.trans_le (mul_le_mul_of_nonneg_right hl.le hi))
    rw [← cutQ_real] at ht
    exact_mod_cast ht

def NoCounter : Prop :=
  ∀ (h n : ℕ) (l u r v : ℚ) (a b k : ℕ), ¬ forbidden h n l u r v a b k

set_option exponentiation.threshold 2100 in
lemma height_min {h : ℕ} (hh : 18*10^2047 < h+2) : 18*10^99 < h+2 :=
  lt_of_le_of_lt (Nat.mul_le_mul_left 18 (Nat.pow_le_pow_right (by decide) (by decide))) hh

lemma enough {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hc : NoCounter) {h : ℕ} (hh : 18*10^2047 < h+2) : lateTest (K^2) h := by
  have h99 := height_min hh
  have h100 : 100 < h := by omega
  have h2 : 2 ≤ h := by omega
  by_contra ht
  have hg : grid (K^2) h < cutoff 2 :=
    lt_of_not_ge (mt (sharp_late hk hm h99 tight_cert).2 ht)
  let n := previous (K^2) h
  have hn : h < n := (before_boundary hk hm h100).1
  obtain ⟨_,hp,_,hr,_⟩ := grid_facts hk hm h h2
  have hy : 0 < residual (K^2) n h := hr.symm ▸ mul_pos (sq_pos_of_pos hk) hp
  have h₀ : K^2*n+shiftQ (K^2) < ((h:ℝ)+2)^2 := by
    unfold residual at hy
    linarith only [hy]
  have h₁ := (grid_cross hk hm h2 (show n = previous (K^2) h from rfl) _).mpr hg
  have hd : 0 ≤ cutoff 2 := by linarith only [Envelope.slope_bounds.1,width_cutoff]
  obtain ⟨l,u,r,v,a,b,k,hb,hu,hl⟩ := rational_bounds hk hm hd h₀ h₁
  have hn' : n ≤ (h+2)^2 := by
    have hn'' : (n:ℝ) ≤ ((h:ℝ)+2)^2 := by
      have he := mul_le_mul_of_nonneg_right (scale_bounds hk hm).1 (Nat.cast_nonneg (α := ℝ) n)
      linarith only [he,h₀,(shift_range hk hm).1,Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast hn''
  exact hc h n l u r v a b k ⟨hh,hn,hn',hb,hu,hl,.inr (lt_of_not_ge ht)⟩

theorem exact_certificate : H3 ↔ NoCounter := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  constructor
  · intro ht _ _ _ _ _ _ _ _ _ hf
    exact excludes hk hm hf ht
  · intro hc
    apply (Wide.integer_test hk hm).mpr
    intro h hh
    have hw := enough hk hm hc hh
    exact ⟨(sharp_late hk hm (height_min hh) tight_cert).1 hw,fun _ => hw⟩

end
end HeightSwitch.RationalTest
