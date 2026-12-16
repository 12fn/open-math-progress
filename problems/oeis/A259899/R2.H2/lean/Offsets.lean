import Parity
import Farey
namespace HeightSwitch.Periods
open OMA.S_oeis_a259899 Discrete Endpoints
noncomputable section

def GoodStep (α : ℝ) (h : ℕ) (t a b : ℤ) :=
  (-1/(10:ℝ)^32 ≤ 2*((h:ℝ)+2)*t*α-a ∧
    2*((h:ℝ)+2)*t*α-a ≤ 1/(10:ℝ)^131) ∧
  (-1/(10:ℝ)^65 ≤ (t:ℝ)^2*α-b ∧
    (t:ℝ)^2*α-b ≤ -1/(10:ℝ)^130)

lemma offset_of_square {α : ℝ} {q : ℕ} {z : ℤ}
    (hl : -3/(10:ℝ)^130 < (q:ℝ)^2*α-z) (hu : (q:ℝ)^2*α-z < -1/(10:ℝ)^130)
    (h : ℕ) : ∃ t a b : ℤ, GoodStep α h t a b := by
  let y := 2*((h:ℝ)+2)*q*α
  obtain ⟨k,hk,hk',he⟩ := Real.exists_nat_abs_mul_sub_round_le y
    (show 0 < 10^32 by decide)
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₂ : (k:ℝ) ≤ 10^32 := by exact_mod_cast hk'
  have hu' := mul_le_mul_of_nonneg_left hu.le (sq_nonneg (k:ℝ))
  have hl' := mul_le_mul_of_nonneg_left hl.le (sq_nonneg (k:ℝ))
  have hk₁ := pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) h₁ 2
  have hk₂ := pow_le_pow_left₀ (by positivity) h₂ 2
  have hb : -1/(10:ℝ)^65 ≤ (k*q:ℝ)^2*α-(k:ℝ)^2*z ∧
      (k*q:ℝ)^2*α-(k:ℝ)^2*z ≤ -1/(10:ℝ)^130 := by
    constructor
    · linarith only [hl',hk₂]
    · linarith only [hu',hk₁]
  push_cast at he
  have hy : |k*y-round (k*y)| ≤ 1/(10:ℝ)^32 :=
    he.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  rw [abs_le] at hy
  rcases le_total (k*y) (round (k*y):ℝ) with h'|h'
  · refine ⟨k*q,round (k*y),(k:ℤ)^2*z,?_⟩
    unfold GoodStep
    push_cast
    refine ⟨?_,hb⟩
    unfold y at *
    constructor <;> linarith only [hy.1,h']
  · refine ⟨-((k:ℤ)*q),-round (k*y),(k:ℤ)^2*z,?_⟩
    unfold GoodStep
    push_cast
    rw [neg_sq]
    refine ⟨?_,hb⟩
    unfold y at *
    constructor <;> linarith only [hy.2,h']

lemma offset_period {α : ℝ} {m : ℕ} {p t a b : ℤ} {h : ℕ}
    (hm : 0 < m) (he : (m:ℝ)*α = p) (hg : GoodStep α h t a b) (N : ℕ) :
    ∃ n ≥ N, ∃ a' b' : ℤ, GoodStep α h n a' b' := by
  let l := N+t.natAbs
  have hl : N+t.natAbs ≤ l*m := Nat.le_mul_of_pos_right l hm
  let n := ((l:ℤ)*m+t).toNat
  have hn : N ≤ n := by unfold n; omega
  have hn' : (n:ℝ) = l*m+(t:ℝ) := by
    exact_mod_cast (show (n:ℤ) = l*m+t by unfold n; omega)
  refine ⟨n,hn,a+2*((h:ℤ)+2)*l*p,b+l*p*((l:ℤ)*m+2*t),?_⟩
  unfold GoodStep
  push_cast
  rw [hn']
  have ha : 2*((h:ℝ)+2)*(l*m+(t:ℝ))*α-(a+2*((h:ℝ)+2)*l*p) =
      2*((h:ℝ)+2)*t*α-a := by linear_combination 2*((h:ℝ)+2)*l*he
  have hb : (l*m+(t:ℝ))^2*α-(b+(l:ℝ)*p*(l*m+2*(t:ℝ))) =
      (t:ℝ)^2*α-b := by linear_combination (l:ℝ)*(l*m+2*(t:ℝ))*he
  rw [ha,hb]
  exact hg

lemma irrational_offset {α : ℝ} (hi : Irrational α) (h N : ℕ) :
    ∃ n ≥ N, ∃ a b : ℤ, GoodStep α h n a b := by
  let d : ℕ := 10^130
  have hb : 0 < 2*((h:ℝ)+2) := by positivity
  let r : ℝ := 1/10^131
  have hr : 0 < r := by unfold r; positivity
  have hy := signed_fiber hi N d (by unfold d; positivity)
  change ((0:Circle),((-(2:ℝ)/d : ℝ):Circle)) ∈ closure (locus (α:Circle) N 1 0) at hy
  obtain ⟨_,⟨t,ht,rfl⟩,hu⟩ := Metric.mem_closure_iff.mp hy (min r (r/(2*(h+2:ℝ))))
    (lt_min hr (div_pos hr hb))
  simp only [Prod.dist_eq,max_lt_iff,one_mul,add_zero] at hu
  obtain ⟨hu,hv⟩ := hu
  rw [dist_zero_left,← AddCircle.coe_nsmul,nsmul_eq_mul,AddCircle.norm_eq] at hu
  rw [dist_comm,dist_eq_norm,← AddCircle.coe_nsmul,← AddCircle.coe_sub,nsmul_eq_mul,
    Nat.cast_pow,AddCircle.norm_eq] at hv
  simp only [inv_one,one_mul,mul_one,d,Nat.cast_pow,Nat.cast_ofNat] at hu hv
  have hlin := (lt_div_iff₀ hb).mp (lt_min_iff.mp hu).2
  rw [← abs_of_pos hb,← abs_mul,abs_lt] at hlin
  have hs := abs_lt.mp (lt_min_iff.mp hv).1
  refine ⟨t,ht,2*((h:ℤ)+2)*round (t*α),round ((t:ℝ)^2*α- -2/10^130),?_⟩
  unfold GoodStep
  unfold r at hlin hs
  push_cast
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [hlin.1,hlin.2,hs.1,hs.2]

lemma find_offset {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h N : ℕ) : ∃ n ≥ N, ∃ a b : ℤ, GoodStep (K^2)⁻¹ h n a b := by
  by_cases hi : Irrational (K^2)⁻¹
  · exact irrational_offset hi h N
  obtain ⟨r,hr⟩ := Classical.not_not.mp hi
  have he : (r.den:ℝ)*(K^2)⁻¹ = r.num := by
    rw [← hr,Rat.cast_def,mul_comm,div_mul_cancel₀ _ (by exact_mod_cast r.den_pos.ne')]
  obtain ⟨q,z,hl,hu⟩ := Weyl.short_arc hk hm he r.den_pos
  obtain ⟨t,a,b,hg⟩ := offset_of_square hl hu h
  exact offset_period r.den_pos he hg N

lemma offset_shift {α : ℝ} {t h j : ℕ} {a b : ℤ}
    (hs : GoodStep α h t a b) (hj : 1 ≤ j) (hu : j ≤ 10^30) :
    -1/2 ≤ 2*((h:ℝ)+2)*(j*(2*t:ℝ))*α+(j*(2*t:ℝ))^2*α-2*(j*(a:ℝ)+2*j^2*b)
    ∧ 2*((h:ℝ)+2)*(j*(2*t:ℝ))*α+(j*(2*t:ℝ))^2*α-2*(j*(a:ℝ)+2*j^2*b)
      ≤ -1/(10:ℝ)^130 := by
  have h₁ : (1:ℝ) ≤ j := by exact_mod_cast hj
  have h₂ : (j:ℝ) ≤ 10^30 := by exact_mod_cast hu
  have h₃ : (j:ℝ) ≤ (j:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) j
  have h₄ := pow_le_pow_left₀ (by positivity) h₂ 2
  unfold GoodStep at hs
  push_cast at hs
  constructor
  · linarith only [h₂,h₄,mul_le_mul_of_nonneg_left hs.1.1 (Nat.cast_nonneg j),
      mul_le_mul_of_nonneg_left hs.2.1 (sq_nonneg (j:ℝ))]
  · linarith only [h₁,h₃,mul_le_mul_of_nonneg_left hs.1.2 (Nat.cast_nonneg j),
      mul_le_mul_of_nonneg_left hs.2.2 (sq_nonneg (j:ℝ))]

variable {K : ℝ} {h n : ℕ}

section
open Extend
attribute [local instance] Big.config Big.quality

lemma fine_gap (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 1000 ≤ h) (hc : Cross h n) :
    x (K^2) h ≤ (n:ℝ)+1+1/10^990 := by
  by_cases hl : (h+2)^2 < Fast.limit 1921
  · have hf := Fast.known_prefix Big.valid 1921 hk hm (by omega : 1 ≤ h) hl
      (show h < n+1 by have := hc.1; omega)
      ((sign_exact (n+1) h (by omega) (by have := hc.1; omega)).mp hc.2.2)
    exact ((upper_iff hk h n).mpr hf).trans (le_add_of_nonneg_right (by positivity))
  have he : 4*10^1000 ≤ (h+2)^2 := Fast.covered.le.trans (le_of_not_gt hl)
  have hx : 4*(10:ℝ)^1000 ≤ X h := by unfold X; exact_mod_cast he
  have hy : 0.18 < 1/(10:ℝ)^990 * (4*10^1000) := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
    have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 990 ≤ 1000)
    rw [one_mul]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by norm_num : (0.18:ℝ) < 4) (by positivity)) (mul_le_mul_of_nonneg_left hp (by norm_num))
  have hz := hy.trans_le (mul_le_mul_of_nonneg_left hx (by positivity))
  have hu := le_of_mul_le_mul_right ((upper_gap hk hm hh hc).trans hz.le) (Xpos _)
  exact sub_le_iff_le_add'.mp hu
end

end
end HeightSwitch.Periods
