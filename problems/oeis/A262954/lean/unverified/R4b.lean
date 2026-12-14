import R4a
open OMA.S_oeis_a262954
namespace A262954

namespace MainWeight
open Finset Sift Bilinear Straight
open scoped Classical
noncomputable section
variable {p n a d k K j i H Z X Y m b L R : ℕ}

def margin (K : ℕ) := (1/(4*(K:ℝ)))^(2*K)/2

def panels (K : ℕ) := ⌈(4:ℝ)*2^K/margin K⌉₊

def Fine (K Z : ℕ) := 1 < Z ∧ 1 ≤ Real.log Z ∧
  4*budget K*(4*K)^(2*K) ≤ Real.log Z ∧ lossFactor Z K ≤ 1/2 ∧
  lossFactor Z K * (2*Real.exp (4*(K+7))) ≤ margin K ∧ panels K ≤ Z

theorem margin_pos (hk : 0 < K) : 0 < margin K := by unfold margin; positivity

theorem panels_bound (hk : 0 < K) :
    4*(2:ℝ)^K ≤ panels K * margin K :=
  (div_le_iff₀ (margin_pos hk)).mp (Nat.le_ceil _)

theorem panels_pos (hk : 0 < K) : 0 < panels K := by
  by_contra! hu
  have he := panels_bound hk
  rw [Nat.eq_zero_of_le_zero hu,Nat.cast_zero,zero_mul] at he
  exact (by positivity : 0 < 4*(2:ℝ)^K).not_ge he

theorem fine_eventually (hk : 0 < K) : ∃ B, ∀ Z ≥ B, Fine K Z := by
  have hz : Filter.Tendsto (fun Z : ℕ => (Z:ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have ht := Real.tendsto_log_atTop.comp hz
  apply Filter.eventually_atTop.mp
  filter_upwards [Filter.eventually_ge_atTop 2,ht.eventually (Filter.eventually_ge_atTop (1:ℝ)),
    ht.eventually (Filter.eventually_ge_atTop (4*budget K*(4*K)^(2*K))),
    hz.eventually (Filter.eventually_ge_atTop (8*K*(K+1:ℝ))),
    hz.eventually (Filter.eventually_ge_atTop
      (4*K*(K+1:ℝ)*(2*Real.exp (4*(K+7)))/margin K)),
    Filter.eventually_ge_atTop (panels K)] with Z h₁ h₂ h₃ h₄ h₅ h₆
  refine ⟨h₁,h₂,h₃,?_,?_,h₆⟩
  · rw [lossFactor,div_le_iff₀ (by positivity)]
    linarith only [h₄]
  · rw [lossFactor,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (margin K)]
    exact (div_le_iff₀ (margin_pos hk)).mp h₅

theorem expected_lower (hk : 0 < K) (hf : Fine K Z) (hx : 0 < X)
    (hy : X ≤ Z^K) (hn : 8*n+1 ≤ Z^K) : margin K ≤ expected n Z X := by
  obtain ⟨hz,hl,hb,he,hm,_⟩ := hf
  have ht : Real.log X ≤ (K:ℝ)*Real.log Z := by
    have hh := Real.log_le_log (by exact_mod_cast hx : (0:ℝ) < X)
      (by exact_mod_cast hy : (X:ℝ) ≤ ↑(Z^K))
    rwa [Nat.cast_pow,Real.log_pow] at hh
  have hp := positive (by omega : 0 < Z) hl hx (by exact_mod_cast hk : (1:ℝ) ≤ K)
    (gauss_valid hz X n) ht (2*K) (by push_cast; linarith) hb
  have hv := (abs_le.mp ((expected_error hz hl hy hx hn he).trans hm)).1
  unfold margin at *
  linarith only [hp,hv]


open Bands (leftEnd rightEnd)
def root (n : ℕ) := (8*n+1).sqrt
def average (n L : ℕ) (f : ℕ → ℝ) :=
  (∑ k ∈ range L, (f (leftEnd (root n) L k) + f (rightEnd (8*n+1) (root n) L k)))/(2*L)

def panelWeight (n L d : ℕ) := average n L (fun Y => if d ≤ Y then 1 else 0)
def center (n Z L : ℕ) := average n L (expected n Z)
def actual (n L b : ℕ) := average n L (fun Y => near Y b)

theorem ends (hn : 2 ≤ n) (hk : k < L) :
    1 ≤ leftEnd (root n) L k ∧ leftEnd (root n) L k ≤ 4*root n ∧
    1 ≤ rightEnd (8*n+1) (root n) L k ∧
    rightEnd (8*n+1) (root n) L k ≤ 4*root n := by
  have hr : 2 ≤ root n := Nat.le_sqrt.mpr (by omega)
  exact Bands.endpoints hr (by rw [sq]; exact Nat.sqrt_le _) (Nat.lt_succ_sqrt' _) hr hk

theorem root_bound (hn : 2 ≤ n) : 4*root n ≤ 8*n+1 := by
  have ht : 4 ≤ root n := Nat.le_sqrt.mpr (by omega)
  exact (Nat.mul_le_mul_right _ ht).trans (Nat.sqrt_le _)

theorem average_ge {c : ℝ} {f : ℕ → ℝ} (hn : 2 ≤ n) (hl : 0 < L)
    (h : ∀ Y, 0 < Y → Y ≤ 4*root n → c ≤ f Y) :
    c ≤ average n L f := by
  rw [average,le_div_iff₀ (by positivity)]
  apply le_trans (b:=(∑ _k ∈ range L, (c+c)))
  · rw [sum_const,card_range,nsmul_eq_mul]
    exact le_of_eq (by ring)
  refine sum_le_sum fun k hk => ?_
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ends hn (mem_range.mp hk)
  exact add_le_add (h _ h₁ h₂) (h _ h₃ h₄)

theorem center_ge (hk : 0 < K) (hf : Fine K Z) (hn : 2 ≤ n)
    (hy : 8*n+1 ≤ Z^K) (hl : 0 < L) : margin K ≤ center n Z L :=
  average_ge hn hl fun _ h h' => expected_lower hk hf h (h'.trans ((root_bound hn).trans hy)) hy

theorem panelWeight_nn (n L d : ℕ) : 0 ≤ panelWeight n L d := by
  simp only [panelWeight,average]
  exact div_nonneg (sum_nonneg fun _ _ => add_nonneg (by split <;> norm_num)
    (by split <;> norm_num)) (by positivity)

theorem panelWeight_le (n L d : ℕ) : panelWeight n L d ≤ 1 := by
  by_cases hl : L=0
  · simp [panelWeight,average,hl]
  rw [panelWeight,average,div_le_iff₀ (by positivity)]
  apply le_trans (b:=∑ _k ∈ range L, ((1:ℝ)+1))
  · exact sum_le_sum fun _ _ => add_le_add (by split <;> norm_num) (by split <;> norm_num)
  simp only [sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

end
end MainWeight


end A262954
