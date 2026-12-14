import DSqueeze
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Filter
namespace HeightSwitch.Repeat
noncomputable section
open _root_.HeightSwitch.Dilation

def RepeatsThrough (N : ℕ) : Prop := ∀ M : ℕ, ∃ d : ℕ, M ≤ d ∧
    ∀ L : ℕ, 3 ≤ L → L ≤ N → letter (L+d) = letter L

lemma local_recurrence {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {N : ℕ} (h : ∀ L : ℕ, 3 ≤ L → L ≤ N+2 → x (K^2) L ≤ first L) :
    RepeatsThrough N := by
  intro M
  let E := fun L : ℕ => (first L:ℝ) - x (K^2) L
  have ht (L : ℕ) (hl : 3 ≤ L) : E L < 1 := by
    unfold E
    linarith only [(first_bounds hk hm hl).2]
  obtain ⟨ε,he,h'⟩ := min_error ht (N+2)
  obtain ⟨m,hm'⟩ := eventually_atTop.mp (asymptotic_lower hk hm (half_pos he))
  obtain ⟨d,hd,a,b,hg⟩ := translate (1/K^2) (N+2) (m+M) (half_pos he)
  refine ⟨d,by omega,letters (a := 2*a) (b := b) (fun L hl hu => ?_)⟩
  have h₁ := h L hl hu
  have h₂ := hm' (L+d) (by omega)
  have h₃ := hg L hu
  dsimp at h₃
  have h₄ := h' L hl hu
  unfold E at h₄
  have e : x (K^2) (L+d) - x (K^2) L - (2*a*L+(b:ℝ)) =
      2*L*(d*(1/K^2)-a)+((d:ℝ)^2*(1/K^2)-b) := by
    unfold x
    push_cast
    ring
  have f : |(first (L+d):ℝ) - first L - (2*a*L+(b:ℝ))| < 1 := by
    rw [abs_lt]
    constructor <;> linarith only [h₁,h₂,h₃,h₄,e,(first_bounds hk hm (by omega : 3 ≤ L+d)).2]
  have g : |(first (L+d):ℤ) - first L - (2*a*L+b)| < 1 := by exact_mod_cast f
  rw [abs_lt] at g
  omega

theorem prefix_recurs {N : ℕ} (hN : N+2 < Wide.Lattice.limit) : RepeatsThrough N := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  apply local_recurrence hk hm
  intro L hl hu
  obtain ⟨ht,hw⟩ := first_spec hl
  rw [← Nat.ceil_le,← as_ceil _ hl]
  exact Wide.Lattice.known_prefix hk hm (by omega : 1 ≤ L-2) (by omega) ht hw

end
end HeightSwitch.Repeat
