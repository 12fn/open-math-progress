import DPhase
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Filter
namespace HeightSwitch.Repeat
noncomputable section
open _root_.HeightSwitch.Dilation

def letter (L : ℕ) : ℤ := first (L+2) - 2*(first (L+1):ℤ) + first L

def Recurrent : Prop :=
  ∀ N M : ℕ, ∃ d : ℕ, M ≤ d ∧ ∀ L : ℕ, 3 ≤ L → L ≤ N → letter (L+d) = letter L

lemma translate (α : ℝ) (N M : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℕ, M ≤ d ∧ ∃ a b : ℤ, ∀ L : ℕ, L ≤ N →
      let r := 2*L*(d*α-a)+((d:ℝ)^2*α-b);
      -ε < r ∧ r ≤ 0 := by
  by_cases hi : Irrational α
  · obtain ⟨d,hd,a,b,ha,hb⟩ := joint_phase hi (-ε/2) M
      (show 0 < ε/(8*(N:ℝ)+4) by positivity)
    refine ⟨d,hd,a,b,fun L hl => ?_⟩
    dsimp
    have h : (L:ℝ) ≤ N := by exact_mod_cast hl
    rw [lt_div_iff₀ (by positivity)] at ha hb
    have hc := mul_le_mul_of_nonneg_right h (abs_nonneg ((d:ℝ)*α-a))
    have hu : |2*L*(d*α-a)| < ε/4 := by
      rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*L)]
      linarith only [ha,hc,abs_nonneg ((d:ℝ)*α-a)]
    have hv : |(d:ℝ)^2*α-b- - (ε/2)| < ε/4 := by
      rw [neg_div] at hb
      linarith only [hb,mul_nonneg (Nat.cast_nonneg (α := ℝ) N)
        (abs_nonneg ((d:ℝ)^2*α-b- -(ε/2)))]
    rw [abs_lt] at hu hv
    constructor <;> linarith only [hu,hv]
  · obtain ⟨q,hq⟩ := Classical.not_not.mp hi
    let d := M*q.den
    have hd : M ≤ d := Nat.le_mul_of_pos_right _ q.den_pos
    have hh : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have heq : (d:ℝ)*α = ((M*q.num:ℤ):ℝ) := by
      rw [← hq,Rat.cast_def]
      dsimp [d]
      push_cast
      field_simp
    refine ⟨d,hd,M*q.num,d*(M*q.num),fun L _ => ?_⟩
    dsimp
    rw [pow_two,mul_assoc (d:ℝ) d α,heq,sub_self,Int.cast_mul (d:ℤ),Int.cast_natCast]
    simp [he]

lemma min_error {E : ℕ → ℝ} (h : ∀ L, 3 ≤ L → E L < 1) (N : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ L : ℕ, 3 ≤ L → L ≤ N → E L + ε ≤ 1 := by
  induction N with
  | zero => exact ⟨1,one_pos,by intros; omega⟩
  | succ n ih =>
    obtain ⟨ε,he,h'⟩ := ih
    by_cases hh : 3 ≤ n+1
    · refine ⟨min ε (1-E (n+1)),lt_min he (sub_pos.mpr (h _ hh)),?_⟩
      intro L hl hu
      rcases eq_or_lt_of_le hu with rfl|ht
      · linarith only [min_le_right ε (1-E (n+1))]
      · linarith only [min_le_left ε (1-E (n+1)),h' L hl (by omega)]
    · exact ⟨ε,he,by intros; omega⟩

lemma letters {N d : ℕ} {a b : ℤ}
    (h : ∀ L : ℕ, 3 ≤ L → L ≤ N+2 → (first (L+d):ℤ) - first L = a*L+b) :
    ∀ L : ℕ, 3 ≤ L → L ≤ N → letter (L+d) = letter L := by
  intro L hl hu
  have h₁ := h L hl (by omega)
  have h₂ := h (L+1) (by omega) (by omega)
  have h₃ := h (L+2) (by omega) (by omega)
  push_cast at h₂ h₃
  unfold letter
  rw [show L+d+1=L+1+d by omega, show L+d+2=L+2+d by omega]
  linarith only [h₁,h₂,h₃]

theorem of_formula (h : H3) : Recurrent := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  intro N M
  let E := fun L : ℕ => (first L:ℝ) - x (K^2) L
  obtain ⟨ε,he,h'⟩ := min_error (E := E) (fun _ hl => (on_law hk hm h hl).2) (N+2)
  obtain ⟨d,hd,a,b,ht⟩ := translate (1/K^2) (N+2) M he
  refine ⟨d,hd,letters (a := 2*a) (b := b) (fun L hl hu => ?_)⟩
  have h₁ := on_law hk hm h hl
  have h₂ := on_law hk hm h (show 3 ≤ L+d by omega)
  have h₃ := ht L hu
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
    constructor <;> linarith only [h₁,h₂,h₃,h₄,e]
  have g : |(first (L+d):ℤ) - first L - (2*a*L+b)| < 1 := by exact_mod_cast f
  rw [abs_lt] at g
  omega

end
end HeightSwitch.Repeat
