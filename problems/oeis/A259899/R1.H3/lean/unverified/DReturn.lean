import DWord
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Filter
namespace HeightSwitch.Repeat
noncomputable section
open _root_.HeightSwitch.Dilation

def diff (s : ℝ) (L : ℕ) := (first L:ℝ)-x s L

lemma affine {N d : ℕ} (s : ℝ)
    (h : ∀ L : ℕ, 3 ≤ L → L ≤ N → letter (L+d) = letter L) :
    ∃ a b : ℝ, ∀ L : ℕ, 3 ≤ L → L ≤ N → diff s (L+d) - diff s L = L*a+b := by
  let D := fun L => diff s (L+d) - diff s L
  let a := D 4 - D 3
  have h₁ (L : ℕ) (hl : 3 ≤ L) (hu : L ≤ N) : D (L+1)-D L = a := by
    induction L, hl using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      specialize ih (by omega)
      have h' := congrArg (fun z : ℤ => (z:ℝ)) (h n hn (by omega))
      unfold letter at h'
      push_cast at h'
      rw [show n+d+1=n+1+d by omega,show n+d+2=n+1+1+d by omega] at h'
      rw [← ih]
      unfold D diff x
      push_cast
      simp only [div_eq_mul_inv]
      rw [show n+2=n+1+1 by omega] at h'
      linarith only [h']
  refine ⟨a,D 3 - 3*a,?_⟩
  intro L hl hu
  change D L = _
  induction L, hl using Nat.le_induction with
  | base => push_cast; ring
  | succ n hn ih =>
    push_cast
    linarith only [ih (by omega),h₁ n hn (by omega)]

lemma near_top {E : ℕ → ℝ} (h : ∀ L, 3 ≤ L → E L < 1) {ε : ℝ} (he : 0 < ε) :
    ∃ J : ℕ, 3 ≤ J ∧ ∀ L, 3 ≤ L → E L < E J + ε := by
  let S := E '' Set.Ici (3:ℕ)
  have hb : BddAbove S := ⟨1, by rintro _ ⟨L,hl,rfl⟩; exact (h L hl).le⟩
  have hn : S.Nonempty := ⟨_,3,by simp,rfl⟩
  obtain ⟨_,⟨J,hJ,rfl⟩,hu⟩ := exists_lt_of_lt_csSup hn (sub_lt_self (sSup S) he)
  refine ⟨J,hJ,fun L hl => ?_⟩
  exact lt_of_le_of_lt (le_csSup hb (show E L ∈ S from ⟨L,hl,rfl⟩)) (by linarith)

lemma flat {N i j : ℕ} {a b ε : ℝ} (he : 0 < ε) (hn : 4*((i:ℝ)+j) < (N-3:ℝ)*ε)
    (h : ∀ L : ℕ, 3 ≤ L → L ≤ N → |L*a+b| ≤ 2) :
    |(i*a+b)-(j*a+b)| < ε := by
  have hp : 0 < (N:ℝ)-3 := pos_of_mul_pos_left (lt_of_le_of_lt (by positivity) hn) he.le
  have hg : (3:ℝ) < N := by linarith
  have hN : 3 < N := by exact_mod_cast hg
  have ha : ((N:ℝ)-3)*|a| ≤ 4 := by
    have h₁ := abs_le.mp (h 3 le_rfl hN.le)
    have h₂ := abs_le.mp (h N hN.le le_rfl)
    push_cast at h₁
    rw [← abs_of_pos hp,← abs_mul,abs_le]
    constructor <;> linarith only [h₁,h₂]
  rw [show (i*a+b)-(j*a+b) = ((i:ℝ)-j)*a by ring,abs_mul]
  refine lt_of_mul_lt_mul_left (a := ((N:ℝ)-3)) ?_ hp.le
  have h₁ : |(i:ℝ)-j| ≤ (i:ℝ)+j := by
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) j]
  linarith only [hn,mul_le_mul_of_nonneg_right ha (abs_nonneg ((i:ℝ)-j)),h₁]

theorem of_recurrent (h : Recurrent) : H3 := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  rw [h3_first hk hm]
  intro i hi
  by_contra! hbad
  let E := diff (K^2)
  have hb (L : ℕ) (hl : 3 ≤ L) : -1 ≤ E L ∧ E L < 1 := by
    unfold E diff
    constructor <;> linarith only [first_bounds hk hm hl]
  let ε := -(E i)/5
  have he : 0 < ε := by unfold ε E diff; linarith
  obtain ⟨j,hj,hs⟩ := near_top (E := E) (fun l hl => (hb l hl).2) he
  obtain ⟨n,hn⟩ := exists_nat_gt (4*((i:ℝ)+j)/ε+3)
  let N := n+i+j
  have hN : 4*((i:ℝ)+j) < (N-3:ℝ)*ε := by
    rw [← div_lt_iff₀ he]
    unfold N
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨M,hM⟩ := eventually_atTop.mp (asymptotic_lower hk hm he)
  obtain ⟨d,hd,hp⟩ := h N M
  obtain ⟨a,b,ha⟩ := affine (K^2) hp
  have hf := flat he hN (a := a) (b := b) (fun L hl hu => by
    rw [← ha L hl hu,abs_le]
    change -2 ≤ E (L+d) - E L ∧ E (L+d) - E L ≤ 2
    constructor <;> linarith only [hb L hl,hb (L+d) (by omega)])
  rw [← ha i hi (by unfold N; omega),← ha j hj (by unfold N; omega),abs_lt] at hf
  have hl : -ε ≤ E (i+d) := by
    unfold E diff
    linarith only [hM (i+d) (by omega)]
  change _ ∧ E (i+d) - E i - (E (j+d) - E j) < ε at hf
  have heq : E i = -5*ε := by unfold ε; ring
  linarith only [heq,hl,hf.2,he,hs (j+d) (by omega)]

theorem recurrence_criterion : H3 ↔ Recurrent := ⟨of_formula,of_recurrent⟩

def Twice : Prop :=
  ∀ N : ℕ, ∃ d : ℕ, 0 < d ∧ ∀ L : ℕ, 3 ≤ L → L ≤ N → letter (L+d) = letter L

theorem twice_criterion : H3 ↔ Twice := by
  refine ⟨fun h N => of_formula h N 1,fun ht => of_recurrent ?_⟩
  intro N M
  induction M with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | succ M ih =>
    obtain ⟨d,hd,hp⟩ := ih
    obtain ⟨e,he,hq⟩ := ht (N+d)
    refine ⟨d+e,by omega,?_⟩
    intro L hl hu
    rw [← add_assoc, hq (L+d) (by omega) (by omega),hp L hl hu]

end
end HeightSwitch.Repeat
