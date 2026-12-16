import salvage

namespace OMA.R_oeis_a259899_R1_H3_R1

open OMA.S_oeis_a259899

/- For L ≥ 3, B L is the first row in which height L−1 strictly
   beats height L−2. A tie therefore stays on the lower side. -/

/-- The spectral comparison changes sign just once, at the first
strict victory in the integer counts. -/
def H1 : Prop :=
  let B (L : ℕ) := sInf {n : ℕ | L-2 < n ∧
    dyckHeightCount n (L-2) < dyckHeightCount n (L-2+1)}
  let F (n h : ℕ) : ℝ :=
    2 / ((h:ℝ)+2) * ∑ j ∈ Finset.range (h+1),
      let θ := Real.pi * ((j:ℝ)+1) / ((h:ℝ)+2)
      (Real.sin θ)^2 * (2 * Real.cos θ)^(2*n)
  ∀ k n : ℕ, k+1 < n →
    (2 * F n (k+1) < F n k + F n (k+2) ↔ B (k+3) ≤ n)

/-- A one-row estimate on the switch and an asymptotic lower bound.
The estimate allows a switch one row early at any fixed length. -/
def H2 : Prop :=
  let B (L : ℕ) := sInf {n : ℕ | L-2 < n ∧
    dyckHeightCount n (L-2) < dyckHeightCount n (L-2+1)}
  ∃ K q : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
    2 ≤ K^2 ∧ K^2 ≤ 3 ∧ 3 ≤ q ∧ q ≤ 4 ∧
    let E (L : ℕ) := (B L : ℝ) - ((L:ℝ)^2-q)/K^2
    (∀ L : ℕ, 3 ≤ L → -1 ≤ E L ∧ E L < 1) ∧
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ L : ℕ, M ≤ L → -ε ≤ E L

/-- Every finite initial block of the integer second differences of
the first winning rows occurs at least once more. -/
def H3 : Prop :=
  let B (L : ℕ) := sInf {n : ℕ | L-2 < n ∧
    dyckHeightCount n (L-2) < dyckHeightCount n (L-2+1)}
  let D (L : ℕ) : ℤ := B (L+2) - 2*(B (L+1):ℤ) + B L
  ∀ N : ℕ, ∃ d : ℕ, 0 < d ∧ ∀ L : ℕ, 3 ≤ L → L ≤ N → D (L+d) = D L

/-- Applying the repetition property to successively longer blocks
gives copies arbitrarily far out. -/
lemma far_copy {D : ℕ → ℤ}
    (ht : ∀ N : ℕ, ∃ d : ℕ, 0 < d ∧ ∀ L : ℕ, 3 ≤ L → L ≤ N → D (L+d) = D L)
    (N M : ℕ) :
    ∃ d : ℕ, M ≤ d ∧ ∀ L : ℕ, 3 ≤ L → L ≤ N → D (L+d) = D L := by
  induction M with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | succ M ih =>
    obtain ⟨d,hd,hp⟩ := ih
    obtain ⟨e,he,hq⟩ := ht (N+d)
    refine ⟨d+e,by omega,?_⟩
    intro L hl hu
    rw [← add_assoc, hq (L+d) (by omega) (by omega),hp L hl hu]

/-- The quadratic drops out of the difference of two translated
second differences, leaving an affine change in the errors. -/
lemma affine (B : ℕ → ℕ) (s q : ℝ) {N d : ℕ} :
    let E (L : ℕ) := (B L : ℝ) - ((L:ℝ)^2-q)/s
    let A (L : ℕ) : ℤ := B (L+2) - 2*(B (L+1):ℤ) + B L
    (∀ L : ℕ, 3 ≤ L → L ≤ N → A (L+d) = A L) →
    ∃ a b : ℝ, ∀ L : ℕ, 3 ≤ L → L ≤ N → E (L+d) - E L = L*a+b := by
  intro E A h
  let D := fun L => E (L+d) - E L
  let a := D 4 - D 3
  have h₁ (L : ℕ) (hl : 3 ≤ L) (hu : L ≤ N) : D (L+1)-D L = a := by
    induction L, hl using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      specialize ih (by omega)
      have h' := congrArg (fun z : ℤ => (z:ℝ)) (h n hn (by omega))
      unfold A at h'
      push_cast at h'
      rw [show n+d+1=n+1+d by omega,show n+d+2=n+1+1+d by omega] at h'
      rw [← ih]
      unfold D E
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

/-- A negative error at i would have to increase on a sufficiently
late copy. On a long copy the error at a fixed j close to the supremum
would then have to increase by almost as much. -/
lemma no_advance (B : ℕ → ℕ) (s q : ℝ) :
    let E (L : ℕ) := (B L : ℝ) - ((L:ℝ)^2-q)/s
    let A (L : ℕ) : ℤ := B (L+2) - 2*(B (L+1):ℤ) + B L
    (∀ L : ℕ, 3 ≤ L → -1 ≤ E L ∧ E L < 1) →
    (∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ L : ℕ, M ≤ L → -ε ≤ E L) →
    (∀ N : ℕ, ∃ d : ℕ, 0 < d ∧ ∀ L : ℕ, 3 ≤ L → L ≤ N → A (L+d) = A L) →
    ∀ i : ℕ, 3 ≤ i → 0 ≤ E i := by
  intro E A hb hlim h i hi
  by_contra! hbad
  let ε := -(E i)/5
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨j,hj,hs⟩ := near_top (E := E) (fun l hl => (hb l hl).2) he
  obtain ⟨n,hn⟩ := exists_nat_gt (4*((i:ℝ)+j)/ε+3)
  let N := n+i+j
  have hN : 4*((i:ℝ)+j) < (N-3:ℝ)*ε := by
    rw [← div_lt_iff₀ he]
    unfold N
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨M,hM⟩ := hlim ε he
  obtain ⟨d,hd,hp⟩ := far_copy (D := A) h N M
  obtain ⟨a,b,ha⟩ := affine B s q hp
  have hf := flat he hN (a := a) (b := b) (fun L hl hu => by
    rw [← ha L hl hu,abs_le]
    change -2 ≤ E (L+d) - E L ∧ E (L+d) - E L ≤ 2
    constructor <;> linarith only [hb L hl,hb (L+d) (by omega)])
  rw [← ha i hi (by unfold N; omega),← ha j hj (by unfold N; omega),abs_lt] at hf
  have hl : -ε ≤ E (i+d) := hM (i+d) (by omega)
  change _ ∧ E (i+d) - E i - (E (j+d) - E j) < ε at hf
  have heq : E i = -5*ε := by unfold ε; ring
  linarith only [heq,hl,hf.2,he,hs (j+d) (by omega)]

lemma switch_floor {s q : ℝ} (hs : 0 < s) (hq : 0 < q)
    {b n h : ℕ} (hl : 0 ≤ (b:ℝ) - (((h:ℝ)+2)^2-q)/s)
    (hu : (b:ℝ) - (((h:ℝ)+2)^2-q)/s < 1) :
    b ≤ n ↔ (h:ℤ) < ⌊Real.sqrt (s*n+q)-1⌋ := by
  have bound : b ≤ n ↔ ((h:ℝ)+2)^2 ≤ s*n+q := by
    rw [← sub_le_iff_le_add,mul_comm s,← div_le_iff₀ hs]
    constructor
    · intro hb
      exact (sub_nonneg.mp hl).trans (by exact_mod_cast hb)
    · intro hn
      have : (b:ℝ) < (n:ℝ)+1 := by linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this : b < n+1)
  rw [bound, ← Real.le_sqrt (by positivity) (by positivity),
    ← Int.add_one_le_iff, Int.le_floor]
  push_cast
  constructor <;> intro <;> linarith

theorem main : H1 → H2 → H3 → OMA.R_oeis_a259899_R1.H3 := by
  intro spectral estimate repeat_block
  let B (L : ℕ) := sInf {n : ℕ | L-2 < n ∧
    dyckHeightCount n (L-2) < dyckHeightCount n (L-2+1)}
  obtain ⟨K,q,hK,hm,hs,hs',hq,hq',hb,hlim⟩ := estimate
  have hpos : 0 < q := by linarith
  have hlow := no_advance B (K^2) q hb hlim repeat_block
  refine ⟨K,q,hK,hm,hpos,?_⟩
  intro n hn
  let v := ⌊Real.sqrt (K^2*n+q)-1⌋
  have hp : 0 ≤ K^2*n+q := by positivity
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hv : (0:ℤ) < v := by
    unfold v
    rw [← Int.add_one_le_iff, Int.le_floor, le_sub_iff_add_le,
      Real.le_sqrt (by norm_num) hp]
    norm_num
    nlinarith
  have hu : v ≤ (n:ℤ) := by
    unfold v
    rw [← Int.lt_add_one_iff, Int.floor_lt]
    push_cast
    rw [sub_lt_iff_lt_add,Real.sqrt_lt' (by positivity)]
    nlinarith
  have gate (k : ℕ) : B (k+3) ≤ n ↔ ((k+1:ℕ):ℤ) < v := by
    apply switch_floor (sq_pos_of_pos hK) hpos
    · have h := hlow (k+3) (by omega)
      change 0 ≤ (B (k+3):ℝ) - ((↑(k+3:ℕ):ℝ)^2-q)/K^2 at h
      push_cast at h ⊢
      rwa [show (k:ℝ)+1+2=(k:ℝ)+3 by ring]
    · have h := (hb (k+3) (by omega)).2
      change (B (k+3):ℝ) - ((↑(k+3:ℕ):ℝ)^2-q)/K^2 < 1 at h
      push_cast at h ⊢
      rwa [show (k:ℝ)+1+2=(k:ℝ)+3 by ring]
  refine ⟨v.toNat,by omega,by omega,by omega,?_,?_⟩
  · intro k hk
    exact (spectral k n (by omega)).mpr ((gate k).mpr (by omega))
  · intro k hk hmn
    exact le_of_not_gt (mt (spectral k n (by omega)).mp
      (mt (gate k).mp (by omega)))

open HeightSwitch HeightSwitch.Dilation Filter

theorem spectral_step : H1 := by
  intro k n hn
  apply (Local.comparison (show 1 ≤ n by omega) k).trans
  change _ ↔ first (k+3) ≤ n
  rw [first_le (by omega),win,show k+3-2=k+1 by omega]
  exact ⟨fun h => ⟨hn,h⟩, fun h => h.2⟩

theorem analytic_step : H2 := by
  obtain ⟨K,hk,hm,hl,hu⟩ := scale_exists
  obtain ⟨hq,hq'⟩ := shift_range hk hm
  refine ⟨K,shiftQ (K^2),hk,hm,hl,hu,hq,hq',?_,?_⟩
  · intro L h
    change -1 ≤ (first L:ℝ) - x (K^2) L ∧ (first L:ℝ) - x (K^2) L < 1
    obtain ⟨h₁,h₂⟩ := first_bounds hk hm h
    constructor <;> linarith
  · intro ε he
    obtain ⟨M,hM⟩ := eventually_atTop.mp (asymptotic_lower hk hm he)
    refine ⟨M, fun L hl' => ?_⟩
    change -ε ≤ (first L:ℝ) - x (K^2) L
    linarith only [hM L hl']

theorem integer_step : H3 ↔ Repeat.Twice := Iff.rfl

theorem exact_remaining : H3 ↔ OMA.R_oeis_a259899_R1.H3 :=
  integer_step.trans Repeat.twice_criterion.symm

theorem verified_blocks : ∀ N : ℕ, N ≤ 10^2048 → ∃ d : ℕ, 0 < d ∧ ∀ L : ℕ, 3 ≤ L → L ≤ N → Repeat.letter (L+d) = Repeat.letter L := by
  intro N hN
  obtain ⟨d,hd,h⟩ := Wide.prefix_4096 1
  exact ⟨d,hd,fun L hl hu => h L hl (hu.trans hN)⟩

#print axioms verified_blocks
#print axioms spectral_step
#print axioms analytic_step
#print axioms exact_remaining
end OMA.R_oeis_a259899_R1_H3_R1
