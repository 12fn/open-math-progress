import OMAReductions.R_oeis_a259899_R2

namespace OMA.R_oeis_a259899_R2_H2_R1

open OMA.S_oeis_a259899 Finset

/-!
Write s = K². The theta sums G are moments of the Gaussian weights at s.
The ratio in q is the first correction to the change of sign of the
difference of two adjacent height counts. For X = (h+2)² the scaled
distance from a switch is X (X - s n - q) / s.

We separate the interval (0, 1/10] from the rest of the positive axis.
The arithmetic problem excludes points in this interval using one
residue class of squares per best denominator. The comparison problem
allows arbitrary signs throughout this interval. The upper endpoint
1/10 lies below the estimated transition value 0.10471295.
-/

/-- A lower bound at the extreme square roots in each record class.
Here E is the signed distance multiplied by the denominator m. -/
def H1 : Prop :=
  ∀ K : ℝ, 0 < K → IsMaxOn heightDensity (Set.Ioi (0 : ℝ)) K →
    let s := K^2
    let G := fun k : ℕ => ∑' j : ℕ,
      ((j : ℝ)+1)^(2*k) * Real.exp (-s*((j : ℝ)+1)^2)
    let q := 5*s/2 +
      (((-2*s^4+4*s^3)/3)*G 5 + (2*s^3/3-10*s^2)*G 4 +
        (19*s^2/2+15*s)*G 3 + (-s-5/2)*G 2 + (-7/2)*G 1) /
      (4*s^2*G 4 - 20*s*G 3 + 15*G 2)
    let α := 1/s
    let β := q/s
    let err := fun i : ℕ => |i*α - round (i*α)|
    ∀ m : ℕ, 0 < m → (∀ i : ℕ, 0 < i → i < m → err m < err i) →
      let p := round (m*α)
      let d := ⌊m*β + 2/3⌋
      let E := fun L : ℕ => (L:ℝ)^2*(m*α-p) + ((d:ℝ)-m*β)
      let P := fun L : ℕ => 3 ≤ L ∧ m ≤ 3*L^2 ∧
        (3*(L:ℝ)^2+1)*err m ≤ 1 ∧ p*(L:ℤ)^2 ≡ d [ZMOD (m:ℤ)] ∧ 0 < E L
      ∀ L : ℕ, P L → ((∀ i, P i → L ≤ i) ∨ (∀ i, P i → i ≤ L)) →
        (m:ℝ)/10 < (L:ℝ)^2 * E L

/-- Adjacent column comparisons with a one-sided error allowance.
Ties on the decreasing side favor the lower height. -/
def H2 : Prop :=
  ∀ K : ℝ, 0 < K → IsMaxOn heightDensity (Set.Ioi (0 : ℝ)) K →
    let s := K^2
    let G := fun k : ℕ => ∑' j : ℕ,
      ((j : ℝ)+1)^(2*k) * Real.exp (-s*((j : ℝ)+1)^2)
    let q := 5*s/2 +
      (((-2*s^4+4*s^3)/3)*G 5 + (2*s^3/3-10*s^2)*G 4 +
        (19*s^2/2+15*s)*G 3 + (-s-5/2)*G 2 + (-7/2)*G 1) /
      (4*s^2*G 4 - 20*s*G 3 + 15*G 2)
    2 ≤ s ∧ s ≤ 3 ∧ 3 ≤ q ∧ q ≤ 4 ∧
    ∀ n h : ℕ, 1 ≤ h → h < n →
      let X := ((h:ℝ)+2)^2
      (X ≤ s*n+q → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
      (s/10 < X*(X-s*n-q) → dyckHeightCount n (h+1) ≤ dyckHeightCount n h)

lemma mode_spec (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ modalHeight n ∧ modalHeight n ≤ n ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ n → dyckHeightCount n k ≤ dyckHeightCount n (modalHeight n) := by
  unfold modalHeight
  apply Nat.sInf_mem (s := {h : ℕ | 1 ≤ h ∧ h ≤ n ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ n → dyckHeightCount n k ≤ dyckHeightCount n h})
  obtain ⟨k, hk, hmax⟩ := exists_max_image (Icc 1 n) (dyckHeightCount n)
    ⟨1, mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  exact ⟨k, (mem_Icc.mp hk).1, (mem_Icc.mp hk).2, fun i hi hi' => hmax i (mem_Icc.mpr ⟨hi, hi'⟩)⟩

lemma mode_strict (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k < modalHeight n) :
    dyckHeightCount n k < dyckHeightCount n (modalHeight n) := by
  by_contra! h
  obtain ⟨_, hm, hmax⟩ := mode_spec n hn
  apply hkn.not_ge
  unfold modalHeight
  apply Nat.sInf_le
  exact ⟨hk, hkn.le.trans hm, fun j hj hj' => (hmax j hj hj').trans h⟩

lemma peak (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
    (hl : ∀ i, 1 ≤ i → i < k → dyckHeightCount n i < dyckHeightCount n (i+1))
    (hr : ∀ i, k ≤ i → i < n → dyckHeightCount n (i+1) ≤ dyckHeightCount n i) :
    modalHeight n = k := by
  obtain ⟨ha, hb, hm⟩ := mode_spec n (by omega)
  rcases lt_trichotomy (modalHeight n) k with h|h|h
  · exact ((hl _ ha h).not_ge (hm _ (by omega) (by omega))).elim
  · exact h
  · have hle : ∀ i, k ≤ i → i ≤ n → dyckHeightCount n i ≤ dyckHeightCount n k := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ i hi ih => exact fun hi' => (hr i hi hi').trans (ih (by omega))
    exact ((mode_strict n k (by omega) hk h).not_ge (hle _ h.le hb)).elim

lemma record_exists (α : ℝ) (N : ℕ) (hn : 0 < N) :
    let err := fun i : ℕ => |i*α - round (i*α)|
    ∃ m : ℕ, (0 < m ∧ ∀ i : ℕ, 0 < i → i < m → err m < err i) ∧
      m ≤ N ∧ err m ≤ 1/((N:ℝ)+1) := by
  intro err
  let U := Icc 1 N
  obtain ⟨i,hi,hle⟩ := U.exists_min_image err ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  let T := U.filter fun j => err j = err i
  have ht : T.Nonempty := ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  let m := T.min' ht
  obtain ⟨hm,he⟩ := mem_filter.mp (T.min'_mem ht)
  obtain ⟨hl,hu⟩ := mem_Icc.mp hm
  refine ⟨m,⟨hl,?_⟩,hu,?_⟩
  · intro j hj hj'
    have hmem : j ∈ U := mem_Icc.mpr ⟨hj,hj'.le.trans hu⟩
    rw [he]
    refine lt_of_le_of_ne (hle _ hmem) ?_
    intro hh
    exact hj'.not_ge (T.min'_le _ (mem_filter.mpr ⟨hmem,hh.symm⟩))
  · obtain ⟨k,hk,hk',h⟩ := Real.exists_nat_abs_mul_sub_round_le α hn
    rw [he]
    exact (hle k (mem_Icc.mpr ⟨hk,hk'⟩)).trans h

lemma class_forced {α β : ℝ} {m X n : ℕ} (hx : 0 < X)
    (hm : m ≤ 3*X) (he : |m*α - round (m*α)| ≤ 1/((3:ℝ)*X+1))
    (hr : 0 < X*α-n-β) (hg : (X:ℝ)*(X*α-n-β) < 0.11) :
    round (m*α) * (X:ℤ) - m*n = ⌊(m:ℝ)*β+2/3⌋ := by
  have hl : (m:ℝ) ≤ 3*X := by exact_mod_cast hm
  have hp : 0 ≤ X*α-n-β := hr.le
  have h1 : (m:ℝ)*(X*α-n-β) < 0.33 := by
    linarith only [hg,mul_le_mul_of_nonneg_right hl hp]
  have h2 : |(X:ℝ)*(m*α-round (m*α))| < 1/3 := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)) ?_
    rw [mul_one_div,div_lt_iff₀ (by positivity)]
    linarith
  have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hp
  rw [abs_lt] at h2
  symm
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith only [h1,h2,h3]

/-- On this residue class the product to be bounded is a quadratic in L².
If the leading coefficient is negative, use the end on the side of
decreasing values. Otherwise positivity makes the first point suffice. -/
lemma from_extremes (P : ℕ → Prop) (δ c b : ℝ)
    (pos : ∀ i, P i → 0 < (i:ℝ)^2*δ+c)
    (small : ∀ i, P i → (3*(i:ℝ)^2+1)*|δ| ≤ 1)
    (ends : ∀ i, P i → ((∀ j, P j → i ≤ j) ∨ (∀ j, P j → j ≤ i)) →
      b < (i:ℝ)^2*((i:ℝ)^2*δ+c))
    (L : ℕ) (hL : P L) : b < (L:ℝ)^2*((L:ℝ)^2*δ+c) := by
  classical
  have hp : ∃ i, P i := ⟨L,hL⟩
  let i := Nat.find hp
  have hi : P i := Nat.find_spec hp
  have hlo : ∀ j, P j → i ≤ j := fun _ hj => Nat.find_min' hp hj
  by_cases hs : 0 ≤ ((L:ℝ)^2+(i:ℝ)^2)*δ+c
  · have he : (i:ℝ)^2 ≤ (L:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left (hlo L hL) 2
    linarith only [ends i hi (.inl hlo),mul_nonneg (sub_nonneg.mpr he) hs]
  have hd : δ < 0 := by
    by_contra! h
    exact hs (by linarith only [pos i hi,mul_nonneg (sq_nonneg (L:ℝ)) h])
  obtain ⟨N,hN⟩ := exists_nat_gt (1/|δ|)
  have bound (j : ℕ) (hj : P j) : j ≤ N := by
    have h := (le_div_iff₀ (abs_pos.mpr hd.ne)).mpr (small j hj)
    have h' : (j:ℝ) ≤ (j:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) j
    have : (j:ℝ) < N := by linarith only [h,hN,h',sq_nonneg (j:ℝ)]
    exact_mod_cast this.le
  let k := Nat.findGreatest P N
  have hk : P k := Nat.findGreatest_spec (bound L hL) hL
  have hu : ∀ j, P j → j ≤ k := fun j hj => Nat.le_findGreatest (bound j hj) hj
  have h₁ : (L:ℝ)^2 ≤ (k:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left (hu L hL) 2
  have h₂ : (i:ℝ)^2 ≤ (k:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left (hu i hi) 2
  have h₃ : ((L:ℝ)^2+(k:ℝ)^2)*δ+c ≤ 0 := by
    linarith only [hs,mul_le_mul_of_nonpos_right h₂ hd.le]
  linarith only [ends k hk (.inr hu),mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h₁) h₃]

/-- A small positive distance would determine a single residue class
modulo a denominator selected by Dirichlet approximation. -/
lemma separation (α β : ℝ)
    (test :
      let err := fun i : ℕ => |i*α - round (i*α)|
      ∀ m : ℕ, 0 < m → (∀ i : ℕ, 0 < i → i < m → err m < err i) →
        let p := round (m*α)
        let d := ⌊m*β + 2/3⌋
        let E := fun L : ℕ => (L:ℝ)^2*(m*α-p) + ((d:ℝ)-m*β)
        let P := fun L : ℕ => 3 ≤ L ∧ m ≤ 3*L^2 ∧
          (3*(L:ℝ)^2+1)*err m ≤ 1 ∧ p*(L:ℤ)^2 ≡ d [ZMOD (m:ℤ)] ∧ 0 < E L
        ∀ L : ℕ, P L → ((∀ i, P i → L ≤ i) ∨ (∀ i, P i → i ≤ L)) →
          (m:ℝ)/10 < (L:ℝ)^2 * E L)
    (L n : ℕ) (hL : 3 ≤ L) (hr : 0 < (L:ℝ)^2*α-n-β) :
    1/10 < (L:ℝ)^2*((L:ℝ)^2*α-n-β) := by
  by_contra! hg
  let X := L^2
  have hx : 0 < X := by unfold X; positivity
  have hX : (X:ℝ) = (L:ℝ)^2 := by simp [X]
  obtain ⟨m,⟨hm,hrec⟩,hu,he⟩ := record_exists α (3*X) (by positivity)
  push_cast at he
  let p := round (m*α)
  let d := ⌊m*β + 2/3⌋
  let δ := m*α-p
  let c := (d:ℝ)-m*β
  have hf : p*(L:ℤ)^2-m*n = d := by
    have h := class_forced (α := α) (β := β) (n := n) hx hu he
      (by rw [hX]; exact hr) (by rw [hX]; linarith only [hg])
    simpa only [X,Nat.cast_pow] using h
  have hc : p*(L:ℤ)^2 ≡ d [ZMOD (m:ℤ)] := by
    rw [Int.modEq_iff_dvd, ← hf]
    exact ⟨-(n:ℤ),by ring⟩
  have hid : (L:ℝ)^2*δ+c = m*((L:ℝ)^2*α-n-β) := by
    have hd : (p:ℝ)*(L:ℝ)^2-m*n = d := by exact_mod_cast hf
    unfold δ c
    rw [← hd]
    ring
  let P := fun i : ℕ => 3 ≤ i ∧ m ≤ 3*i^2 ∧
    (3*(i:ℝ)^2+1)*|δ| ≤ 1 ∧ p*(i:ℤ)^2 ≡ d [ZMOD (m:ℤ)] ∧ 0 < (i:ℝ)^2*δ+c
  have hmp : (0:ℝ) < m := by exact_mod_cast hm
  have hp : P L := by
    refine ⟨hL,hu,?_,hc,hid.symm ▸ mul_pos hmp hr⟩
    rw [hX,le_div_iff₀ (by positivity)] at he
    rw [mul_comm]
    exact he
  have h := from_extremes P δ c ((m:ℝ)/10)
    (fun _ hi => hi.2.2.2.2) (fun _ hi => hi.2.2.1) (test m hm hrec) L hp
  rw [hid] at h
  linarith only [h,mul_le_mul_of_nonneg_left hg hmp.le]

lemma row_formula {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4)
    (gap : ∀ L n : ℕ, 3 ≤ L → 0 < (L:ℝ)^2*(1/s)-n-q/s →
      1/10 < (L:ℝ)^2*((L:ℝ)^2*(1/s)-n-q/s))
    (counts : ∀ n h : ℕ, 1 ≤ h → h < n →
      let X := ((h:ℝ)+2)^2
      (X ≤ s*n+q → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
      (s/10 < X*(X-s*n-q) → dyckHeightCount n (h+1) ≤ dyckHeightCount n h))
    (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ s*n+q ∧ (modalHeight n : ℤ) = ⌊Real.sqrt (s*n+q)-1⌋ := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 ≤ s*n+q := by nlinarith
  have hs₀ : 0 < s := by linarith
  let m := ⌊Real.sqrt (s*n+q)-1⌋
  have hb (h : ℕ) : (h:ℤ) < m ↔ ((h:ℝ)+2)^2 ≤ s*n+q := by
    unfold m
    rw [← Real.le_sqrt (by positivity) hp, ← Int.add_one_le_iff, Int.le_floor]
    push_cast
    constructor <;> intro <;> linarith
  have hlo : (0:ℤ) < m := by
    rw [← Int.natCast_zero, hb]
    push_cast
    nlinarith
  have hhi : m ≤ n := by
    apply le_of_not_gt
    rw [hb]
    nlinarith
  have he : modalHeight n = m.toNat := by
    apply peak n _ (by omega) (by omega)
    · intro i hi hi'
      exact (counts n i hi (by omega)).1 ((hb i).mp (by omega))
    · intro i hi hi'
      apply (counts n i (by omega) hi').2
      have ha : s*n+q < ((i:ℝ)+2)^2 := lt_of_not_ge (mt (hb i).mpr (by omega))
      have hx : ((i:ℝ)+2)^2*(1/s)-n-q/s = (((i:ℝ)+2)^2-s*n-q)/s := by
        field_simp
      have hg := gap (i+2) n (by omega)
      push_cast at hg
      rw [hx, ← mul_div_assoc] at hg
      have ht := (lt_div_iff₀ hs₀).mp (hg (div_pos (by linarith) hs₀))
      linarith only [ht]
  exact ⟨hp,by rw [he]; exact Int.toNat_of_nonneg hlo.le⟩

theorem main : H1 → H2 → OMA.R_oeis_a259899_R2.H2 := by
  intro harith hcounts K hk hm
  let s := K^2
  let G := fun k : ℕ => ∑' j : ℕ,
      ((j : ℝ)+1)^(2*k) * Real.exp (-s*((j : ℝ)+1)^2)
  let q := 5*s/2 +
      (((-2*s^4+4*s^3)/3)*G 5 + (2*s^3/3-10*s^2)*G 4 +
        (19*s^2/2+15*s)*G 3 + (-s-5/2)*G 2 + (-7/2)*G 1) /
      (4*s^2*G 4 - 20*s*G 3 + 15*G 2)
  obtain ⟨hs,hs',hq,hq',hc⟩ := hcounts K hk hm
  refine ⟨q,-1,?_⟩
  intro n hn
  rw [← sub_eq_add_neg]
  exact row_formula (s := s) (q := q) hs hs' hq hq'
    (separation (1/s) (q/s) (harith K hk hm)) hc n hn

end OMA.R_oeis_a259899_R2_H2_R1
