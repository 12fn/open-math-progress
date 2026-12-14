import DCounter
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Finset Real Filter Topology
namespace HeightSwitch.Chords
noncomputable section

def low (n : ℕ) : ℕ := (modalHeight n + 1)^2
def high (n : ℕ) : ℕ := (modalHeight n + 2)^2
def chord (i j : ℕ) : ℚ := ((high j : ℚ)-low i)/(j-i:ℚ)

lemma low_cast (n : ℕ) : (low n : ℝ) = ((modalHeight n:ℝ)+1)^2 := by simp [low]
lemma high_cast (n : ℕ) : (high n : ℝ) = ((modalHeight n:ℝ)+2)^2 := by simp [high]
lemma chord_cast (i j : ℕ) : (chord i j : ℝ) = ((high j : ℝ)-low i)/(j-i:ℝ) := by
  unfold chord
  push_cast
  rfl

lemma square_between {n : ℕ} {L : ℕ} (h : (low n:ℝ) < (L:ℝ)^2) : (high n:ℝ) ≤ (L:ℝ)^2 := by
  have ht : low n < L^2 := by exact_mod_cast h
  have hh : modalHeight n+1 < L := by
    exact lt_of_not_ge (fun hf => ht.not_ge (Nat.pow_le_pow_left hf 2))
  exact_mod_cast (show high n ≤ L^2 from Nat.pow_le_pow_left hh 2)

variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

omit hk hm in
lemma low_eq (n : ℕ) : (low n:ℝ)-K^2*n-shiftQ (K^2) = Gaps.R (K^2) n := by
  rw [low_cast,Gaps.R,Gaps.A]
  push_cast
  rfl

lemma high_gt {n : ℕ} (hn : 1 ≤ n) : K^2*n+shiftQ (K^2) < (high n:ℝ) := by
  have hh := Envelope.lower_residual hk hm hn
  have hp := Envelope.slope_bounds.1.trans hh
  have hr := pos_of_mul_pos_right hp (by positivity : 0 ≤ (n:ℝ)+3)
  rw [high_cast]
  unfold residual at hr
  linarith only [hr]

lemma low_test {n : ℕ} (hn : 1 ≤ n) :
    (modalHeight n:ℤ) = guess (K^2) n ↔ (low n:ℝ) ≤ K^2*n+shiftQ (K^2) := by
  have hq : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
  have he : (modalHeight n:ℤ) ≤ guess (K^2) n ↔ (low n:ℝ) ≤ K^2*n+shiftQ (K^2) := by
    rw [guess,Int.le_floor,low_cast]
    push_cast
    rw [le_sub_iff_add_le,le_sqrt (by positivity) (by positivity)]
  exact ⟨fun h => he.mp h.le,fun h => le_antisymm (he.mpr h) (all_rows hk hm n hn).1⟩

lemma low_error {n : ℕ} (hn : 1 ≤ n) :
    (n:ℝ)*((low n:ℝ)-K^2*n-shiftQ (K^2)) < 0.105 := by
  by_cases he : (modalHeight n:ℤ) = guess (K^2) n
  · have hu : (low n:ℝ)-K^2*n-shiftQ (K^2) ≤ 0 := by linarith only [(low_test hk hm hn).mp he]
    exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hu).trans_lt (by norm_num)
  rw [low_eq]
  exact (Gaps.bad_residual hk hm ⟨hn,mt (Local.pass_iff hn _).mp he⟩).2

lemma replicate {i : ℕ} (hi : 1 ≤ i) (he : K^2*i+shiftQ (K^2) < (low i:ℝ)) :
    ∃ j : ℕ, i < j ∧ (chord i j:ℝ) ≤ K^2 := by
  let δ := (low i:ℝ)-K^2*i-shiftQ (K^2)
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  rw [div_lt_iff₀ hd] at hN
  have hit : ∃ j a : ℕ, N+i < j ∧ shiftQ (K^2)+δ/2 < ((a:ℝ)+2)^2-K^2*j ∧
      ((a:ℝ)+2)^2-K^2*j ≤ shiftQ (K^2)+δ := by
    by_cases hs : Irrational (K^2)
    · obtain ⟨j,a,hj,ha,hb⟩ := gap_hits (sq_pos_of_pos hk) hs
        (show shiftQ (K^2)+δ/2 < shiftQ (K^2)+δ by linarith) (N+i+1)
      exact ⟨j,a,hj,ha,hb.le⟩
    · obtain ⟨j,a,hj,ha⟩ := rational_repeat (sq_pos_of_pos hk) hs i (modalHeight i-1) (N+i)
      rw [Nat.cast_sub (mode_spec i hi).1, Nat.cast_one] at ha
      have hw : ((a:ℝ)+2)^2-K^2*j = shiftQ (K^2)+δ := by
        unfold δ
        rw [low_cast]
        linarith only [ha]
      exact ⟨j,a,hj,by linarith,hw.le⟩
  obtain ⟨j,a,hj,ha,hb⟩ := hit
  have hij : i < j := by omega
  have hp : (N:ℝ) < j := by exact_mod_cast (show N < j by omega)
  have hw : (low j:ℝ) < ((a:ℝ)+2)^2 := by
    by_contra! h
    have hf : δ/2 < (low j:ℝ)-K^2*j-shiftQ (K^2) := by linarith only [ha,h]
    linarith only [low_error hk hm (by omega : 1 ≤ j), hN,
      mul_lt_mul_of_pos_right hp hd, mul_le_mul_of_nonneg_left hf.le (Nat.cast_nonneg (α := ℝ) j)]
  have ht := square_between (L := a+2) (n := j) (by push_cast; exact hw)
  push_cast at ht
  refine ⟨j,hij,?_⟩
  rw [chord_cast,div_le_iff₀ (sub_pos.mpr (show (i:ℝ) < j by exact_mod_cast hij))]
  unfold δ at hb
  linarith only [ht,hb]

theorem strict_chords :
    H3 ↔ ∀ i j : ℕ, 1 ≤ i → i < j → K^2 < (chord i j:ℝ) := by
  rw [Envelope.exact_prediction hk hm]
  constructor
  · intro ht i j hi hij
    rw [chord_cast,lt_div_iff₀ (sub_pos.mpr (show (i:ℝ) < j by exact_mod_cast hij))]
    linarith only [(low_test hk hm hi).mp (ht i hi),high_gt hk hm (hi.trans hij.le)]
  · intro ht i hi
    rw [low_test hk hm hi]
    by_contra! he
    obtain ⟨j,hj,h⟩ := replicate hk hm hi he
    exact (ht i j hi hj).not_ge h

lemma high_near (N : ℕ) : ∃ j : ℕ, N+1 < j ∧ (high j:ℝ) ≤ K^2*j+10 := by
  let h := N+4
  have hh : 1 ≤ h := by unfold h; omega
  let b := boundary (K^2) (shiftQ (K^2)) h
  let j := b-2
  have hs := sq_pos_of_pos hk
  have ht := shift_range hk hm
  have hb : h < b := boundary_above hs (scale_bounds hk hm).2 ht.2 _ hh
  have hj : N+1 < j := by unfold j h at *; omega
  have he : j+2 = b := by unfold h j at *; omega
  have hq : 0 < shiftQ (K^2) := by linarith
  have hl : ¬boundary (K^2) (shiftQ (K^2)) h ≤ j+1 := by change ¬b ≤ j+1; omega
  rw [floor_boundary hs _ _ (by positivity)] at hl
  change ¬ (h:ℤ) < guess (K^2) (j+1) at hl
  have hu := (all_rows hk hm j (by omega)).2
  have hm' : modalHeight j ≤ h := by omega
  have hw : (high j:ℝ) ≤ ((h:ℝ)+2)^2 := by rw [high_cast]; gcongr
  have ht' : ((h:ℝ)+2)^2 ≤ K^2*((j+2:ℕ):ℝ)+shiftQ (K^2) :=
    (boundary_le hs _ _).mp he.ge
  push_cast at ht'
  exact ⟨j,hj,by linarith only [hw,ht',ht.2,(scale_bounds hk hm).2]⟩

lemma anchored_gt {j : ℕ} (hj : 1 < j) : K^2 < (chord 1 j:ℝ) := by
  rw [chord_cast,lt_div_iff₀ (sub_pos.mpr (show ((1:ℕ):ℝ) < j by exact_mod_cast hj))]
  have hl := (low_test hk hm (le_refl 1)).mp (Lattice.certified_200 hk hm 1 le_rfl (by norm_num)).2
  linarith only [hl,high_gt hk hm hj.le]

lemma anchored_lt {x : ℚ} (hx : K^2 < (x:ℝ)) :
    ∃ j : ℕ, 1 < j ∧ chord 1 j < x := by
  obtain ⟨N,hN⟩ := exists_nat_gt (14/((x:ℝ)-K^2))
  rw [div_lt_iff₀ (by linarith)] at hN
  obtain ⟨j,hj,hu⟩ := high_near hk hm N
  have hp : 1 < j := by omega
  have hv : (N:ℝ)+1 < j := by exact_mod_cast hj
  refine ⟨j,hp,?_⟩
  rw [← Rat.cast_lt (K := ℝ),chord_cast,div_lt_iff₀
    (sub_pos.mpr (show ((1:ℕ):ℝ) < j by exact_mod_cast hp))]
  rw [Nat.cast_one]
  linarith only [hN,hu,(scale_bounds hk hm).2,Nat.cast_nonneg (α := ℝ) (low 1),
    mul_lt_mul_of_pos_right hv (sub_pos.mpr hx)]

def Anchor : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i < j → ∃ t : ℕ, 1 < t ∧ chord 1 t < chord i j

omit hk hm in
theorem anchor_criterion : H3 ↔ Anchor := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  rw [strict_chords hk hm]
  refine ⟨fun h i j hi hj => anchored_lt hk hm (h i j hi hj),?_⟩
  intro h i j hi hj
  obtain ⟨t,ht,he⟩ := h i j hi hj
  exact (anchored_gt hk hm ht).trans (by exact_mod_cast he)

lemma bounded_pairs {x : ℚ} (hx : (x:ℝ) < K^2) :
    ∃ N : ℕ, ∀ i j : ℕ, 1 ≤ i → i < j → chord i j ≤ x → i < N ∧ j < N := by
  let ε := K^2-(x:ℝ)
  have he : 0 < ε := sub_pos.mpr hx
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  rw [div_lt_iff₀ he] at hN
  refine ⟨2*N,?_⟩
  intro i j hi hij h
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hij' : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j from hij)
  have ht : (chord i j:ℝ) ≤ (x:ℝ) := by exact_mod_cast h
  rw [chord_cast,div_le_iff₀ (by linarith)] at ht
  have hw : ((j:ℝ)-i)*ε < (low i:ℝ)-K^2*i-shiftQ (K^2) := by
    unfold ε
    linarith only [ht,high_gt hk hm (hi.trans hij.le)]
  have hprod : ((i:ℝ)*(j-i:ℝ))*ε < 1 := by
    linarith only [low_error hk hm hi,
      mul_le_mul_of_nonneg_left hw.le (Nat.cast_nonneg (α := ℝ) i)]
  have hp : (i:ℝ)*(j-i:ℝ) < N := lt_of_mul_lt_mul_right (hprod.trans hN) he.le
  have h₁ : (i:ℝ) < N := lt_of_le_of_lt
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)) hp
  have h₂ : (j:ℝ)-i < N := lt_of_le_of_lt (le_mul_of_one_le_left (by linarith) hi') hp
  constructor
  · exact_mod_cast (show (i:ℝ) < 2*N by linarith)
  · exact_mod_cast (show (j:ℝ) < 2*N by linarith)

def Improve : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i < j → ∃ u v : ℕ, 1 ≤ u ∧ u < v ∧ chord u v < chord i j

omit hk hm in
theorem no_minimum : H3 ↔ Improve := by
  refine ⟨fun ht i j hi hj => ?_,?_⟩
  · obtain ⟨v,hv,h⟩ := anchor_criterion.mp ht i j hi hj
    exact ⟨1,v,le_rfl,hv,h⟩
  intro ht
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  rw [strict_chords hk hm]
  intro i j hi hj
  by_contra! h
  obtain ⟨a,b,ha,hb,hab⟩ := ht i j hi hj
  have he : (chord a b:ℝ) < K^2 :=
    lt_of_lt_of_le (by exact_mod_cast hab : (chord a b:ℝ) < (chord i j:ℝ)) h
  obtain ⟨N,hn⟩ := bounded_pairs hk hm he
  let T := ((range N) ×ˢ (range N)).filter
    (fun p : ℕ × ℕ => 1 ≤ p.1 ∧ p.1 < p.2 ∧ chord p.1 p.2 ≤ chord a b)
  have mem (u v : ℕ) (hu : 1 ≤ u) (hv : u < v) (hh : chord u v ≤ chord a b) :
      (u,v) ∈ T := by
    obtain ⟨h₁,h₂⟩ := hn u v hu hv hh
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr h₁,mem_range.mpr h₂⟩,hu,hv,hh⟩
  obtain ⟨⟨u,v⟩,huv,hmin⟩ := T.exists_min_image (fun p => chord p.1 p.2)
    ⟨_,mem a b ha hb le_rfl⟩
  obtain ⟨hu,hv,hv'⟩ := (mem_filter.mp huv).2
  obtain ⟨x,y,hx,hy,hxy⟩ := ht u v hu hv
  exact hxy.not_ge (hmin (x,y) (mem x y hx hy (hxy.le.trans hv')))

end
end HeightSwitch.Chords
