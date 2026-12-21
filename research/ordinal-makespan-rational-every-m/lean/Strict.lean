import Envelope

open Finset
namespace OrdinalSched
variable {m H K : ℕ} {r z : ℝ} {s : Schedule m} {d : Fin m → ℕ} {u : Fin m → ℝ}

-- The sum of the slightly reduced lines covers every sufficiently late rank,
-- even after allowing for one unit of rounding loss per machine.
theorem lateCover (s : Schedule m) (d : Fin m → ℕ) (surplus : 1 < ∑ i, u i) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∃ K : ℕ, ∀ k > K,
      (k:ℝ) + m ≤ ∑ i, c * line s i (d i) (u i) k := by
  let S := ∑ i, u i
  have sp : 0 < S := zero_lt_one.trans surplus
  let c := (S+1)/(2*S)
  have cp : 0 < c := by unfold c; positivity
  have cl : c < 1 := by unfold c; rw [div_lt_iff₀ (by positivity)]; change 1 < S at surplus; linarith
  have margin : 0 < c*S-1 := by
    have eq : c*S = (S+1)/2 := by unfold c; field_simp
    change 1 < S at surplus
    linarith
  let B := ∑ i, c * (rc s i (d i) - u i * d i)
  obtain ⟨N,hn⟩ := exists_nat_gt (((m:ℝ)-B)/(c*S-1))
  refine ⟨c,cp,cl,max N (univ.sup d),fun k hk => ?_⟩
  have big : (N:ℝ) < k := Nat.cast_lt.mpr (by omega)
  have bnd := (div_lt_iff₀ margin).mp (hn.trans big)
  have eq : ∑ i, c * line s i (d i) (u i) k = B + c*S*k := by
    unfold B S
    rw [mul_sum,sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have le : d i ≤ k := (le_sup (f := d) (mem_univ _)).trans (by omega)
    rw [line,min_eq_right le,rank,rank]
    ring
  rw [eq]
  linarith

theorem strictStep (cert : Certificate s r d u)
    (dom : ∀ i k, rc s i k ≤ line s i (d i) (u i) k)
    (surplus : 1 < ∑ i, u i)
    (below : ∀ K, ∃ z < r, ∀ i, LocalRate s i z 0 K) :
    ∃ z < r, ∃ w : ℕ → Fin m, competitive w z := by
  obtain ⟨c,cp,cl,K,big⟩ := lateCover s d surplus
  obtain ⟨z,zl,ok⟩ := below K
  obtain ⟨nn,loc,_⟩ := cert
  let E := fun i => line s i (d i) (u i)
  let F := fun i => line s i K 0
  let V := fun i => c • E i + (1-c) • F i
  have fn (i k) : 0 ≤ F i k := by simp [F,line,rc]
  have en (i k) : 0 ≤ E i k := (Nat.cast_nonneg _).trans (dom i k)
  have low (i k) : c * E i k ≤ V i k :=
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr cl.le) (fn i k))
  have nnv (i k) : 0 ≤ V i k := (mul_nonneg cp.le (en i k)).trans (low i k)
  have mono (i) : Monotone (V i) := fun _ _ le =>
    add_le_add (mul_le_mul_of_nonneg_left (lineMono s i _ (nn i) le) cp.le)
      (mul_le_mul_of_nonneg_left (lineMono s i K le_rfl le) (sub_nonneg.mpr cl.le))
  let b := fun i k => ⌊V i k⌋₊
  have cover (k : ℕ) : k ≤ ∑ i, b i k := by
    rcases le_or_gt k K with le|lt
    · apply (s.total k).ge.trans
      apply sum_le_sum
      intro i _
      apply Nat.le_floor
      change rc s i k ≤ c * E i k + (1-c) * F i k
      have he : F i k = rc s i k := line_first s i 0 le
      rw [he]
      have ed : rc s i k ≤ E i k := dom i k
      linarith [mul_le_mul_of_nonneg_left ed cp.le]
    have bound : (k:ℝ) + m ≤ ∑ i, ((b i k:ℝ)+1) :=
      (big k lt).trans (sum_le_sum fun i _ => (low i k).trans (Nat.lt_floor_add_one _).le)
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
      ← Nat.cast_sum] at bound
    exact Nat.cast_le.mp (le_of_add_le_add_right bound)
  obtain ⟨v,hv⟩ := build (b := b) (fun i _ _ le => Nat.floor_mono (mono i le)) cover
  obtain ⟨w,rfl⟩ := word v
  refine ⟨c*r+(1-c)*z,?_,w,(equivalence w _).mpr (fun X g t f i => ?_)⟩
  · linarith [mul_pos (sub_pos.mpr cl) (sub_pos.mpr zl)]
  apply le_trans (b := ev X (V i))
  · exact eval_mono g (fun k => (Nat.cast_le.mpr (hv i k)).trans (Nat.floor_le (nnv i k)))
  unfold V
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (lineSafe (loc i) (nn i) g f) cp.le)
    (mul_le_mul_of_nonneg_left (lineSafe (ok i) le_rfl g f) (sub_nonneg.mpr cl.le))

#print axioms strictStep
end OrdinalSched
