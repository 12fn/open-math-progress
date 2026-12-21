import Deadline

open Finset
namespace OrdinalSched
variable {m H K : ℕ} {r u : ℝ} {i : Fin m} {X : Input} {s t : Schedule m}

def line (s : Schedule m) (i : Fin m) (H : ℕ) (u : ℝ) (k : ℕ) :=
  rc s i (min k H) + u * (rank k - rank (min k H))

theorem line_first (s : Schedule m) (i : Fin m) (u : ℝ) {k : ℕ} (le : k ≤ H) :
    line s i H u k = rc s i k := by simp [line, min_eq_left le]

theorem rcMono (s : Schedule m) (i : Fin m) : Monotone (rc s i) :=
  fun _ _ le => Nat.cast_le.mpr (s.mono i le)

theorem lineMono (s : Schedule m) (i : Fin m) (H : ℕ) (hu : 0 ≤ u) :
    Monotone (line s i H u) := by
  intro k l le
  apply add_le_add (rcMono _ _ (min_le_min_right H le))
  apply mul_le_mul_of_nonneg_left _ hu
  unfold rank
  rw [← Nat.cast_sub (min_le_left k H), ← Nat.cast_sub (min_le_left l H)]
  exact Nat.cast_le.mpr (by omega)

theorem lineSafe (h : LocalRate s i r u H) (hu : 0 ≤ u)
    (g : Good X) (f : fits t X) : ev X (line s i H u) ≤ r := by
  let cut := fun k => min k H
  have head := h _ (reGood g cut) (reEnds (fun _ => min_le_right _ _)) t
    (reFit g f (fun _ => min_le_left _ _))
  have eq : line s i H u = rc s i ∘ cut + u • (rank - rank ∘ cut) := rfl
  rw [eq,map_add,map_smul,smul_eq_mul,map_sub,← reEv,← reEv]
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub (bulk f) le_rfl) hu)) head

def Certificate (s : Schedule m) (r : ℝ) (d : Fin m → ℕ) (u : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ (∀ i, LocalRate s i r (u i) (d i)) ∧
  ∀ k, k ≤ ∑ i, ⌊line s i (d i) (u i) k⌋₊

theorem certificate_sound {d : Fin m → ℕ} {u : Fin m → ℝ} (cert : Certificate s r d u) :
    ∃ w : ℕ → Fin m, competitive w r := by
  obtain ⟨nn,loc,cover⟩ := cert
  obtain ⟨v,hv⟩ := build (fun i _ _ le =>
    Nat.floor_mono (lineMono s i (d i) (nn i) le)) cover
  obtain ⟨w,rfl⟩ := word v
  refine ⟨w,(equivalence w r).mpr (fun X g t f i => ?_)⟩
  apply le_trans _ (lineSafe (loc i) (nn i) g f)
  apply eval_mono g
  intro k
  have z : 0 ≤ line s i (d i) (u i) k := by
    have eq := line_first s i (u i) (Nat.zero_le (d i))
    rw [zeroRank] at eq
    exact eq.ge.trans (lineMono s i _ (nn i) (Nat.zero_le _))
  exact (Nat.cast_le.mpr (hv i k)).trans (Nat.floor_le z)

theorem lines {a : ℕ → Fin m} (h : competitive a r) :
    ∃ (d : Fin m → ℕ) (u : Fin m → ℝ), Certificate (profile a) r d u ∧
      (∀ i v, u i < v → ¬LocalRate (profile a) i r v (d i)) ∧
      (∀ i k, rc (profile a) i k ≤ line (profile a) i (d i) (u i) k) := by
  let s := profile a
  let u := fun i => topRate s i r
  have ok := topOK ((equivalence _ _).mp h)
  choose d hd using fun i => deadline h i
  have dom (i k) : rc s i k ≤ line s i (d i) (u i) k := by
    rcases le_total k (d i) with le|ge
    · rw [line_first _ _ _ le]
    simpa only [line, min_eq_right ge, rank] using (hd i).2 k ge
  refine ⟨d,u,⟨fun i => (ok i).1,fun i => (ok i).2.loc _,fun k => ?_⟩,
    fun i => (hd i).1,dom⟩
  exact (s.total k).ge.trans (sum_le_sum fun i _ => Nat.le_floor (dom i k))

#print axioms certificate_sound
#print axioms lines
end OrdinalSched
