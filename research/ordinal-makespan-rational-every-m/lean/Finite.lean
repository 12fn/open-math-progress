import Tests

open Finset
namespace OrdinalSched
namespace Poly
variable {m H : ℕ} {r u : ℝ} {i : Fin m} {a : ℕ → Fin m}

def samples (m H : ℕ) : Set (Vec H) := insert 0 (points m H)

theorem samples_finite (m H : ℕ) : (samples m H).Finite := (points_finite m H).insert _

theorem samples_rat (a : Place m H) (i : Fin m) {x : Vec H} (hx : x ∈ samples m H) :
    (∃ q : ℚ, cost a i x = q) ∧ (∃ q : ℚ, mass H x = q) := by
  rcases hx with h|h
  · subst x; exact ⟨⟨0,by simp⟩,⟨0,by simp⟩⟩
  exact points_rat a i h

def beginAt (H : ℕ) (a : ℕ → Fin m) : Place m H := fun j => a j

theorem cost_work (b : ℕ → Fin m) (i : Fin m) (p : ℕ → ℝ) :
    cost (beginAt H b) i (fun j => p j) = work b H p i := by
  rw [cost_eq,work,← Fin.sum_univ_eq_sum_range]; rfl

theorem mass_work (p : ℕ → ℝ) :
    mass H (fun j => p j) = ∑ j ∈ range H, p j := by
  rw [mass_eq, ← Fin.sum_univ_eq_sum_range]

theorem local_iff :
    LocalRate (profile a) i r u H ↔
    ∀ x ∈ samples m H, cost (beginAt H a) i x + u * (m - mass H x) ≤ r := by
  constructor
  · intro h x hx
    obtain ⟨b,n,d,fit⟩ : ∃ b : Place m H, (∀ j, 0 ≤ x j) ∧ Antitone x ∧
        ∀ l, cost b l x ≤ 1 := by
      rcases hx with he|he
      · subst x; exact ⟨beginAt _ a,fun _ => le_rfl,fun _ _ _ => le_rfl,by simp⟩
      obtain ⟨b,hb⟩ := Set.mem_iUnion.mp he
      exact ⟨b,feasible_iff.mp hb.1⟩
    let p := fun j => if hj : j < H then x ⟨j,hj⟩ else 0
    let w := fun j => if hj : j < H then b ⟨j,hj⟩ else i
    have same : (fun j : Fin H => p j.val) = x := by funext j; simp [p]
    have eq : beginAt H w = b := by funext j; simp [beginAt,w]
    have hp (j) : 0 ≤ p j := by unfold p; split <;> simp [n]
    have dec : Antitone p := by
      intro j k le
      by_cases hk : k < H
      · have hj := le.trans_lt hk
        simp only [p, dif_pos hk, dif_pos hj]
        exact d le
      simpa [p,hk] using hp j
    have fit' (l) : work w H p l ≤ 1 := by rw [← cost_work,eq,same]; exact fit l
    have bound := localByJob h hp dec fit'
    rwa [← cost_work,← mass_work,same] at bound
  intro h X g e t f
  obtain ⟨b,rfl⟩ := word t
  let x : Vec H := fun j => price X (j.val+1)
  have feas : ∀ j, rows (beginAt H b) j x ≤ rhs j := by
    apply feasible_iff.mpr
    refine ⟨fun j => pricepos g _,fun j k le => ordered g (by omega),fun l => ?_⟩
    have fl := f l
    rw [byJob b X H e,← cost_work] at fl
    exact fl
  let obj := cost (beginAt H a) i - u • mass H
  obtain ⟨y,hy,ge⟩ := dominates _ _ obj (bounded _) x feas
  have hs : y ∈ samples m H := Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨_,hy⟩)
  have hi := h y hs
  simp only [obj,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at ge
  rw [byJob a X H e,volByJob e,← cost_work,← mass_work]
  change cost (beginAt H a) i x + u * (m - mass H x) ≤ r
  linarith

#print axioms local_iff
end Poly
end OrdinalSched
