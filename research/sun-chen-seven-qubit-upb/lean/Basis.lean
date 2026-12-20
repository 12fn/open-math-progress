import Verify
namespace UPB
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

/- Try all choices of a column to kill the first remaining row. -/
def survives : ℕ → List ℕ → List Row → Bool
  | _, _, [] => false
  | 0, cs, _::_ => cs.isEmpty
  | n+1, cs, i::is => cs.all fun c =>
      survives n (cs.erase c) (is.filter fun j => letter c i != letter c j)

theorem noCover : survives 7 sites allRows = true := by decide +kernel

lemma survives_sound (K : ℕ → Row → Prop) (n : ℕ) (cs : List ℕ) (rs : List Row)
    (nd : cs.Nodup)
    (one : ∀ c ∈ cs, ∀ i j, K c i → K c j → letter c i = letter c j)
    (h : survives n cs rs = true) : ∃ i ∈ rs, ∀ c ∈ cs, ¬ K c i := by
  induction n generalizing cs rs with
  | zero =>
    cases rs with
    | nil => simp [survives] at h
    | cons i is =>
      simp [survives] at h
      subst cs
      exact ⟨i, by simp, by simp⟩
  | succ n ih =>
    cases rs with
    | nil => simp [survives] at h
    | cons i is =>
      by_cases yes : ∃ c ∈ cs, K c i
      · obtain ⟨c,hc,hi⟩ := yes
        rw [survives, List.all_eq_true] at h
        obtain ⟨j,hj,free⟩ := ih (cs.erase c) _ (nd.erase c)
          (fun d hd => one d (List.mem_of_mem_erase hd)) (h c hc)
        simp at hj
        refine ⟨j, List.mem_cons_of_mem _ hj.1, ?_⟩
        intro d hd kill
        by_cases eq : d = c
        · subst d; exact hj.2 (one c hc i j hi kill)
        · exact free d ((List.mem_erase_of_ne eq).mpr hd) kill
      · push Not at yes
        exact ⟨i, by simp, yes⟩

def det (x y : ℤ × ℤ) := x.1*y.2 - x.2*y.1
def faithful (a : Axes) : Bool :=
  sites.all fun c => allRows.all fun i =>
    let u := ray a c i
    u.1 != 0 && u.2 != 0 && allRows.all fun j =>
      ((letter c i == letter c j) == (det u (ray a c j) == 0)) &&
      ((letter c i == -letter c j) == (dot u (ray a c j) == 0))

def orthogonal (a : Axes) : Bool :=
  allRows.all fun i => allRows.all fun j => i == j || gram a sites i j == 0

theorem bases : faithful good && faithful bad && orthogonal good && orthogonal bad := by
  decide +kernel

def ev (x : ℂ × ℂ) (y : ℤ × ℤ) : ℂ := x.1*y.1 + x.2*y.2

lemma det_eq (x : ℂ × ℂ) (nx : x ≠ 0) (y z : ℤ × ℤ)
    (a : ev x y = 0) (b : ev x z = 0) : det y z = 0 := by
  have h : (det y z : ℂ) = 0 := by
    unfold ev at a b
    unfold det
    push_cast
    by_cases h : x.1 = 0
    · have nz : x.2 ≠ 0 := by
        intro hx
        exact nx (Prod.ext h hx)
      apply (mul_eq_zero.mp (show x.2 * ((y.1:ℂ)*z.2 - y.2*z.1) = 0 by
        linear_combination (y.1:ℂ) * b - (z.1:ℂ) * a)).resolve_left nz
    · apply (mul_eq_zero.mp (show x.1 * ((y.1:ℂ)*z.2 - y.2*z.1) = 0 by
        linear_combination (z.2:ℂ) * a - (y.2:ℂ) * b)).resolve_left h
  exact_mod_cast h

theorem unextendible (a : Axes) (fa : faithful a = true)
    (x : ℕ → ℂ × ℂ) (nx : ∀ c ∈ sites, x c ≠ 0) :
    ∃ i : Row, ∀ c ∈ sites, ev (x c) (ray a c i) ≠ 0 := by
  have one (c : ℕ) (hc : c ∈ sites) (i j : Row) (hi : ev (x c) (ray a c i) = 0)
      (hj : ev (x c) (ray a c j) = 0) : letter c i = letter c j := by
    simp only [faithful, List.all_eq_true, allRows, List.mem_finRange, forall_const,
      Bool.and_eq_true] at fa
    have h := (fa c hc i).2 j
    simpa [det_eq _ (nx c hc) _ _ hi hj] using h.1
  obtain ⟨i,_,hi⟩ := survives_sound (fun c i => ev (x c) (ray a c i) = 0)
    7 sites allRows (by decide +kernel) one noCover
  exact ⟨i,hi⟩
end UPB
#print axioms UPB.noCover
#print axioms UPB.bases
#print axioms UPB.unextendible
