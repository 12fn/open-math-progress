import D5End
namespace RieselBatch

def selectedDepth (k n : ℕ) : ℕ :=
  if 3700000 ≤ n then digitDepth k n else tuned k n

def selectedFits (k n : ℕ) : Bool :=
  if 3700000 ≤ n then digitFits k n else fits k n

def selectedStart (k n j y : ℕ) : ℕ :=
  if j=0 then scaled k n (turns k n (finalDepth n-selectedDepth k n) (canonical k n)) else y

theorem selectedStart_ok {k n j y} (h : Reach k n j y) :
    Reach k n j (selectedStart k n j y) := by
  by_cases hj : j=0
  · subst j
    exact reach_start
  · simpa only [selectedStart,if_neg hj] using h

theorem selected_end (k n u j y : ℕ) (h : Reach k n j y)
    (e : (1 ≤ k ∧ k < 509203) ∧ (selectedFits k n = true) ∧ (k*2^(n%2))%3 = 2 ∧
         (u^3 < k*2^(n%3) ∧ k*2^(n%3) < (u+1)^3) ∧ j ≤ selectedDepth k n ∧
         wide k n y (selectedDepth k n-j) = 0) : Success k := by
  by_cases hcut : 3700000 ≤ n
  · simp only [selectedFits,selectedDepth,if_pos hcut] at e
    exact digit_end k n u j y h e
  · simp only [selectedFits,selectedDepth,if_neg hcut] at e
    exact tuned_end k n u j y h e

def selectedReady (r : TaskRow) : Bool :=
  let (k,n,_,j,_) := r
  selectedFits k n && decide (j ≤ selectedDepth k n)

def SelectedLinked : List TaskRow → List (List Piece) → Prop
  | [], [] => True
  | (k,n,_,j,_)::rs, ps::rest => Ordered k n (selectedDepth k n) j ps ∧ SelectedLinked rs rest
  | _, _ => False

def selectedSum : List TaskRow → List (List Piece) → ℕ
  | [], [] => 0
  | (k,n,_,j,y)::rs, ps::rest =>
    skipPieces k n (selectedDepth k n) j (selectedStart k n j y) ps + selectedSum rs rest
  | _, _ => 1

theorem selectedSum_ok {rs : List TaskRow} {groups : List (List Piece)}
    (ha : ∀ r ∈ rs, QuarterReady r)
    (he : rs.all selectedReady = true)
    (hl : SelectedLinked rs groups) (hz : selectedSum rs groups = 0) :
    ∀ k ∈ rs.map Prod.fst, Success k := by
  induction rs generalizing groups with
  | nil => simp
  | cons r rs ih =>
    rcases r with ⟨k,n,u,j,y⟩
    cases groups with
    | nil => simp [selectedSum] at hz
    | cons ps rest =>
      rw [SelectedLinked] at hl
      rw [selectedSum,Nat.add_eq_zero_iff] at hz
      obtain ⟨hr,hk,hn,hm,hc,_⟩ := ha _ List.mem_cons_self
      simp only [List.all_cons,selectedReady,Bool.and_eq_true,decide_eq_true_eq] at he
      have hp : 2^2 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by omega)
      have hm' : 3 ≤ k*2^n := le_trans (by omega : 3 ≤ 2^n) (Nat.le_mul_of_pos_left _ hk.1)
      exact extend (selected_end k n u j _ (selectedStart_ok hr)
        ⟨hk,he.1.1,hm,hc,he.1.2,skipPieces_ok hm' hl.1 hz.1⟩)
        (ih (fun r h => ha _ (List.mem_cons_of_mem _ h)) he.2 hl.2 hz.2)

end RieselBatch
#print axioms RieselBatch.selectedStart_ok
#print axioms RieselBatch.selected_end
#print axioms RieselBatch.selectedSum_ok
