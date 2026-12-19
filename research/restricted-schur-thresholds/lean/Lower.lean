import Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Schur
open Finset

theorem Cs (l : ℕ) : C (l+1) = C l + l := by
  unfold C
  cases l with
  | zero => rfl
  | succ l =>
    simp only [Nat.add_sub_cancel]
    have : (l+1+1)*(l+1) = (l+1)*l + 2*(l+1) := by ring
    omega

theorem twice (l : ℕ) : 2*C l + l = l*l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Cs]; nlinarith

variable {xs : List ℕ} {l k a x s j t : ℕ}

theorem erase_info (hx : x ∈ xs) (hc : l+1 ≤ xs.toFinset.card) :
    l ≤ (xs.erase x).toFinset.card ∧ (xs.erase x).length+1 = xs.length ∧
    x + (xs.erase x).sum = xs.sum := by
  have i : xs.toFinset ⊆ insert x (xs.erase x).toFinset := by
    intro y hy
    simp only [mem_insert,List.mem_toFinset] at *
    by_cases e : y = x
    · exact .inl e
    · right; rwa [List.mem_erase_of_ne e]
  have := (card_le_card i).trans (card_insert_le _ _)
  have := List.toFinset_card_le xs
  exact ⟨by omega,by rw [List.length_erase_of_mem hx]; omega,List.sum_erase hx⟩

theorem minsum (hc : l ≤ xs.toFinset.card) (ha : ∀ x ∈ xs, a ≤ x) :
    xs.length * a + C l ≤ xs.sum := by
  induction l generalizing xs with
  | zero =>
    have : C 0 = 0 := rfl
    clear hc
    induction xs with
    | nil => simp [this]
    | cons x xs ih =>
      have := ha x (by simp)
      have := ih (fun y h => ha y (by simp [h]))
      rw [List.length_cons,List.sum_cons,Nat.add_mul,one_mul]
      omega
  | succ l ih =>
    have ex : ∃ x ∈ xs, a+l ≤ x := by
      by_contra h
      have i : xs.toFinset ⊆ Ico a (a+l) := by
        intro y hy
        rw [List.mem_toFinset] at hy
        exact mem_Ico.mpr ⟨ha _ hy,lt_of_not_ge (fun e => h ⟨y,hy,e⟩)⟩
      have := card_le_card i
      rw [Nat.card_Ico] at this
      omega
    obtain ⟨x,hx,he⟩ := ex
    obtain ⟨h₁,h₂,h₃⟩ := erase_info hx hc
    have := ih h₁ (fun y hy => ha y (List.mem_of_mem_erase hy))
    rw [Cs,← h₂,Nat.add_mul,one_mul]
    omega

theorem maxsum (hc : l ≤ xs.toFinset.card) (ha : ∀ x ∈ xs, x ≤ a) :
    xs.sum + C l ≤ xs.length * a := by
  induction l generalizing xs with
  | zero =>
    have : C 0 = 0 := rfl
    clear hc
    induction xs with
    | nil => simp [this]
    | cons x xs ih =>
      have := ha x (by simp)
      have := ih (fun y h => ha y (by simp [h]))
      rw [List.length_cons,List.sum_cons,Nat.add_mul,one_mul]
      omega
  | succ l ih =>
    have ex : ∃ x ∈ xs, x+l ≤ a := by
      by_contra h
      have i : xs.toFinset ⊆ Ico (a+1-l) (a+1) := by
        intro y hy
        rw [List.mem_toFinset] at hy
        have := ha y hy
        have hn : ¬y+l ≤ a := fun e => h ⟨y,hy,e⟩
        exact mem_Ico.mpr (by omega)
      have := card_le_card i
      rw [Nat.card_Ico] at this
      omega
    obtain ⟨x,hx,he⟩ := ex
    obtain ⟨h₁,h₂,h₃⟩ := erase_info hx hc
    have := ih h₁ (fun y hy => ha y (List.mem_of_mem_erase hy))
    rw [Cs,← h₂,Nat.add_mul,one_mul]
    omega

theorem blueMin (hc : s+j ≤ xs.toFinset.card)
    (ha : ∀ x ∈ xs, 0 < x ∧ (x ≤ s ∨ t ≤ x)) :
    j*t + C (s+1) + (xs.length-(s+j)) + C j ≤ xs.sum := by
  induction j generalizing xs with
  | zero =>
    have z : C 0 = 0 := rfl
    have := List.toFinset_card_le xs
    have := minsum hc (a:=1) (fun y hy => (ha y hy).1)
    simp only [zero_mul,mul_one,Nat.add_zero,Cs] at *
    omega
  | succ j ih =>
    have ex : ∃ x ∈ xs, t+j ≤ x := by
      by_contra h
      have i : xs.toFinset ⊆ Icc 1 s ∪ Ico t (t+j) := by
        intro y hy
        rw [List.mem_toFinset] at hy
        obtain ⟨h1,h2⟩ := ha y hy
        rw [mem_union, mem_Icc,mem_Ico]
        have hn : ¬t+j ≤ y := fun e => h ⟨y,hy,e⟩
        omega
      have := (card_le_card i).trans (card_union_le _ _)
      rw [Nat.card_Ico,Nat.card_Icc] at this
      omega
    obtain ⟨x,hx,he⟩ := ex
    obtain ⟨h₁,h₂,h₃⟩ := erase_info (l:=s+j) hx hc
    have := ih h₁ (fun y hy => ha y (List.mem_of_mem_erase hy))
    rw [Cs j,Nat.add_mul,one_mul]
    omega

theorem blocks {b : Bool} {n w : ℕ} (hl : 1 ≤ l) (hkl : l ≤ k) (hs : s < l)
    (ht : t ≤ k*(s+1)+C l) (hts : s < t)
    (hw : (s = 0 ∧ w ≤ k*t+C l) ∨ w ≤ (l-s)*t+C (s+1)+(k-l)+C (l-s))
    (hmax : n < w ∨ k*(t-1) < w + C l) (hn : n < w+(A k l-l)) :
    ¬ Forces b k l n := by
  let c := fun x : ℕ => decide (x ≤ s ∨ t ≤ x ∧ x < w)
  intro h
  obtain ⟨xs,hx,hc,hnx,hxs⟩ := h c
  have card : l ≤ xs.toFinset.card := by split at hc <;> omega
  have pos := fun x (hy : x ∈ xs) => (hxs x hy).1
  by_cases blue : xs.sum ≤ s ∨ t ≤ xs.sum ∧ xs.sum < w
  · have h' : ∀ x ∈ xs, 0 < x ∧ (x ≤ s ∨ t ≤ x) := by
      intro x hy
      obtain ⟨a,g⟩ := hxs x hy
      simp only [c, decide_eq_decide] at g
      exact ⟨a,by omega⟩
    have sm := minsum card (a:=1) pos
    rw [hx,mul_one] at sm
    rcases hw with ⟨rfl,hw⟩|hw
    · have h0 := minsum card (a:=t) (by
        intro y hy
        have := h' y hy
        omega)
      rw [hx] at h0
      omega
    · have := blueMin (j:=l-s) (by rw [Nat.add_sub_of_le hs.le]; exact card) h'
      rw [Nat.add_sub_of_le hs.le,hx] at this
      omega
  · have red : ∀ x ∈ xs, s < x ∧ (x < t ∨ w ≤ x) := by
      intro x hy
      have g := (hxs x hy).2
      simp only [c, decide_eq_decide] at g
      omega
    by_cases high : ∃ x ∈ xs, w ≤ x
    · obtain ⟨x,hy,hh⟩ := high
      obtain ⟨h₁,h₂,h₃⟩ := erase_info (l:=l-1) hy (by omega)
      have := minsum h₁ (a:=1) (fun y h => pos y (List.mem_of_mem_erase h))
      rw [mul_one] at this
      have g := Cs (l-1)
      rw [Nat.sub_add_cancel hl] at g
      unfold A at hn
      omega
    · have ub := maxsum card (a:=t-1) (by
        intro x hy
        have := red x hy
        have : ¬w ≤ x := fun he => high ⟨x,hy,he⟩
        omega)
      have lb := minsum card (a:=s+1) (fun x hy => (red x hy).1)
      rw [hx] at ub lb
      omega

theorem baseline (hl : 3 ≤ l) (hk : l ≤ k) (b : Bool) :
    ¬ Forces b k l (N k l-1) := by
  have ha : 0 < A k l := by unfold A; omega
  have h1 : k*(A k l-1) < k*A k l := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  apply blocks (s:=0) (t:=A k l) (w:=k*A k l+C l) (by omega) hk (by omega)
  · simp [A]
  · omega
  · exact .inl ⟨rfl,le_rfl⟩
  · omega
  · unfold N; omega

theorem obstruction (hl : 3 ≤ l) (hk : l ≤ k) (hs : s < l)
    (h : N k l < Y k l s) (b : Bool) : ¬ Forces b k l (N k l) := by
  apply blocks (s:=s) (t:=A k l+k*s) (w:=N k l+1) (by omega) hk hs
  · unfold A; rw [Nat.mul_add,mul_one]; omega
  · unfold A; omega
  · exact .inr h
  · omega
  · omega

theorem diagonal (hl : 5 ≤ l) (b : Bool) : ¬ Forces b l l (N l l) := by
  let X := A l l+l
  let W := (l-1)*X+1+C (l-1)
  have hc := twice l
  have hf := Cs (l-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ l)] at hf
  have h₁ : W + 2*l = N l l+2 := by
    dsimp [W,X,N,A]
    rw [Nat.add_sub_cancel_left]
    have hmul := congrArg (fun z => z * (l+C l+l)) (Nat.sub_add_cancel (by omega : 1 ≤ l))
    nlinarith
  have h₂ : l*(X-1) < W+C l := by
    have g := congrArg (fun z => z * X) (Nat.sub_add_cancel (by omega : 1 ≤ l))
    have f := congrArg (fun z => l * z) (Nat.sub_add_cancel (by dsimp [X,A]; omega : 1 ≤ X))
    dsimp [W,X,A] at *
    nlinarith
  apply blocks (s:=1) (t:=X) (w:=W) (by omega) le_rfl (by omega)
  · dsimp [X,A]; omega
  · dsimp [X,A]; omega
  · right; rw [Nat.sub_self,Nat.add_zero]; exact le_rfl
  · exact .inr h₂
  · unfold A
    rw [Nat.add_sub_cancel_left]
    nlinarith

#print axioms baseline
#print axioms obstruction
#print axioms diagonal
end Schur
