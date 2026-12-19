import Literal
import Mathlib.Data.Nat.Sqrt

namespace Schur
variable {l k m s a b : ℕ}

def lin (l s : ℕ) := l+C l-s*(l-1-s)
def rhs (l s : ℕ) := s*C (l-1)-(l-1)*s*s-C l

theorem gap (hk : k=l+m) (hs : s < l) :
    Y k l s ≤ N k l ↔ rhs l s ≤ m*(lin l s+m) := by
  have cc : C l=C s+C (l-s)+s*(l-s) := by
    have e : s+(l-s)=l := by omega
    have g : C (s+(l-s))=C s+C (l-s)+s*(l-s) := by
      linarith only [twice s,twice (l-s),twice (s+(l-s))]
    rwa [e] at g
  have hcc : C (l-1)+(l-1)=C l := by rw [← Cs,Nat.sub_add_cancel (by omega : 1 ≤ l)]
  have hlin : lin l s+s*(l-1-s)=l+C l := by
    have g := Nat.mul_le_mul_left s (show l-1-s ≤ l-s by omega)
    unfold lin; omega
  have eq : Y k l s + (l-1)*s*s+C l + m*(lin l s+m)=N k l+s*C (l-1) := by
    have hn := nEq (show l ≤ k by omega)
    unfold A at hn
    unfold Y A
    rw [Cs,show k-l=m by omega]
    subst k
    have h1 := congrArg (fun v => s*v) hcc
    have h2 := congrArg (fun v => m*v) hlin
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hs
    subst l
    simp only [show s+1+v-s=1+v by omega,show s+1+v-1=s+v by omega] at cc h1 h2 ⊢
    rw [show s+v-s=v by omega] at h2
    have hh := congrArg (fun z => s*z) (twice (s+1+v))
    simp only [Nat.succ_eq_add_one] at hn h1 h2 cc ⊢
    linarith only [twice s,twice (s+1+v),cc,h1,h2,hn,hh]
  unfold rhs; omega

def root (a b : ℕ) :=
  let r := (Nat.sqrt (a*a+4*b)-a)/2
  if r*(a+r)<b then r+1 else r

theorem rootLE : root a b ≤ m ↔ b ≤ m*(a+m) := by
  let d := Nat.sqrt (a*a+4*b)
  let r := (d-a)/2
  have hh : a ≤ d := Nat.le_sqrt.mpr (by omega)
  have hr : a+2*r ≤ d := by unfold r; omega
  have hu : d < a+2*(r+1) := by unfold r; omega
  have h0 : r*(a+r) ≤ b := by
    have := (Nat.le_sqrt.mp hr)
    linarith
  have h1 : b < (r+1)*(a+(r+1)) := by
    have := (Nat.sqrt_lt.mp hu)
    linarith
  change (if r*(a+r)<b then r+1 else r) ≤ m ↔ _
  rcases lt_trichotomy r m with h|h|h
  · have h' := Nat.mul_le_mul (show r+1 ≤ m by omega) (show a+(r+1) ≤ a+m by omega)
    split <;> omega
  · subst m; split <;> omega
  · have h' : m*(a+m) < r*(a+r) := by
      nlinarith only [h,Nat.mul_le_mul_left a h.le]
    split <;> omega

def closed (l : ℕ) :=
  l + max (if 5 ≤ l then 1 else 0)
    ((Finset.Ico 1 l).sup fun s => root (lin l s) (rhs l s))

theorem closedLE : closed l ≤ k ↔ Pass k l := by
  by_cases hk : l ≤ k
  · obtain ⟨m,hk⟩ := Nat.exists_eq_add_of_le hk
    unfold closed Pass
    rw [hk,Nat.add_le_add_iff_left,max_le_iff,Finset.sup_le_iff]
    simp only [Finset.mem_Ico,rootLE]
    constructor
    · rintro ⟨h,g⟩
      exact ⟨by omega,by split at h <;> omega,fun s hs hs' => (gap rfl hs').mpr (g s ⟨hs,hs'⟩)⟩
    · rintro ⟨_,h,g⟩
      exact ⟨by split <;> omega,fun s hs => (gap rfl hs.2).mp (g s hs.1 hs.2)⟩
  · unfold closed Pass; omega

theorem closedForm (l : ℕ) : K l = closed l :=
  le_antisymm ((firstPass _ _).mp (closedLE.mp le_rfl)) (closedLE.mpr ((firstPass _ _).mpr le_rfl))

theorem gaiser (hl : 3 ≤ l) (b : Bool) :
    IsLeast {u : ℕ | l ≤ u ∧ ∀ k ≥ u, At b k l
      (k^2 + ((l+1)*(l-2)/2+2)*k + l*(l-2))} (closed l) := by
  rw [← closedForm]
  convert firstThreshold hl b using 1
  ext u
  simp only [Set.mem_ofPred_eq]
  constructor
  · exact fun h => ⟨h.1,fun k hk => by rw [formula hl (h.1.trans hk)]; exact h.2 k hk⟩
  · exact fun h => ⟨h.1,fun k hk => by rw [← formula hl (h.1.trans hk)]; exact h.2 k hk⟩

#print axioms closedForm
#print axioms gaiser
end Schur
