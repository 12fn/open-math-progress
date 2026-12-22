import Tube
namespace Tube.Ordered

-- Nonempty list of centers numbered 0 through k. The layers are 0 through N.
variable (L N k : ℕ) (p : ℕ → ℕ) (a : ℕ → Site)

def Separated := ∀ i j, i < j → j ≤ k → p i + L < p j + d (a i) (a j)
def Dominating := ∀ t, t ≤ N → ∀ u : Site, ∃ i, i ≤ k ∧
    diff t (p i) + d (a i) u ≤ L

def Local :=
  (∀ u, p 0 + d (a 0) u ≤ L) ∧
  (∀ u, N + d (a k) u ≤ p k + L) ∧
  (∀ i, i < k → p i + L < p (i+1) + d (a i) (a (i+1))) ∧
  (∀ i, i < k → ∀ u, p (i+1) + d (a i) u + d (a (i+1)) u ≤ p i + 2*L + 1)

lemma diam (x y : Site) : d x y ≤ 4 := by
  unfold d diff
  omega

lemma bracket (t : ℕ) (h : p 0 ≤ t) (b : t < p k) :
    ∃ i, i < k ∧ p i ≤ t ∧ t < p (i+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases g : p k ≤ t
    · exact ⟨k,by omega,g,b⟩
    obtain ⟨i,hi,hh,hh'⟩ := ih (by omega)
    exact ⟨i,by omega,hh,hh'⟩

theorem characterization (big : 7 ≤ L)
    (inside : ∀ i, i ≤ k → p i ≤ N)
    (sorted : ∀ i j, i < j → j ≤ k → p i < p j) :
    Separated L k p a ∧ Dominating L N k p a ↔ Local L N k p a := by
  unfold Dominating diff
  constructor
  · rintro ⟨sep,cov⟩
    have far (i j : ℕ) (h : i<j) (b : j≤k) : p i + 4 ≤ p j := by
      have := sep i j h b
      have := diam (a i) (a j)
      omega
    refine ⟨?_,?_,fun i h => sep i (i+1) (by omega) h,?_⟩
    · intro u
      obtain ⟨i,b,h⟩ := cov 0 (Nat.zero_le _) u
      by_cases e : i=0
      · subst i; omega
      have := far 0 i (by omega) b
      have := diam (a 0) u
      omega
    · intro u
      obtain ⟨i,b,h⟩ := cov N le_rfl u
      by_cases e : i=k
      · subst i; omega
      have := far i k (by omega) le_rfl
      have := diam (a k) u
      omega
    · intro i hi u
      let t := p i + L - d (a i) u + 1
      have di := diam (a i) u
      have dj := diam (a (i+1)) u
      by_cases ht : t ≤ p (i+1)
      · obtain ⟨j,b,h⟩ := cov t (ht.trans (inside _ hi)) u
        by_cases e : j=i
        · subst j; omega
        by_cases e' : j=i+1
        · subst j; omega
        by_cases f : j<i
        · have := far j i f (by omega)
          omega
        have := far (i+1) j (by omega) b
        omega
      · omega
  · rintro ⟨left,right,low,high⟩
    constructor
    · intro i j hij hj
      by_cases e : j=i+1
      · subst j; exact low i hj
      have h := low i (by omega)
      have g := low (i+1) (by omega)
      rw [show i+1+1=i+2 by omega] at g
      have := diam (a i) (a (i+1))
      have := diam (a (i+1)) (a (i+2))
      have z : p (i+2) ≤ p j := by
        by_cases e' : j=i+2
        · subst j; exact le_rfl
        exact (sorted (i+2) j (by omega) hj).le
      omega
    · intro t ht u
      by_cases b : t ≤ p 0
      · have := left u
        exact ⟨0,Nat.zero_le _,by omega⟩
      by_cases c : p k ≤ t
      · have := right u
        exact ⟨k,le_rfl,by omega⟩
      obtain ⟨i,hi,h,g⟩ := bracket k p t (by omega) (by omega)
      have := high i hi u
      by_cases f : t - p i + d (a i) u ≤ L
      · exact ⟨i,by omega,by omega⟩
      exact ⟨i+1,hi,by omega⟩

#print axioms characterization
end Tube.Ordered
