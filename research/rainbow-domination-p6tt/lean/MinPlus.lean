import Trace

/-!
The entries below are represented by their upper sets of natural budgets.
Infinity is the empty set. Min-plus minimum is union, and addition is
convolution over all ways of splitting the budget. This representation
also handles rows with no feasible transition.
-/
namespace Rainbow
namespace MinPlus
variable {k n m t w K p c : ℕ}
abbrev Matrix (k : ℕ) := State k → State k → ℕ → Prop
def T (k : ℕ) : Matrix k := fun s b w => ∃ j ≤ w, Edge s b j
def mul (A B : Matrix k) : Matrix k :=
  fun s b w => ∃ x i j, A s x i ∧ B x b j ∧ i+j = w
def power (k : ℕ) : ℕ → Matrix k
  | 0 => fun s b _ => s = b
  | n+1 => mul (T k) (power k n)

def addCost (c : ℕ) (A : Matrix k) : Matrix k :=
  fun s b w => ∃ i, A s b i ∧ w = i+c
def twisted (A : Matrix k) (w : ℕ) := ∃ s, A s (rot s) w

theorem power_iff {s b : State k} :
    power k n s b w ↔ ∃ j ≤ w, Walk n s b j := by
  induction n generalizing s w with
  | zero => simp [power,Walk]
  | succ n ih =>
    rw [power,mul]
    constructor
    · rintro ⟨x,i,j,⟨a,ha,e⟩,g,rfl⟩
      obtain ⟨d,hd,l⟩ := ih.mp g
      exact ⟨a+d,by omega,by rw [Walk]; exact ⟨x,a,d,e,l,rfl⟩⟩
    · rintro ⟨a,ha,g⟩
      rw [Walk] at g
      obtain ⟨x,i,j,e,l,rfl⟩ := g
      exact ⟨x,i,w-i,⟨i,le_rfl,e⟩,ih.mpr ⟨j,by omega,l⟩,by omega⟩

theorem lemma1 [NeZero t] (hk : k = 2 ∨ k = 3) :
    twisted (power k t) w ↔ ∃ j ≤ w, Achieves k (P (6*t) t) j := by
  simp only [twisted,power_iff,Rainbow.lemma1 hk,Trace]
  exact ⟨fun ⟨s,j,h,l⟩ => ⟨j,h,s,l⟩,fun ⟨j,h,s,l⟩ => ⟨s,j,h,l⟩⟩

theorem gamma_trace [NeZero t] (hk : k = 2 ∨ k = 3) :
    gamma k (P (6*t) t) ≤ w ↔ twisted (power k t) w := by
  classical
  let f : Vertex (6*t) → Hue k := fun _ => ⟨1,by omega⟩
  have a : ∃ j, Achieves k (P (6*t) t) j := ⟨_,f,by intro x e; simp [f] at e,rfl⟩
  rw [gamma,dif_pos a,lemma1 hk]
  exact ⟨fun h => ⟨_,h,Nat.find_spec a⟩, fun ⟨_,h,g⟩ => le_trans (Nat.find_min' a g) h⟩

theorem lemma2 (cert : power k (K+p) = addCost c (power k K)) (h : K ≤ m) :
    power k (m+p) = addCost c (power k m) := by
  induction m, h using Nat.le_induction with
  | base => exact cert
  | succ n _ ih =>
    rw [Nat.succ_add,power,ih,power]
    funext s b w
    apply propext
    constructor
    · rintro ⟨x,i,j,g,⟨d,l,rfl⟩,rfl⟩
      exact ⟨i+d,⟨x,i,d,g,l,rfl⟩,by omega⟩
    · rintro ⟨j,⟨x,i,d,g,l,rfl⟩,rfl⟩
      exact ⟨x,i,d+c,g,⟨d,l,rfl⟩,by omega⟩

theorem periodic_gamma [NeZero t] [NeZero (t+p)] (hk : k = 2 ∨ k = 3)
    (cert : power k (K+p) = addCost c (power k K)) (ht : K ≤ t) :
    gamma k (P (6*(t+p)) (t+p)) = gamma k (P (6*t) t) + c := by
  have eq (i : ℕ) : gamma k (P (6*(t+p)) (t+p)) ≤ i ↔ gamma k (P (6*t) t) + c ≤ i := by
    rw [gamma_trace hk,lemma2 cert ht]
    constructor
    · rintro ⟨s,j,h,rfl⟩
      exact Nat.add_le_add_right ((gamma_trace hk).mpr ⟨s,h⟩) _
    · intro h
      obtain ⟨s,g⟩ := (gamma_trace hk).mp (show gamma k (P (6*t) t) ≤ i-c by omega)
      exact ⟨s,i-c,g,by omega⟩
  exact le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)
end MinPlus
end Rainbow
