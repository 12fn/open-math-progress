import Bounds
namespace Rainbow
variable {k t w p c : ℕ}
abbrev Steps (k : ℕ) := List (State k × State k)
instance (s b v : State k) : Decidable (Valid s b v) := by unfold Valid; infer_instance

def runOK (s : State k) (y : State k) : Steps k → Bool
  | [] => decide (∀ r, s r = y r)
  | (b,v)::l => decide (Valid s b v) && runOK b y l
def price : Steps k → ℕ
  | [] => 0
  | (b,v)::l => bill b v + price l

theorem witness {s b : State k} (l : Steps k) (h : runOK s b l = true)
    (n : l.length = t) (e : price l = w) : Walk t s b w := by
  subst t w
  induction l generalizing s with
  | nil =>
    simp [runOK] at h
    exact ⟨funext h,rfl⟩
  | cons a l ih =>
    rcases a with ⟨z,v⟩
    simp only [runOK,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [List.length_cons,Walk]
    exact ⟨_,_,_,⟨v,h.1,rfl⟩,ih h.2,rfl⟩

def Repeatable (k t w p c : ℕ) :=
  ∃ s : State k, Walk p s s c ∧ Walk t s (rot s) w

theorem pump {F : ℕ → ℕ} (hp : 0 < p)
    (rec : ∀ t, 4 ≤ t → F (t+p) = F t + c)
    (base : ∀ i : Fin p, Repeatable k (4+i.val) (F (4+i.val)) p c)
    (ht : 4 ≤ t) : Repeatable k t (F t) p c := by
  induction t using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 4+p
    · have g := base ⟨n-4,by omega⟩
      simpa only [show 4+(n-4) = n by omega] using g
    obtain ⟨s,l,b⟩ := ih (n-p) (by omega) (by omega)
    refine ⟨s,l,?_⟩
    have e : F n = F (n-p)+c := by rw [← rec _ (by omega),Nat.sub_add_cancel (by omega)]
    rw [e,show n = p+(n-p) by omega] -- only the length needs rewriting
    rw [walk_split,show p+(n-p)-p = n-p by omega]
    exact ⟨s,c,F (n-p),l,b,by omega⟩
end Rainbow
