import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite induction of §§4–5 in logarithmic coordinates.
u = -log_K ρ, v = -log_K σ, r = η log_b R.
An ordinary descent increases the deficit by at most l = log_K 8.
-/
namespace Descent

def Wide (s w j : ℕ) := (j-1) % s < w

/-- A run of w wide levels starting at some depth h in [m,m+s). -/
theorem window {m s w i : ℕ} (sp : 0 < s) (ws : w ≤ s) (room : m+s+w ≤ i) :
    ∃ h, m ≤ h ∧ h < m+s ∧ ∀ k < w, Wide s w (i-(h+k)) := by
  let x := i-m-w
  have eq : x = i-m-w := rfl
  have decomp := Nat.mod_add_div x s
  have rem := Nat.mod_lt x sp
  refine ⟨m + x % s, by omega, by omega, ?_⟩
  intro k hk
  unfold Wide
  have e : i-(m+x%s+k)-1 = s*(x/s)+(w-k-1) := by omega
  rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (show w-k-1 < s by omega)]
  omega

/-- The local steps cannot persist up to the required depth. -/
theorem noTrace {d i m s w : ℕ} {a l η u : ℝ} (id : i ≤ d)
    (sp : 0 < s) (ws : w ≤ s) (lp : 0 ≤ l) (ap : 0 ≤ a)
    (large : (a+l)*d < η*w) (bud : u ≤ a*((d:ℝ)-i))
    (S : ℕ → ℝ → Prop)
    (start : S 0 u)
    (valid : ∀ n v, S n v → n < i ∧ 0 ≤ v)
    (step : ∀ n v, S n v → n < m+s+w → v ≤ u+l*n →
         ∃ v', S (n+1) v' ∧ v' ≤ v+l ∧ (m ≤ n → Wide s w (i-n) → v' ≤ v-η)) :
    False := by
  have reach (n : ℕ) (hn : n ≤ m+s+w) : ∃ v, S n v ∧ v ≤ u+l*n := by
    induction n with
    | zero => exact ⟨u,start,by simp⟩
    | succ n ih =>
      obtain ⟨v,hv,le⟩ := ih (by omega)
      obtain ⟨v',hv',le',_⟩ := step n v hv (by omega) le
      refine ⟨v',hv',?_⟩
      rw [Nat.cast_succ]
      linarith
  obtain ⟨z,hz,_⟩ := reach (m+s+w) le_rfl
  have room := (valid _ _ hz).1
  obtain ⟨h,lo,hi,run⟩ := window sp ws room.le
  obtain ⟨v,hv,bnd⟩ := reach h (by omega)
  have gain (k : ℕ) (hk : k ≤ w) :
      ∃ y, S (h+k) y ∧ y ≤ u+l*↑(h+k) ∧ y ≤ v-η*k := by
    induction k with
    | zero => exact ⟨v,by simpa,by simpa,by simp⟩
    | succ k ih =>
      obtain ⟨y,hy,b,save⟩ := ih (by omega)
      obtain ⟨y',hy',b',g⟩ := step (h+k) y hy (by omega) b
      have better := g (by omega) (run k (by omega))
      refine ⟨y',hy',?_,?_⟩
      · rw [Nat.add_succ, Nat.cast_succ]
        linarith
      · rw [Nat.cast_succ]
        linarith
  obtain ⟨y,hy,_,g⟩ := gain w le_rfl
  have pos := (valid _ _ hy).2
  have ai : 0 ≤ a*i := mul_nonneg ap (Nat.cast_nonneg _)
  have hd : (h:ℝ) ≤ d := Nat.cast_le.mpr (by omega)
  linarith [mul_le_mul_of_nonneg_left hd lp]

/-- The shallow cutoff protects the density invariant. -/
noncomputable def cut (a : ℝ) (n : ℕ) := min 3 (a*(n+1)/2)

lemma enough {a l u v : ℝ} {i d n : ℕ} (ap : 0 ≤ a) (small : 2*l ≤ a)
    (ni : n < i) (bud : u ≤ a*((d:ℝ)-i)) (vle : v ≤ u+l*n) :
    v + cut a n ≤ a*((d:ℝ)-↑(i-n-1)) := by
  have f := mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α:=ℝ) n)
  rw [Nat.cast_sub (by omega : 1 ≤ i-n),Nat.cast_one,Nat.cast_sub ni.le]
  unfold cut
  linarith [min_le_right (3:ℝ) (a*(n+1)/2)]

#print axioms Descent.noTrace
#print axioms Descent.enough
end Descent

namespace Descent

abbrev Instances := ℕ → ℝ → ℝ → Prop

/-- The ordinary concentration or disjoint selection step. For selection
take a child with the smallest score among the agreeing row indices. -/
def Direct (I : Instances) (a η : ℝ) (i : ℕ) (u r : ℝ) :=
  ∃ v z, I (i-1) v z ∧ ((v ≤ u-η ∧ z ≤ r) ∨ (v ≤ u+a ∧ z+η+a ≤ r))

/-- A supposed failure of placement. At positive depth n, states record
the fixed partition and the bound (9). If (11) fails a smaller comparison
is exhibited, otherwise we can continue with some retained labels. -/
def Obstruction (I : Instances) (a l η : ℝ) (m s w i : ℕ) (u : ℝ) :=
  ∃ S : ℕ → ℝ → Prop, S 0 u ∧ (∀ n v, S n v → n < i ∧ 0 ≤ v) ∧
    ∀ n v, S n v → n < m+s+w → v ≤ u+l*n →
      (∃ y z, I (i-n-1) y z ∧ y ≤ v + cut a n ∧ z < η*↑(i-n-1) - v - 3) ∨
      (∃ v', S (n+1) v' ∧ v' ≤ v+l ∧ (m ≤ n → Wide s w (i-n) → v' ≤ v-η))

/-- Abstract finite density induction (6), including the internal descent. -/
theorem density {d m s w : ℕ} {a l η : ℝ} (sp : 0 < s) (ws : w ≤ s)
    (lp : 0 ≤ l) (small : 2*l ≤ a) (ep : 0 ≤ η) (large : (a+l)*d < η*w)
    (I : Instances)
    (leaf : ∀ u r, I 0 u r → 0 ≤ u+r)
    (cases : ∀ i u r, I i u r → 0 < i → i ≤ d → u ≤ a*((d:ℝ)-i) → r < η*i-u →
            Direct I a η i u r ∨ Obstruction I a l η m s w i u)
    (i : ℕ) (u r : ℝ) (hi : I i u r) (id : i ≤ d) (bud : u ≤ a*((d:ℝ)-i)) :
    η*i-u ≤ r := by
  have ap : 0 ≤ a := by linarith
  induction i using Nat.strong_induction_on generalizing u r with
  | h i ih =>
    by_cases ip : 0 < i
    · by_contra! bad
      rcases cases i u r hi ip id bud bad with ⟨v,z,child,choice⟩ | ⟨S,start,valid,step⟩
      · have vb : v ≤ a*((d:ℝ)-↑(i-1)) := by
          rw [Nat.cast_sub ip, Nat.cast_one]
          rcases choice with c|c <;> linarith [c.1]
        have g := ih (i-1) (by omega) v z child (by omega) vb
        rw [Nat.cast_sub ip, Nat.cast_one] at g
        rcases choice with ⟨f,h⟩|⟨f,h⟩ <;> linarith
      · apply noTrace id sp ws lp ap large bud S start valid
        intro n v st hn b
        rcases step n v st hn b with ⟨y,z,child,limit,low⟩|go
        · have ni := (valid _ _ st).1
          have yb := limit.trans (enough ap small ni bud b)
          have g := ih (i-n-1) (by omega) y z child (by omega) yb
          have c : cut a n ≤ 3 := min_le_left _ _
          linarith
        · exact go
    · have e : i = 0 := by omega
      subst i
      rw [Nat.cast_zero,mul_zero]
      linarith [leaf _ _ hi]

#print axioms Descent.density
end Descent
