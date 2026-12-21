import Response
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Star
noncomputable section

/- At even column 2i counted from the tip, x (i+1), y (i+1) record
   the two inward rail edges (at i=h the two joins). On each rail
   the complementary edge at the odd column is forced. -/
@[ext] structure Marks where
  x : ℕ → ℕ
  y : ℕ → ℕ
  r : ℕ → ℕ

structure Legal (h : ℕ) (m : Marks) : Prop where
  tipX : m.x 0 = 1
  tipY : m.y 0 = 1
  coverX : ∀ i, m.x (i+1) + m.r i = m.x i
  coverY : ∀ i, m.y (i+1) + m.r i = m.y i
  stop : ∀ i, h < i → m.r i = 0

def skip : Marks := ⟨fun _ => 1, fun _ => 1, fun _ => 0⟩
def pick (j : ℕ) : Marks :=
  ⟨fun i => if i ≤ j then 1 else 0, fun i => if i ≤ j then 1 else 0,
    fun i => if i=j then 1 else 0⟩

lemma legal_skip (h : ℕ) : Legal h skip := by
  constructor <;> simp [skip]

lemma legal_pick {h j : ℕ} (hj : j ≤ h) : Legal h (pick j) := by
  constructor <;> simp [pick] <;> intros <;> (try split_ifs) <;> omega

lemma decreasing (x r : ℕ → ℕ) (hc : ∀ i, x (i+1) + r i = x i) :
    Antitone x := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => have := hc n; omega

lemma shape (x r : ℕ → ℕ) (h0 : x 0 = 1) (hc : ∀ i, x (i+1) + r i = x i)
    (j : ℕ) (hj : r j ≠ 0) : x = fun i => if i ≤ j then 1 else 0 := by
  have ha := decreasing x r hc
  have h1 := ha (Nat.zero_le j)
  have h2 := hc j
  funext i
  split
  · next h => have := ha h; have := ha (Nat.zero_le i); omega
  · next h => have := ha (show j+1 ≤ i by omega); omega

theorem classify {h : ℕ} {m : Marks} (hm : Legal h m) :
    m = skip ∨ ∃ j : Fin (h+1), m = pick j.val := by
  by_cases hs : ∃ j, m.r j ≠ 0
  · obtain ⟨j,hj⟩ := hs
    have hx := shape _ _ hm.tipX hm.coverX j hj
    have hy := shape _ _ hm.tipY hm.coverY j hj
    refine Or.inr ⟨⟨j,by by_contra! hh; exact hj (hm.stop j (by omega))⟩,
      Marks.ext hx hy ?_⟩
    funext i
    have := hm.coverX i
    rw [hx] at this
    dsimp only at this
    simp only [pick]
    split_ifs at * <;> omega
  · push Not at hs
    refine Or.inl (Marks.ext ?_ ?_ (funext hs))
    · funext i
      induction i with
      | zero => exact hm.tipX
      | succ i ih => simpa [hs,skip] using (hm.coverX i).trans ih
    · funext i
      induction i with
      | zero => exact hm.tipY
      | succ i ih => simpa [hs,skip] using (hm.coverY i).trans ih

abbrev Triple := Marks × Marks × Marks
abbrev Code (a b c : ℕ) := Option (Fin (a+1) × Fin (b+1) × Fin (c+1))

structure Perfect (a b c : ℕ) (m : Triple) : Prop where
  A : Legal a m.1
  B : Legal b m.2.1
  C : Legal c m.2.2
  AB : m.1.y (a+1) = m.2.1.x (b+1)
  BC : m.2.1.y (b+1) = m.2.2.x (c+1)
  CA : m.2.2.y (c+1) = m.1.x (a+1)

variable {a b c : ℕ}
def decode : Code a b c → Triple
  | none => (skip,skip,skip)
  | some (i,j,k) => (pick i.val,pick j.val,pick k.val)

theorem decoded (d : Code a b c) : Perfect a b c (decode d) := by
  match d with
  | none => exact ⟨legal_skip _,legal_skip _,legal_skip _,rfl,rfl,rfl⟩
  | some (i,j,k) =>
    refine ⟨legal_pick (Nat.le_of_lt_succ i.isLt),legal_pick (Nat.le_of_lt_succ j.isLt),
       legal_pick (Nat.le_of_lt_succ k.isLt),?_,?_,?_⟩ <;>
       simp [decode,pick,not_le.mpr i.isLt,not_le.mpr j.isLt,not_le.mpr k.isLt]

lemma pick_inj {i j : ℕ} (h : pick i = pick j) : i = j := by
  have := congrArg (fun m => m.r i) h
  simpa [pick] using this

theorem decode_inj : Function.Injective (decode (a:=a) (b:=b) (c:=c)) := by
  intro d e he
  match d,e with
  | none,none => rfl
  | none,some (i,j,k) =>
    have := congrArg (fun m => m.1.r i.val) he
    simp [decode,skip,pick] at this
  | some (i,j,k),none =>
    have := congrArg (fun m => m.1.r i.val) he
    simp [decode,skip,pick] at this
  | some (i,j,k),some (l,s,t) =>
    simp only [decode, Prod.mk.injEq] at he
    rw [Fin.ext (pick_inj he.1),Fin.ext (pick_inj he.2.1),Fin.ext (pick_inj he.2.2)]

theorem decode_surj {m : Triple} (h : Perfect a b c m) :
    ∃ d : Code a b c, decode d = m := by
  obtain ⟨x,y,z⟩ := m
  obtain ⟨ha,hb,hc,hab,hbc,hca⟩ := h
  dsimp at *
  rcases classify ha with rfl | ⟨i,rfl⟩ <;> rcases classify hb with rfl | ⟨j,rfl⟩ <;>
    rcases classify hc with rfl | ⟨k,rfl⟩
  · exact ⟨none,rfl⟩
  all_goals try exact ⟨some (i,j,k),rfl⟩
  all_goals simp [skip,pick] at hab hbc hca

def encoding (a b c : ℕ) : Code a b c ≃ {m // Perfect a b c m} :=
  Equiv.ofBijective (fun d => ⟨decode d, decoded d⟩)
    ⟨fun _ _ h => decode_inj (congrArg Subtype.val h), by
      rintro ⟨m,h⟩
      obtain ⟨d,rfl⟩ := decode_surj h
      exact ⟨d,rfl⟩⟩

end
end Star
