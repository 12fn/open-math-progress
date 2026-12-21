import Matching

namespace Star
noncomputable section
open Finset
def M (a b c : ℕ) : ℕ := (a+1)*(b+1)*(c+1)+1
def P (b c : ℕ) : ℕ := (b+1)*(c+1)

instance matchFinite (a b c : ℕ) : Fintype {m // Perfect a b c m} :=
  Fintype.ofEquiv _ (encoding a b c)

theorem count (a b c : ℕ) : Fintype.card {m // Perfect a b c m} = M a b c := by
  rw [← Fintype.card_congr (encoding a b c)]
  simp [Code, M, mul_assoc]

def occurrences (a b c : ℕ) (e : Triple → ℕ) :=
  ∑ m : {m // Perfect a b c m}, e m.val

def prob (a b c : ℕ) (e : Triple → ℕ) : ℝ :=
  (occurrences a b c e : ℝ) / (Fintype.card {m // Perfect a b c m} : ℝ)

lemma byCode (a b c : ℕ) (e : Triple → ℕ) :
    occurrences a b c e = e (skip,skip,skip) +
      ∑ i : Fin (a+1), ∑ j : Fin (b+1), ∑ k : Fin (c+1), e (pick i.val,pick j.val,pick k.val) := by
  unfold occurrences
  rw [← Equiv.sum_comp (encoding a b c), Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

def first (m : Triple) := m.1
def second (m : Triple) := m.2.1
def third (m : Triple) := m.2.2

def marginal (a b c h p : ℕ) (arm : Triple → Marks) : Prop :=
  ∀ f : Marks → ℕ, occurrences a b c (fun m => f (arm m)) =
    f skip + (∑ i : Fin (h+1), f (pick i.val))*p

theorem margins (a b c : ℕ) :
    marginal a b c a (P b c) first ∧ marginal a b c b (P a c) second ∧
    marginal a b c c (P a b) third := by
  refine ⟨?_,?_,?_⟩ <;> intro f <;> rw [byCode] <;>
    simp only [first,second,third,P,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
      ← Finset.mul_sum] <;> ring

theorem row_agree {h : ℕ} {m : Marks} (hm : Legal h m) : m.x = m.y := by
  rcases classify hm with rfl | ⟨i,rfl⟩ <;> rfl

def empirical (a b c : ℕ) (arm : Triple → Marks) : Weight :=
  ⟨fun k => if k%2=0 then prob a b c (fun m => (arm m).r (k/2)) else 0,
   fun k =>
     let x := prob a b c (fun m => (arm m).x (k/2+1))
     if k%2=0 then x else 1-x⟩

def weights (h p N : ℕ) : Weight :=
  ⟨fun k => if k%2=0 then (if k/2 ≤ h then (p : ℝ)/N else 0) else 0,
   fun k =>
     let x := ((1+(h-k/2)*p : ℕ) : ℝ)/N
     if k%2=0 then x else 1-x⟩

variable {a b c h p : ℕ} {arm : Triple → Marks}

lemma rung_count (h i : ℕ) :
    (∑ j : Fin (h+1), (pick j.val).r i) = if i ≤ h then 1 else 0 := by
  by_cases hi : i ≤ h
  · let x : Fin (h+1) := ⟨i,by omega⟩
    have eq (j : Fin (h+1)) : (pick j.val).r i = if x=j then 1 else 0 := by
      simp [pick,Fin.ext_iff,x]
    simp [eq,hi]
  · have hn (j : Fin (h+1)) : i ≠ j.val := by omega
    simp [pick,hn,hi]

lemma edge_count (h i : ℕ) :
    (∑ j : Fin (h+1), (pick j.val).x (i+1)) = h-i := by
  by_cases hi : i ≤ h
  · let x : Fin (h+1) := ⟨i,by omega⟩
    have eq (j : Fin (h+1)) : (pick j.val).x (i+1) = if x<j then 1 else 0 := by
      simp [pick,Fin.lt_def,x,Nat.succ_le_iff]
    simp only [eq,sum_boole,Nat.cast_id]
    rw [show univ.filter (fun j => x<j) = Ioi x by ext; simp,Fin.card_Ioi]
    simp [x]
  · have hn (j : Fin (h+1)) : ¬i+1 ≤ j.val := by omega
    simp [pick,hn,Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hi)]

theorem order_formula (m : marginal a b c h p arm) :
    empirical a b c arm = weights h p (M a b c) := by
  have he (i : ℕ) : occurrences a b c (fun v => (arm v).x (i+1)) = 1+(h-i)*p :=
    (m (fun v => v.x (i+1))).trans (by rw [edge_count]; rfl)
  have hr (i : ℕ) : occurrences a b c (fun v => (arm v).r i) = (if i ≤ h then 1 else 0)*p :=
    (m (fun v => v.r i)).trans (by rw [rung_count]; exact zero_add _)
  unfold empirical weights prob
  congr 1
  · funext k
    simp only [count,hr]
    split_ifs <;> simp
  · funext k
    simp only [count,he]

theorem join_order (m : marginal a b c h p arm) :
    prob a b c (fun v => (arm v).x (h+1)) = 1 / (M a b c : ℝ) := by
  unfold prob
  rw [count,m (fun v => v.x (h+1))]
  simp [edge_count,skip]

lemma weights_pos (hp : 0 < p) (N : ℕ) (eq : N = (h+1)*p+1) :
    Pos (weights h p N) (2*h) := by
  have hn : 0 < N := by omega
  have hnr : 0 < (N : ℝ) := by positivity
  constructor
  · simp [weights,div_pos (show 0 < (p : ℝ) by positivity) hnr]
  · intro i hi
    simp only [weights]
    split_ifs <;> positivity
  · intro i hi
    simp only [weights]
    split
    · positivity
    · have hs : (h-i/2)*p < (h+1)*p := Nat.mul_lt_mul_of_pos_right (by omega) hp
      have hl : 1+(h-i/2)*p < N := by omega
      exact sub_pos.mpr ((div_lt_one hnr).mpr (by exact_mod_cast hl))

end
end Star
