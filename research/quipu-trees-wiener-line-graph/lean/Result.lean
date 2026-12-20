import Balance
open Finset
namespace Quipu
def apex (k : ℕ) (j : ℕ) :=
  if j < 2 then j+1 else if j < k+2 then 3 else j-k+2

def family (k t : ℕ) (ht : 2 ≤ t) : Shape where
  n := t+1
  m := k+t
  site := apex k
  inside := by intro j hj; unfold apex; split_ifs <;> omega

variable {k t : ℕ} (hk : 8 ≤ k) (ht : 2 ≤ t)
include hk
lemma counts (i : ℕ) : #((family k t ht).fiber i) =
    if 1 ≤ i ∧ i ≤ t+1 then (if i = 3 then k else 1) else 0 := by
  have mem (j) : j ∈ (family k t ht).fiber i ↔ j < k+t ∧ apex k j = i := by
    rw [Shape.fiber,mem_filter,mem_range]; rfl
  split
  · split
    · have h : (family k t ht).fiber i = Ico 2 (k+2) := by
        ext j; rw [mem,mem_Ico]; unfold apex; split_ifs <;> omega
      rw [h,Nat.card_Ico]; omega
    have h : (family k t ht).fiber i = {if i < 3 then i-1 else i+k-2} := by
      ext j; rw [mem,mem_singleton]; unfold apex; split_ifs <;> omega
    rw [h,card_singleton]
  have h : (family k t ht).fiber i = ∅ := by
    ext j; rw [mem]; simp only [notMem_empty,iff_false]; unfold apex; split_ifs <;> omega
  rw [h,card_empty]

lemma wtval (i : ℕ) :
    (family k t ht).wt i =
    (if 1 ≤ i ∧ i ≤ t+1 then (1:ℤ) else 0) +
      (if i = 3 then (↑((k+1).choose 2):ℤ) - 1 else 0) := by
  unfold Shape.wt; rw [counts hk ht]; split_ifs <;> try omega
  all_goals norm_num

lemma totalval (et : k+t = k.choose 2 + 1) :
    (family k t ht).total = 2 * ((family k t ht).m:ℤ) - 1 := by
  have eq : (range (t+1+2)).filter (fun i => 1 ≤ i ∧ i ≤ t+1) = Ico 1 (t+2) := by
    ext; simp; omega
  have h3 : 3 ∈ range (t+1+2) := by simp; omega
  unfold Shape.total
  simp_rw [wtval hk ht]
  change (∑ i ∈ range (t+1+2), _) = 2 * (↑(k+t):ℤ) - 1
  rw [sum_add_distrib,sum_boole, eq,Nat.card_Ico,sum_ite_eq',if_pos h3,Nat.choose_succ_succ,Nat.choose_one_right]
  rw [show Nat.succ 1 = 2 from rfl]
  omega

lemma diff : (family k t ht).tr 0 - (family k t ht).tr 1 = (family k t ht).total - 2 := by
  let S := family k t ht
  have e0 : S.site 0 = 1 := rfl
  have e1 : S.site 1 = 2 := rfl
  have h (i : ℕ) :
      S.wt i * |(i:ℤ) - S.site 0| - S.wt i * |(i:ℤ)-S.site 1| =
      S.wt i - (if i = 1 then 2 else 0) := by
    rw [e0,e1,← mul_sub]
    by_cases e : 2 ≤ i
    · have u : |(i:ℤ)-↑(1:ℕ)| - |(i:ℤ)-↑(2:ℕ)| = 1 := by simp only [abs_eq_max_neg]; omega
      rw [u,mul_one,if_neg (by omega),sub_zero]
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;>
      norm_num [S,wtval hk ht, show 1 ≤ t+1 by omega]
  unfold Shape.tr Shape.total
  rw [← sum_sub_distrib, sum_congr rfl (fun i _ => h i),sum_sub_distrib,sum_ite_eq',
    if_pos (by rw [mem_range]; change 1 < t+1+2; omega)]

lemma same (j) (lo : 2 ≤ j) (hi : j < 10) :
    (family k t ht).tr j = (family k t ht).tr 2 := by
  have e : (family k t ht).site j = (family k t ht).site 2 := by
    change apex k j = apex k 2
    unfold apex; split_ifs <;> omega
  unfold Shape.tr; rw [e]

def Maximum (T : Tree Point) (D : ℕ) :=
  (∃ x ∈ T.s, #(T.N x) = D) ∧ ∀ x ∈ T.s, #(T.N x) ≤ D

lemma maxval (L : ℕ → ℕ) (ok : (family k t ht).good L) :
    Maximum ((family k t ht).tree L) (k+2) := by
  let S := family k t ht
  refine ⟨⟨spine 3,(S.root L 3).mpr (by change 3 < t+1+2; omega),?_⟩,?_⟩
  · rw [S.degree L ok 3 (by decide) (by change 3 ≤ t+1; omega), counts hk ht]
    split_ifs <;> omega
  intro x hx
  rcases (S.mem L x).mp hx with ⟨i,hi,rfl⟩|⟨j,_,u,_,rfl⟩
  · by_cases e : 1 ≤ i ∧ i ≤ S.n
    · rw [S.degree L ok i e.1 e.2, counts hk ht]; split_ifs <;> omega
    exact le_trans (S.smallEnd L i e hi).1 (by omega)
  exact le_trans (S.smallArm L j u) (by omega)

omit hk in
/-- For each requested maximum at least ten, in one fixed shape,
    all movable lengths can be made arbitrarily large together. -/
theorem prescribed (D : ℕ) (hd : 10 ≤ D) :
    ∃ S : Shape, (∀ i, 1 ≤ i → i ≤ S.n → (S.fiber i).Nonempty) ∧
    ∀ M : ℕ, ∃ L : ℕ → ℕ, (∀ j < S.m, M < L j) ∧
      Maximum (S.tree L) D ∧ (S.tree L).W2 = (S.tree L).W := by
  let k := D-2
  have hk : 8 ≤ k := by unfold k; omega
  let t := k.choose 2 + 1 - k
  have g : k+1 ≤ k.choose 2 := by
    rw [Nat.choose_two_right]
    have : 2*(k+1) ≤ k * (k-1) := by
      rw [Nat.mul_sub_left_distrib, Nat.le_sub_iff_add_le] <;> nlinarith
    omega
  have ht : 2 ≤ t := by unfold t; omega
  have et : k+t = k.choose 2 + 1 := by unfold t; omega
  let S := family k t ht
  refine ⟨S,?_,?_⟩
  · intro i h1 h2
    change i ≤ t+1 at h2
    rw [← card_pos,counts hk ht]; split_ifs <;> omega
  intro M
  have m : 10 ≤ S.m := by change 10 ≤ k+t; omega
  obtain ⟨L,hL,p⟩ := balance S.m m S.total (S.n+1) S.constTerm S.tr
    (totalval hk ht et) (diff hk ht) (same hk ht) M
  have ok : S.good L := fun j _ => lt_of_le_of_lt (Nat.zero_le M) (hL j)
  refine ⟨L,fun j _ => hL j,?_,sub_eq_zero.mp ((S.equation L ok).trans p)⟩
  have ed : k+2 = D := by unfold k; omega
  exact ed ▸ maxval hk ht L ok

#print axioms Tree.original
#print axioms Tree.quadratic
#print axioms prescribed
end Quipu
