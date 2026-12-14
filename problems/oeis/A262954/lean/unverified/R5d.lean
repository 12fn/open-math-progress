import R5c
open OMA.S_oeis_a262954
namespace A262954
namespace LiveSum
open Finset Sift SplitSieve
open Straight hiding pool scale
open RedLog (mu pool mem_pool pool_sub factors negRate rate)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M D : ℕ} {A B S T d e : Finset ℕ}
open Moments (ordered initials initials_mem separate)
variable {R : Finset (Finset ℕ)} {L : ℝ}

def heads (S B : Finset ℕ) := S.filter fun p => ∀ q ∈ B, p < q

theorem heads_mem : A ⊆ heads S B ↔ A ⊆ S ∧ ordered A B := by
  simp only [subset_iff,heads,mem_filter,ordered]
  grind

theorem front_desc (hs : S ⊆ pool Z M) (hb : B ⊆ S)
    (ha : A ∈ front (row S X k) B) :
    front (row S X k) B = row (heads S B) (X / modulus B) A.card := by
  obtain ⟨ha,hoA,he⟩ := front_mem.mp ha
  have hv := mod_val ((hb.trans hs).trans (pool_sub ..))
  have hc : A.card + B.card = k := by
    rw [← card_union_of_disjoint (Moments.ordered_disjoint hoA)]
    exact (row_mem.mp he).2.2
  ext d
  rw [front_mem,row_mem,row_mem,heads_mem,Nat.le_div_iff_mul_le hv]
  have ht := card_pos.mpr ha
  have hu (ho : ordered d B) :
      modulus (d ∪ B) = modulus d * modulus B ∧ (d ∪ B).card = d.card + B.card :=
    ⟨prod_union (Moments.ordered_disjoint ho),card_union_of_disjoint (Moments.ordered_disjoint ho)⟩
  constructor
  · rintro ⟨hd,ho,hu',hl,hk⟩
    rw [(hu ho).1] at hl
    rw [(hu ho).2] at hk
    exact ⟨⟨subset_union_left.trans hu',ho⟩,hl,by omega⟩
  rintro ⟨⟨hd,ho⟩,hl,hk⟩
  rw [(hu ho).1,(hu ho).2]
  exact ⟨card_pos.mp (hk.symm ▸ ht),ho,union_subset hd hb,hl,by omega⟩


def reserve (K : ℕ) := K * Real.exp (4*((K:ℝ)+7))

def due (H Z K n : ℕ) := (live n Z H).card * RedCut.floorWeight K / 2

theorem reserve_pos (hk : 0 < K) : 0 < reserve K :=
  mul_pos (by exact_mod_cast hk) (Real.exp_pos _)

theorem due_one (g : Setup n H Z K) : 1 ≤ due H Z K n := by
  unfold due
  linarith only [g.large]

theorem select_term (g : Setup n H Z K) (hs : S ⊆ pool Z (8*n+1))
    (ht : due H Z K n ≤ K * discrepancy n X k S (live n Z H)) :
    ∃ B ⊆ S, ∃ A ∈ front (row S X k) B, due H Z K n ≤ reserve K *
      ((-1:ℝ)^k * ∑ d ∈ row (heads S B) (X/modulus B) A.card, swing n (live n Z H) d) := by
  have he : row S X k ⊆ S.powerset := fun d hd => mem_powerset.mpr (row_mem.mp hd).1
  let T := live n Z H
  let f := fun B => (K:ℝ) * ((-1:ℝ)^k * ∑ A ∈ front (row S X k) B, swing n T A)
  have h : due H Z K n ≤ ∑ B ∈ S.powerset, w (rate n) B * f B := by
    apply ht.trans
    refine le_of_eq ?_
    rw [discrepancy,← mul_assoc,mul_sum,err_front he n T (fun _ => (K:ℝ)*(-1:ℝ)^k)]
    simp only [f,← mul_sum,← mul_assoc]
  obtain ⟨B,hB,hp,hu⟩ := select_suffix hs (by omega) g.upper g.fine
    (lt_of_lt_of_le (by norm_num) (due_one g)) h
  have hh : (front (row S X k) B).Nonempty := by
    by_contra! hf
    simp [f,hf] at hp
  obtain ⟨A,hA⟩ := hh
  refine ⟨B,hB,A,hA,?_⟩
  rw [← front_desc hs hB hA,reserve,mul_comm (K:ℝ),mul_assoc]
  exact hu


theorem swing_gap (g : Setup n H Z K) (hs : RedCut.Covers n Z S)
    (hx : 0 < X) (hu : X ≤ 8*n+1) (he : (8*n+1)/(Z+1) ≤ X) (hf : ¬GoalAt n) :
    ∃ k ∈ Icc 1 K, ∃ B ⊆ S, ∃ m ∈ Icc 1 k, m+B.card=k ∧
      due H Z K n ≤ reserve K *
        ((-1:ℝ)^k * ∑ d ∈ row (heads S B) (X/modulus B) m, swing n (live n Z H) d) := by
  obtain ⟨k,hk,ht⟩ := degree_gap g hs hx hu he hf
  obtain ⟨B,hB,A,hA,hl⟩ := select_term g hs.2 ht
  obtain ⟨ha,ho,hd⟩ := front_mem.mp hA
  have hc := (row_mem.mp hd).2.2
  rw [card_union_of_disjoint (Moments.ordered_disjoint ho)] at hc
  exact ⟨k,hk,B,hB,A.card,mem_Icc.mpr ⟨card_pos.mpr ha,by omega⟩,hc,hl⟩

end
end LiveSum


end A262954
