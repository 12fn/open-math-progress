import R5d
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

def prev (S : Finset ℕ) (X m p : ℕ) :=
  row (S.filter (· < p)) (X/p) m

theorem prev_mem (hp : 0 < p) : A ∈ prev S X m p ↔
    A ⊆ S ∧ (∀ q ∈ A, q < p) ∧ modulus A * p ≤ X ∧ A.card = m := by
  rw [prev,row_mem,Nat.le_div_iff_mul_le hp]
  simp only [subset_iff,mem_filter]
  grind

theorem prev_insert (hs : S ⊆ pool Z M) (hp : p ∈ S) (ha : A ∈ prev S X m p) :
    insert p A ∈ row S X (m+1) := by
  obtain ⟨ha,hq,hx,hc⟩ := (prev_mem (mem_pool.mp (hs hp)).1.pos).mp ha
  have he : p ∉ A := fun h => (hq p h).false
  exact row_mem.mpr ⟨insert_subset hp ha,by rwa [modulus,prod_insert he,mul_comm],
    by rw [card_insert_of_notMem he,hc]⟩

theorem prev_parts (hs : S ⊆ pool Z M) (hd : d ∈ row S X (m+1)) :
    ∃ p ∈ S, ∃ A ∈ prev S X m p, insert p A = d := by
  obtain ⟨hd,hx,hc⟩ := row_mem.mp hd
  have he : d.Nonempty := card_pos.mp (by omega)
  have hp := max'_mem d he
  refine ⟨_,hd hp,_,(prev_mem (mem_pool.mp (hs (hd hp))).1.pos).mpr
    ⟨(erase_subset ..).trans hd,Moments.max_erase_lt he,?_,?_⟩,insert_erase hp⟩
  · rw [modulus,prod_erase_mul _ _ hp]
    exact hx
  rw [card_erase_of_mem hp,hc,Nat.add_sub_cancel]

def condition (n p : ℕ) (T A : Finset ℕ) :=
  ∑ i ∈ T, if modulus A ∣ Sift.residual n i then rate n p - Moments.seen n i p else 0

def column (n X m p : ℕ) (S T : Finset ℕ) := ∑ A ∈ prev S X m p, condition n p T A

theorem swing_condition (hs : S ⊆ pool Z (8*n+1)) (hz : 3 ≤ Z) (hp : p ∈ S)
    (ha : A ∈ prev S X m p) (T : Finset ℕ) :
    swing n T (insert p A) = condition n p T A := by
  obtain ⟨h₁,h₂,_⟩ := (prev_mem (mem_pool.mp (hs hp)).1.pos).mp ha
  have hh : A ⊆ Moments.ground n := by
    intro q hq
    obtain ⟨ha,hb,hc,hd⟩ := mem_pool.mp (hs (h₁ hq))
    exact mem_pool.mpr ⟨ha,hb,hc,hz.trans_lt hd⟩
  rw [swing_insert h₂,condition]
  refine sum_congr rfl fun i _ => ?_
  rw [Moments.seen_value hh]
  split <;> simp


theorem cols (hs : S ⊆ pool Z (8*n+1)) (hz : 3 ≤ Z) (X m : ℕ) (T : Finset ℕ) :
    ∑ d ∈ row S X (m+1), swing n T d = ∑ p ∈ S, column n X m p S T := by
  unfold column
  symm
  rw [sum_sigma' (σ:=fun _ => Finset ℕ)]
  refine sum_bij (fun x _ => insert x.1 x.2)
    (fun x hx => prev_insert hs (mem_sigma.mp hx).1 (mem_sigma.mp hx).2) ?_ ?_ ?_
  · rintro ⟨p,A⟩ hx ⟨q,B⟩ hy h
    obtain ⟨hp,ha⟩ := mem_sigma.mp hx
    obtain ⟨hq,hb⟩ := mem_sigma.mp hy
    have hh : A=B ∧ p=q := Moments.insert_inj
      ((prev_mem (mem_pool.mp (hs hp)).1.pos).mp ha).2.1
      ((prev_mem (mem_pool.mp (hs hq)).1.pos).mp hb).2.1 h
    obtain ⟨rfl,rfl⟩ := hh
    rfl
  · intro d hd
    obtain ⟨p,hp,A,hA,h⟩ := prev_parts hs hd
    exact ⟨⟨p,A⟩,mem_sigma.mpr ⟨hp,hA⟩,h⟩
  exact fun x hx => (swing_condition hs hz (mem_sigma.mp hx).1 (mem_sigma.mp hx).2 T).symm

theorem column_gap (g : Setup n H Z K) (hz : 3 ≤ Z) (hs : RedCut.Covers n Z S)
    (hx : 0 < X) (hu : X ≤ 8*n+1) (he : (8*n+1)/(Z+1) ≤ X) (hf : ¬GoalAt n) :
    ∃ k ∈ Icc 1 K, ∃ B ⊆ S, ∃ m < k, m+1+B.card=k ∧
      due H Z K n ≤ reserve K *
        ((-1:ℝ)^k * ∑ p ∈ heads S B, column n (X/modulus B) m p (heads S B) (live n Z H)) := by
  obtain ⟨k,hk,B,hB,m,hm,he,ht⟩ := swing_gap g hs hx hu he hf
  obtain ⟨hl,hu⟩ := mem_Icc.mp hm
  cases m with
  | zero => omega
  | succ m =>
    have hv : heads S B ⊆ pool Z (8*n+1) := (filter_subset ..).trans hs.2
    rw [cols hv hz] at ht
    exact ⟨k,hk,B,hB,m,hu,he,ht⟩

theorem cond_formula (n X m p : ℕ) (S : Finset ℕ) (T : Finset ℕ) :
    column n X m p S T =
      ∑ i ∈ T, ((prev S X m p).filter (fun d => modulus d ∣ Sift.residual n i)).card *
        (rate n p - Moments.seen n i p) := by
  unfold column condition
  rw [sum_comm]
  exact sum_congr rfl fun i hi => by rw [← sum_filter,sum_const,nsmul_eq_mul]

end
end LiveSum


end A262954
