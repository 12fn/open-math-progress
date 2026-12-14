import R5b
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

def swing (n : ℕ) (T d : Finset ℕ) := ∑ i ∈ T, Moments.pivot n 1 i d

theorem lifted (n : ℕ) (T d : Finset ℕ) : deficit n T d =
    ∑ A ∈ initials d, w (rate n) (d \ A) * swing n T A := by
  have he : deficit n T d = ∑ i ∈ T, Moments.err n 1 i d := by
    simp [deficit,Moments.err,Moments.sample,sum_sub_distrib]
  simp only [he,Moments.err_pivots,swing,mul_sum]
  rw [sum_comm]

theorem swing_insert (hp : ∀ x ∈ d, x < p) (n : ℕ) (T : Finset ℕ) :
    swing n T (insert p d) =
      ∑ i ∈ T, w (Moments.seen n i) d * (rate n p - Moments.seen n i p) := by
  simp [swing,Moments.pivot_insert hp,Moments.sample]

def front (R : Finset (Finset ℕ)) (B : Finset ℕ) :=
  (R.biUnion initials).filter fun A => ordered A B ∧ A ∪ B ∈ R

theorem front_mem : A ∈ front R B ↔ A.Nonempty ∧ ordered A B ∧ A ∪ B ∈ R := by
  constructor
  · intro h
    obtain ⟨h,he⟩ := mem_filter.mp h
    obtain ⟨d,_,ha⟩ := mem_biUnion.mp h
    exact ⟨(initials_mem.mp ha).2.1,he⟩
  rintro ⟨hn,ho,hd⟩
  refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,hd,?_⟩,ho,hd⟩
  rw [initials_mem,separate ho]
  exact ⟨subset_union_left,hn,ho⟩

theorem err_front (hs : R ⊆ S.powerset) (n : ℕ) (T : Finset ℕ)
    (f : Finset ℕ → ℝ) :
    ∑ d ∈ R, f d * deficit n T d =
      ∑ B ∈ S.powerset, w (rate n) B * ∑ A ∈ front R B, f (A ∪ B) * swing n T A := by
  simp only [lifted,mul_sum]
  rw [sum_sigma' (σ:=fun _ => Finset ℕ),sum_sigma' (σ:=fun _ => Finset ℕ)]
  refine sum_bij (fun x _ => ⟨x.1 \ x.2,x.2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx,ha⟩ := mem_sigma.mp hx
    obtain ⟨hu,hn,ho⟩ := initials_mem.mp ha
    refine mem_sigma.mpr ⟨mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp (hs hx))),
      front_mem.mpr ⟨hn,ho,?_⟩⟩
    rwa [union_sdiff_of_subset hu]
  · rintro ⟨d,A⟩ hx ⟨e,B⟩ hy h
    obtain ⟨h₁,h₂⟩ := Sigma.mk.inj h
    change d \ A = e \ B at h₁
    have h₃ : A = B := eq_of_heq h₂
    subst B
    have hd : A ⊆ d := (initials_mem.mp (mem_sigma.mp hx).2).1
    have he : A ⊆ e := (initials_mem.mp (mem_sigma.mp hy).2).1
    have hh := congrArg (A ∪ ·) h₁
    rw [union_sdiff_of_subset hd,union_sdiff_of_subset he] at hh
    subst e
    rfl
  · rintro ⟨B,A⟩ hx
    obtain ⟨hn,ho,hd⟩ := front_mem.mp (mem_sigma.mp hx).2
    refine ⟨⟨A ∪ B,A⟩,mem_sigma.mpr ⟨hd,?_⟩,by simp [separate ho]⟩
    rw [initials_mem,separate ho]
    exact ⟨subset_union_left,hn,ho⟩
  intro x hx
  dsimp only
  rw [union_sdiff_of_subset (initials_mem.mp (mem_sigma.mp hx).2).1,mul_left_comm]


theorem volume_bound (hs : S ⊆ pool Z M) (hm : 0 < M)
    (hy : M ≤ Z^K) (hg : MainWeight.Fine K Z) (n : ℕ) :
    ∑ B ∈ S.powerset, w (rate n) B ≤ Real.exp (4*((K:ℝ)+7)) := by
  have hp := hs.trans (pool_sub ..)
  have he := RedLog.red_valid hs n
  have hl : 1 ≤ Real.log Z := hg.2.1
  have h₀ : 0 < Real.log Z := by linarith
  have hb := V_le (by have := hg.1; omega) h₀ hm he
  apply le_trans _ (hb.trans (Real.exp_le_exp.mpr ?_))
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr hp)
      (fun _ _ _ => abs_nonneg _))
    refine sum_le_sum fun d hd => le_of_eq ?_
    rw [w,w,abs_prod]
    refine prod_congr rfl fun p hp => ?_
    rw [RedLog.restrict,if_pos (mem_powerset.mp hd hp),negRate,abs_neg,
      abs_of_nonneg (Moments.rate_pos ..)]
  rw [div_le_iff₀ h₀]
  linarith only [RedLog.log_bound hm hy,hl]

theorem select_suffix (hs : S ⊆ pool Z M) (hm : 0 < M)
    (hy : M ≤ Z^K) (hg : MainWeight.Fine K Z) {f : Finset ℕ → ℝ} (hL : 0 < L)
    (h : L ≤ ∑ B ∈ S.powerset, w (rate n) B * f B) :
    ∃ B ⊆ S, 0 < f B ∧ L ≤ Real.exp (4*((K:ℝ)+7)) * f B := by
  obtain ⟨B,hB,hf⟩ := exists_max_image S.powerset f ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  have he : L ≤ (∑ B ∈ S.powerset, w (rate n) B) * f B := by
    rw [sum_mul]
    exact h.trans (sum_le_sum (fun d hd =>
      mul_le_mul_of_nonneg_left (hf d hd) (Moments.rate_nn ..)))
  have hp := pos_of_mul_pos_right (hL.trans_le he) (sum_nonneg fun _ _ => Moments.rate_nn ..)
  exact ⟨B,mem_powerset.mp hB,hp,he.trans
    (mul_le_mul_of_nonneg_right (volume_bound hs hm hy hg n) hp.le)⟩

end
end LiveSum


end A262954
