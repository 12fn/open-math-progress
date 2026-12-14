import Local1
namespace A239428.Sift
open Nat Finset

theorem modulus_pos {U : Finset ℕ} (h : ∀ p ∈ U, p.Prime) :
    0 < modulus U := prod_pos fun p hp => (h p hp).pos

noncomputable def tensor (w : ℕ → ℕ → ℝ) (D : Finset ℕ) (x : ℕ) :=
  ∏ p ∈ D, w p (x%p)

theorem tensor_mod (w : ℕ → ℕ → ℝ) {D U : Finset ℕ} (hs : D ⊆ U) (x : ℕ) :
    tensor w D (x % modulus U) = tensor w D x := by
  apply prod_congr rfl
  intro p hp
  rw [Nat.mod_mod_of_dvd _ (show p ∣ modulus U from dvd_prod_of_mem (fun i => i) (hs hp))]

theorem tensor_total (w : ℕ → ℕ → ℝ) {D : Finset ℕ} (hd : ∀ p ∈ D, p.Prime) :
    ∑ x ∈ range (modulus D), tensor w D x = ∏ p ∈ D, ∑ i ∈ range p, w p i := by
  induction D using Finset.induction with
  | empty => simp [modulus,tensor]
  | @insert p D hp ih =>
    have hh : ∀ q ∈ D, q.Prime := fun q h => hd q (mem_insert_of_mem h)
    have h₁ := hd p (mem_insert_self ..)
    have h₂ := modulus_pos hh
    have hc : p.Coprime (modulus D) := by
      apply coprime_prod_right_iff.mpr
      intro q hq
      exact (coprime_primes h₁ (hh q hq)).mpr (by rintro rfl; contradiction)
    rw [show modulus (insert p D) = p*modulus D from prod_insert hp, prod_insert hp,← ih hh]
    let d := modulus D
    have he : (∑ z ∈ range p ×ˢ range d, w p z.1 * tensor w D z.2) =
        (∑ i ∈ range p, w p i) * ∑ x ∈ range d, tensor w D x := by
      rw [sum_product]
      simp only [← mul_sum, ← sum_mul]
    rw [← he]
    apply sum_bij (fun x _ => (x%p,x%d))
    · exact fun x _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ h₁.pos),
        mem_range.mpr (Nat.mod_lt _ h₂)⟩
    · intro x hx y hy he
      have hh' : x ≡ y [MOD p*d] := (modEq_and_modEq_iff_modEq_mul hc).mp
        ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
      exact hh'.eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
    · rintro ⟨a,b⟩ hab
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      let z := Nat.chineseRemainder hc a b
      have ha' : z.val%p=a%p := z.property.1
      have hb' : z.val%d=b%d := z.property.2
      refine ⟨z.val%(p*d),mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos h₁.pos h₂)),?_⟩
      simp only [mod_mod_of_dvd _ (dvd_mul_right p d),mod_mod_of_dvd _ (dvd_mul_left d p),
        ha',hb',Nat.mod_eq_of_lt (mem_range.mp ha),Nat.mod_eq_of_lt (mem_range.mp hb)]
    · intro x _
      change tensor w (insert p D) x = w p (x%p) * tensor w D (x%modulus D)
      rw [tensor_mod w (Subset.refl D),tensor,prod_insert hp]
      rfl

theorem partial_period {d : ℕ} (hd : 0 < d) (f : ℕ → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hz : ∑ i ∈ range d, f i ≤ d*a) (hs : ∀ i, f (d+i) = f i) (hf : ∀ i, f i ≤ 1) :
    ∀ n : ℕ, ∑ i ∈ range n, f i ≤ n*a+d := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n d with hn | hn
    · have h := sum_le_card_nsmul (range n) f 1 (fun i _ => hf i)
      rw [card_range,nsmul_eq_mul,mul_one] at h
      exact h.trans ((show (n:ℝ) ≤ d by exact_mod_cast hn.le).trans
        (le_add_of_nonneg_left (by positivity)))
    · rw [← Nat.add_sub_of_le hn,sum_range_add]
      simp only [hs,Nat.cast_add]
      linarith only [hz,ih (n-d) (by omega)]

structure Tests (T P : Finset ℕ) (w : ℕ → ℕ → ℝ) : Prop where
  prime : ∀ p ∈ P, p.Prime
  pos : ∀ p ∈ P, 0 < v T p
  bound : ∀ p ∈ P, ∀ i < p, |w p i| ≤ 1
  zero : ∀ p ∈ P, ∑ i ∈ range p, w p i = 0
  diag : ∀ p ∈ P, ∑ i ∈ range p, w p i ^ 2 ≤ p * v T p

variable {T P : Finset ℕ} {w : ℕ → ℕ → ℝ}

theorem diag_mean (h : Tests T P w) {D : Finset ℕ} (hd : D ⊆ P) :
    ∑ x ∈ range (modulus D), tensor w D x * tensor w D x ≤ modulus D * mass T D := by
  have he : ∀ x, tensor w D x * tensor w D x = tensor (fun p i => w p i ^ 2) D x := by
    intro x
    simp only [tensor,sq,prod_mul_distrib]
  simp_rw [he]
  rw [tensor_total _ (fun p hp => h.prime p (hd hp)),mass,modulus,Nat.cast_prod,← prod_mul_distrib]
  exact prod_le_prod (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
    (fun p hp => h.diag p (hd hp))

theorem restrict_eq (w : ℕ → ℕ → ℝ) {D U : Finset ℕ} (hd : D ⊆ U) (x : ℕ) :
    (∏ p ∈ U, if p ∈ D then w p (x%p) else 1) = tensor w D x := by
  rw [← prod_filter,filter_mem_eq_inter,inter_eq_right.mpr hd]
  rfl

theorem off_mean (h : Tests T P w) {D E : Finset ℕ} (hd : D ⊆ P) (he : E ⊆ P)
    (hne : D ≠ E) :
    ∑ x ∈ range (modulus (D ∪ E)), tensor w D x * tensor w E x = 0 := by
  let W := fun p i => (if p ∈ D then w p i else 1) * (if p ∈ E then w p i else 1)
  have hh : ∀ x, tensor w D x * tensor w E x = tensor W (D ∪ E) x := by
    intro x
    unfold tensor W
    rw [prod_mul_distrib, restrict_eq w subset_union_left,restrict_eq w subset_union_right]
    rfl
  simp_rw [hh]
  rw [tensor_total _ (fun p hp => h.prime p (union_subset hd he hp))]
  obtain ⟨p,hp⟩ : ∃ p, ¬(p ∈ D ↔ p ∈ E) := by
    by_contra! hn
    exact hne (Finset.ext hn)
  by_cases hp' : p ∈ D
  · have hn : p ∉ E := by tauto
    exact prod_eq_zero (mem_union_left _ hp') (by simpa [W,hp',hn] using h.zero p (hd hp'))
  · have hn : p ∈ E := by tauto
    exact prod_eq_zero (mem_union_right _ hn) (by simpa [W,hp',hn] using h.zero p (he hn))

theorem tensor_le (h : Tests T P w) {D : Finset ℕ} (hd : D ⊆ P) (x : ℕ) :
    |tensor w D x| ≤ 1 := by
  rw [tensor,Finset.abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) fun p hp =>
    h.bound p (hd hp) _ (Nat.mod_lt _ (h.prime p (hd hp)).pos)

theorem gram (h : Tests T P w) {D E : Finset ℕ} {Y : ℕ}
    (hd : D ∈ small P Y) (he : E ∈ small P Y) (X : ℕ) :
    (∑ x ∈ range X, tensor w D x * tensor w E x) ≤
      (if D = E then X * mass T D else 0) + (Y:ℝ)^20 := by
  have hd' := mem_powerset.mp (mem_filter.mp hd).1
  have he' := mem_powerset.mp (mem_filter.mp he).1
  let U := D ∪ E
  let d := modulus U
  let a := if D = E then mass T D else 0
  have hu : U ⊆ P := union_subset hd' he'
  have hpos := modulus_pos (U := U) (fun p hp => h.prime p (hu hp))
  have ha : 0 ≤ a := by
    unfold a
    split
    · exact prod_nonneg fun p hp => (h.pos p (hd' hp)).le
    · exact le_rfl
  have hm : (∑ x ∈ range d, tensor w D x * tensor w E x) ≤ d*a := by
    unfold a d U
    split
    · rename_i hh
      subst E
      rw [union_idempotent]
      exact diag_mean h hd'
    · rename_i hh
      rw [off_mean h hd' he' hh,mul_zero]
  have ht : ∀ x, tensor w D (d+x) * tensor w E (d+x) = tensor w D x * tensor w E x := by
    intro x
    have aux (A : Finset ℕ) (hA : A ⊆ U) : tensor w A (d+x) = tensor w A x := by
      rw [← tensor_mod w hA (d+x),show (d+x)%modulus U = x%modulus U from Nat.add_mod_left ..,
        tensor_mod w hA]
    rw [aux D subset_union_left,aux E subset_union_right]
  have hx : ∀ x, tensor w D x * tensor w E x ≤ 1 := by
    intro x
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_one₀ (tensor_le h hd' _) (abs_nonneg _) (tensor_le h he' _)
  have hb : d ≤ Y^20 := by
    have hh : d * modulus (D ∩ E) = modulus D * modulus E := prod_union_inter ..
    have hp := modulus_pos (U := D ∩ E) (fun p hp => h.prime p (hd' (mem_inter.mp hp).1))
    have hm := Nat.le_mul_of_pos_right d hp
    rw [hh] at hm
    rw [show 20 = 10+10 by rfl,pow_add]
    exact hm.trans (Nat.mul_le_mul (mem_filter.mp hd).2 (mem_filter.mp he).2)
  have hh := partial_period hpos _ a ha hm ht hx X
  rw [show (X:ℝ)*a=(if D = E then X * mass T D else 0) by unfold a; split <;> simp] at hh
  exact hh.trans (add_le_add le_rfl (by exact_mod_cast hb))

theorem small_size {Y : ℕ} (hp : ∀ p ∈ P, p.Prime) : (small P Y).card ≤ Y^10 := by
  rw [← show (Ioc 0 (Y^10)).card = Y^10 by simp]
  apply card_le_card_of_injOn modulus
  · intro D hd
    have hd' := mem_powerset.mp (mem_filter.mp hd).1
    exact mem_Ioc.mpr ⟨modulus_pos (fun p h => hp p (hd' h)),(mem_filter.mp hd).2⟩
  · intro D hd E he hh
    have h₁ := mem_powerset.mp (mem_filter.mp hd).1
    have h₂ := mem_powerset.mp (mem_filter.mp he).1
    have hh' := congrArg Nat.primeFactors hh
    unfold modulus at hh'
    rwa [primeFactors_prod (fun p h => hp p (h₁ h)),primeFactors_prod (fun p h => hp p (h₂ h))] at hh'

theorem second_moment (h : Tests T P w) (Y X : ℕ) :
    (∑ x ∈ range X, (∑ D ∈ small P Y, tensor w D x)^2) ≤
      X*total T P Y + (Y:ℝ)^40 := by
  let A := small P Y
  calc
    _ = ∑ D ∈ A, ∑ E ∈ A, ∑ x ∈ range X, tensor w D x * tensor w E x := by
      simp only [sq,sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      rw [sum_comm]
      simp only [mul_comm]
      rfl
    _ ≤ ∑ D ∈ A, ∑ E ∈ A, ((if D = E then X * mass T D else 0) + (Y:ℝ)^20) :=
      sum_le_sum fun _ hd => sum_le_sum fun _ he => gram h hd he X
    _ = X*total T P Y + (A.card:ℝ)^2 * (Y:ℝ)^20 := by
      trans ∑ D ∈ A, (X*mass T D + A.card*(Y:ℝ)^20)
      · apply sum_congr rfl
        intro D hd
        simp [sum_add_distrib,hd]
      · rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,total]
        unfold A
        ring
    _ ≤ _ := by
      have ht : (A.card:ℝ) ≤ (Y:ℝ)^10 := by exact_mod_cast small_size h.prime
      apply _root_.add_le_add le_rfl
      calc
        _ ≤ ((Y:ℝ)^10)^2 * (Y:ℝ)^20 := by gcongr
        _ = _ := by ring

theorem sieve_bound (h : Tests T P w) {Y X : ℕ} (hy : 1 ≤ Y) (hx : Y^40 ≤ X)
    {A : Finset ℕ} (ha : A ⊆ range X)
    (hs : ∀ x ∈ A, ∀ p ∈ P, w p (x%p) = v T p) :
    (A.card:ℝ)*total T P Y ≤ 2*X := by
  let G := total T P Y
  have hg : 1 ≤ G := by
    have hh : ∅ ∈ small P Y := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by rw [modulus,prod_empty]; exact Nat.one_le_pow 10 Y (by omega)⟩
    have h' := single_le_sum (f := mass T) (s := small P Y)
      (fun D hd => prod_nonneg (fun p hp =>
        (h.pos p (mem_powerset.mp (mem_filter.mp hd).1 hp)).le)) hh
    simpa [G,total,mass] using h'
  have ht : (A.card:ℝ)*G^2 ≤ X*G + (Y:ℝ)^40 := calc
    _ = ∑ _x ∈ A, G^2 := by simp
    _ = ∑ x ∈ A, (∑ D ∈ small P Y, tensor w D x)^2 := by
      apply sum_congr rfl
      intro x hx
      have hm : ∀ D ∈ small P Y, tensor w D x = mass T D := by
        intro D hd
        exact prod_congr rfl fun p hp => hs x hx p (mem_powerset.mp (mem_filter.mp hd).1 hp)
      exact congrArg (fun x : ℝ => x^2) (sum_congr rfl hm).symm
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg ha (fun x _ _ => sq_nonneg _)).trans
      (second_moment h Y X)
  have he : (Y:ℝ)^40 ≤ X := by exact_mod_cast hx
  change A.card*G ≤ 2*(X:ℝ)
  apply le_of_mul_le_mul_left _ (by linarith : 0 < G)
  nlinarith [Nat.cast_nonneg (α := ℝ) X]
end A239428.Sift
