import D32
namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical

def segment (N q r : ℕ) := bucket (Ioc (2*N) (4*N)) q r

theorem segment_card {N q : ℕ} (h : q ≤ N) (r : ℕ) :
    (segment N q r).card * q ≤ 5*N := by
  have hh : (segment N q r).card ≤ (range (4*N/q+1)).card := by
    apply card_le_card_of_injOn (fun n => n/q)
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (mem_Ioc.mp (mem_filter.mp hn).1).2))
    · intro x hx y hy he
      have hx' : x%q=r := (mem_filter.mp hx).2
      have hy' : y%q=r := (mem_filter.mp hy).2
      change x/q=y/q at he
      exact (Nat.mod_add_div x q).symm.trans (by rw [he,hx',← hy',Nat.mod_add_div])
  rw [card_range] at hh
  exact (Nat.mul_le_mul_right _ hh).trans (by linarith only [h,Nat.div_mul_le_self (4*N) q])

theorem segment_high (N M q r : ℕ) :
    (segment N q r).filter (fun n => M < a n) = bucket (high N M) q r := by
  ext x
  simp only [segment,high,bucket,mem_filter]
  tauto

theorem upper_pairs {q r : ℕ} {A : Finset ℕ} {N M : ℕ} {W : ℝ} (hw : 0 ≤ W)
    (ha : A ⊆ good N (2*N)) {P : ℕ → Prop} [DecidablePred P]
    (hp : ∀ n, P n → n%q=r)
    (h : ∀ n, P n → (lefts A n).card * W ≤ 24*(N:ℝ)) :
    (((A ×ˢ A).filter fun z => P (z.1+z.2)).card:ℝ) * W ≤
      (bucket (high N M) q r).card * (24*(N:ℝ)) + (segment N q r).card*(2*M*W) := by
  let T := (A ×ˢ A).filter fun z => P (z.1+z.2)
  let I := segment N q r
  let f := fun z : ℕ × ℕ => z.1+z.2
  let F := fun n => T.filter (fun z => f z=n)
  have ht : Set.MapsTo f T I := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hxy).1
    have hh := mem_Ioc.mp (mem_filter.mp (ha hx)).1
    have hh' := mem_Ioc.mp (mem_filter.mp (ha hy)).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by unfold f;dsimp;omega,by unfold f;dsimp;omega⟩,hp _ (mem_filter.mp hxy).2⟩
  have h₁ (n) : (F n).card ≤ 2*a n := by
    apply le_trans _ (fiber_le N (2*N) n)
    apply card_le_card
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hz).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha hx,ha hy⟩,he⟩
  have h₂ (n) : ((F n).card:ℝ)*W ≤ 24*N := by
    rcases (F n).eq_empty_or_nonempty with he|⟨z,hz⟩
    · simp [he]
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    have hp : P n := he ▸ (mem_filter.mp hz).2
    refine le_trans ?_ (h n hp)
    apply mul_le_mul_of_nonneg_right _ hw
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨x,y⟩ hxy
      obtain ⟨hh,he'⟩ := mem_filter.mp hxy
      obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hh).1
      change x+y=n at he'
      exact mem_filter.mpr ⟨hx,by dsimp;omega,by dsimp;rwa [show n-x = y by omega]⟩
    · rintro ⟨x,y⟩ h₁ ⟨x',y'⟩ h₂ he'
      have ha : x+y=n := (mem_filter.mp h₁).2
      have hb : x'+y'=n := (mem_filter.mp h₂).2
      change x=x' at he'
      exact Prod.ext he' (show y=y' by omega)
  change (T.card:ℝ) * W ≤ _
  rw [card_eq_sum_card_fiberwise ht,Nat.cast_sum,sum_mul]
  calc
    _ ≤ ∑ n ∈ I, ((if M < a n then 24*(N:ℝ) else 0) + 2*(M:ℝ)*W) := by
      apply sum_le_sum
      intro n _
      split
      · exact (h₂ n).trans (le_add_of_nonneg_right (by positivity))
      · rename_i hn
        rw [zero_add]
        have ht := (h₁ n).trans (Nat.mul_le_mul_left 2 (le_of_not_gt hn))
        apply mul_le_mul_of_nonneg_right _ hw
        exact_mod_cast ht
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      rw [segment_high]

end A239428.Classes
