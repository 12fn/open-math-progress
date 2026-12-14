import Local11
namespace A239428.Sift
open OMA.S_oeis_a239428 A239428.Residues
open Nat hiding log
open Finset Filter
open Real (log)
open scoped Classical

def high (N M : ℕ) := (Ioc (2*N) (4*N)).filter (fun n => M < a n)

theorem pair_lower {A : Finset ℕ} {P : ℕ → Prop} [DecidablePred P]
    (h : ∀ x ∈ A, A.card ≤ 2*(A.filter fun y => P (x+y)).card) :
    A.card^2 ≤ 2*((A ×ˢ A).filter fun z => P (z.1+z.2)).card := by
  have hh := sum_le_sum h
  rw [sum_const, smul_eq_mul, ← mul_sum] at hh
  rw [sq, card_eq_sum_ones (s := (A ×ˢ A).filter fun z => P (z.1+z.2)),sum_filter,sum_product]
  simp only [← sum_filter, sum_const, smul_eq_mul, mul_one]
  exact hh

theorem pair_upper {A : Finset ℕ} {N M : ℕ} {W : ℝ} (hw : 0 ≤ W)
    (ha : A ⊆ good N (2*N)) {P : ℕ → Prop} [DecidablePred P]
    (h : ∀ n, P n → (lefts A n).card * W ≤ 24*(N:ℝ)) :
    (((A ×ˢ A).filter fun z => P (z.1+z.2)).card:ℝ) * W ≤
      (high N M).card * (24*(N:ℝ)) + 8*N*M*W := by
  let T := (A ×ˢ A).filter fun z => P (z.1+z.2)
  let I := Ioc (2*N) (4*N)
  let f := fun z : ℕ × ℕ => z.1+z.2
  let F := fun n => T.filter (fun z => f z=n)
  have ht : Set.MapsTo f T I := by
    rintro ⟨x,y⟩ hx
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hx).1
    have hh := mem_Ioc.mp (mem_filter.mp (ha hx)).1
    have hh' := mem_Ioc.mp (mem_filter.mp (ha hy)).1
    exact mem_Ioc.mpr ⟨by unfold f;dsimp;omega,by unfold f;dsimp;omega⟩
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
      apply _root_.add_le_add le_rfl
      have hi : (I.card:ℝ) ≤ 4*N := by
        exact_mod_cast (show I.card ≤ 4*N by unfold I; rw [Nat.card_Ioc];omega)
      linarith only [mul_le_mul_of_nonneg_right hi (by positivity : (0:ℝ) ≤ 2*M*W)]

theorem density {Y K L N M : ℕ} {A : Finset ℕ} {c : ℝ}
    (hk : 8 ≤ K) (hl : K ≤ L) (hy : L ≤ Y) (hn : Y^80 ≤ N)
    (ha : A ⊆ good N (2*N))
    (hs : ∀ q ∈ primes K Y, (support A q).card+2 ≤ q)
    (hc : c*N ≤ A.card*log Y^2) (hc' : 0 < c) (hL : 2048 ≤ L * (c*factor K))
    (hm : 32*(M:ℝ)*log Y^4 ≤ c^2*N) :
    (c^2 * factor L^2 / 96)*N ≤ (high N M).card := by
  have hY : 0 < Y := by omega
  have hn' : 0 < N := (Nat.pow_pos hY).trans_le hn
  have hA : A ⊆ range (3*N) := by
    intro x hx
    have := (mem_Ioc.mp (mem_filter.mp (ha hx)).1).2
    exact mem_range.mpr (by omega)
  obtain ⟨R,hr⟩ := choose_avoid hs
  let W := factor L ^ 2 * log Y ^ 4
  let P := fun n => loss R L Y n ≤ 1/2
  have h₁ := pair_lower (A := A) (P := P) (fun x _ =>
    at_least_half hk hl hy hn hA hs hr hc hL x)
  have hw : 0 ≤ W := by unfold W; positivity
  have hh := pair_upper (M := M) (P := P) hw ha (fun n h => fiber_bound hk hl hy hn hA hr h)
  have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h₁) hw
  push_cast at h₂
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc 2)
    (sq_nonneg (factor L))
  have h₄ := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (N:ℝ)*factor L^2)
  unfold W at hh h₂
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < N)
  linarith only [h₂,h₃,h₄,hh]
end A239428.Sift
