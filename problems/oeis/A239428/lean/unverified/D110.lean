import D109
namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

theorem adjacent {n x : ℕ} (ha : a n ≤ 1) (he : x+(x+1)=n)
    (hx : (intervalCount x).Prime) (hy : (intervalCount (x+1)).Prime) (d : ℕ) :
    residual n d = (tent (back x+1) (back x+1) (d+1) : ℤ) := by
  have hh := pair_set ha he hx hy
  have hn : ¬endsAt x := fun h => h.2 hy
  have hp : (intervalCount (n-x)).Prime := by rwa [show n-x=x+1 by omega]
  have h₂ : x+1 ∈ ordered n := by simp [hh]
  have h₃ : x+1+1 ∉ ordered n := by rw [hh,mem_insert,mem_singleton];omega
  rw [residual_sum,hh,sum_pair (by omega : x ≠ x+1),last_profile h₂ h₃,show n-(x+1)=x by omega,
    back_succ hy,profile,choices_inner hn hp]
  unfold tent
  split <;> omega

def Shape (n : ℕ) (R : ℕ → ℤ) :=
  (∀ d > 0, R d = 0) ∨
  (n % 2 = 0 ∧ ∃ L > 0, ∀ d > 0, R d = (tent L L d : ℤ)) ∨
  (n % 2 = 1 ∧ ∃ L > 0, ∀ d > 0, R d = (tent (L+1) (L+1) (d+1) : ℤ)) ∨
    ∃ L > 0, ∃ K > 0, ∀ d > 0, R d = 2*(tent L K d : ℤ)

theorem shape {n : ℕ} (ha : a n ≤ 1) : Shape n (residual n) := by
  rcases (ordered n).eq_empty_or_nonempty with h | ⟨x,hx⟩
  · exact Or.inl (fun d _ => by simp [residual_sum,h])
  obtain ⟨h₁,h₂⟩ := mem_ordered.mp hx
  have hp := pos_of_good h₂
  have pair : ∃ x y, x ≤ y ∧ x+y=n ∧ (intervalCount x).Prime ∧ (intervalCount y).Prime := by
    rcases le_total x (n-x) with h|h
    · exact ⟨x,n-x,h,by omega,h₁,h₂⟩
    · exact ⟨n-x,x,h,by omega,h₂,h₁⟩
  obtain ⟨u,v,huv,he,hu,hv⟩ := pair
  right
  rcases eq_or_lt_of_le huv with h|h
  · subst v
    exact Or.inl ⟨by omega,back u,back_pos hu,fun d _ => at_diagonal ha he hu d⟩
  right
  rcases eq_or_lt_of_le (show u+1 ≤ v from h) with h|h
  · subst v
    exact Or.inl ⟨by omega,back u,back_pos hu,fun d _ => adjacent ha he hu hv d⟩
  exact Or.inr ⟨back u,back_pos hu,back v,back_pos hv,fun d _ => apart ha he hu hv h d⟩

end A239428.Runs
