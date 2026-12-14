import EarlySlots
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}


def firstTwo (d q : ℕ) : Finset ℕ := {q*(d/q+1),q*(d/q+2)}
theorem firstTwo_mem (h : p < q) (hi : d < i) (hj : i ≤ d+p+q) (hd : q ∣ i) :
    i ∈ firstTwo d q := by
  obtain ⟨k,rfl⟩ := hd
  have ha : d/q < k := (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr (by rwa [mul_comm])
  have hb : k-2 ≤ d/q := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr
    (by rw [mul_comm q k] at hj;rw [Nat.sub_mul];omega)
  rw [firstTwo,mem_insert,mem_singleton]
  rcases (show k=d/q+1 ∨ k=d/q+2 by omega) with h|h
  · exact .inl (by rw [h])
  exact .inr (by rw [h])

def earlyPegs (M q r : ℕ) := insert M (firstTwo M q ∪ firstTwo (M-r) q)
theorem early_card (M q r : ℕ) : (earlyPegs M q r).card ≤ 5 := by
  have aux (d : ℕ) : (firstTwo d q).card ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  exact (card_insert_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add (aux M) (aux (M-r)))) _)

def Guarded (w M p q r A : ℕ) := ∀ d ∈ earlyPegs M q r,
    ∀ j, w+d < j → j ≤ w+d+p → p ∣ X j → ¬ p*A ∣ X j

theorem guard_of_shadow (hp : 0 < p) (hc : p.Coprime 10) (hu : p ∣ X (u+M*i))
    (hi : i < 6) (he : i ∉ shadowSlots u M p A 6 (earlyPegs M q r)) :
    Guarded (u+M*i) M p q r A := by
  intro d hd j hj hb hdiv ha
  have hh := slot_diff hc hu hdiv (by omega)
  have hq := exact_offset hp hh (by omega : d < j-(u+M*i)) (by omega)
  apply he
  refine mem_filter.mpr ⟨mem_range.mpr hi,d,hd,?_⟩
  rwa [←hq,show u+M*i+(j-(u+M*i))=j by omega]

theorem Guarded.clear {w : ℕ} (hg : Guarded w M p q r A) (hp : p < q) (hc : q.Coprime 10)
    (hq : q ∣ X w) (hd : d=M ∨ d=M-r) : PreClear (w+d) p q A := by
  intro i hi hi' hq' j hj hj' he
  have hh := slot_diff hc hq hq' (by omega)
  have hv := firstTwo_mem hp (by omega : d < i-w) (by omega) hh
  have hpe : i-w ∈ earlyPegs M q r := by
    apply mem_insert_of_mem
    rw [mem_union]
    rcases hd with rfl|rfl
    · exact .inl hv
    exact .inr hv
  exact hg _ hpe j (by omega) (by omega) he
end ZeroSpacing

