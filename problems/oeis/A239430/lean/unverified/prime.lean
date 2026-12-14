import Quant
open OMA.S_oeis_a239430
namespace A239430.Corners
open Finset

def oddSum (b s : ℕ) :=
  (range (s+1)).filter fun p => 2 < p ∧ p.Prime ∧ 2 < s-b*p ∧ (s-b*p).Prime

def lower (k : ℕ) : Prop := 1 < k ∧ (k+1).Prime
def upper (k : ℕ) : Prop := 1 < k ∧ (2*k+1).Prime
instance (k : ℕ) : Decidable (lower k) := by unfold lower; infer_instance
instance (k : ℕ) : Decidable (upper k) := by unfold upper; infer_instance

def shape (f g : ℕ → Prop) [DecidablePred f] [DecidablePred g] (s : ℕ) :=
  (range (s+1)).filter fun i => f i ∧ g (s-i)

lemma lower_lower (s : ℕ) :
    (shape lower lower s).card ≤ (oddSum 1 (s+2)).card := by
  apply card_le_card_of_injOn (fun i => i+1)
  · intro i hi
    obtain ⟨hi,⟨h1,hp⟩,h2,hq⟩ := mem_filter.mp hi
    rw [mem_range] at hi
    dsimp
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hp,by omega,?_⟩
    rwa [show s+2-1*(i+1)=s-i+1 by omega]
  · intro i _ j _ he
    dsimp at he
    omega

lemma upper_upper (s : ℕ) :
    (shape upper upper s).card ≤ (oddSum 1 (2*s+2)).card := by
  apply card_le_card_of_injOn (fun i => 2*i+1)
  · intro i hi
    obtain ⟨hi,⟨h1,hp⟩,h2,hq⟩ := mem_filter.mp hi
    rw [mem_range] at hi
    dsimp
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hp,by omega,?_⟩
    rwa [show 2*s+2-1*(2*i+1)=2*(s-i)+1 by omega]
  · intro i _ j _ he
    dsimp at he
    omega

lemma lower_upper (s : ℕ) :
    (shape lower upper s).card ≤ (oddSum 2 (2*s+3)).card := by
  apply card_le_card_of_injOn (fun i => i+1)
  · intro i hi
    obtain ⟨hi,⟨h1,hp⟩,h2,hq⟩ := mem_filter.mp hi
    rw [mem_range] at hi
    dsimp
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hp,by omega,?_⟩
    rwa [show 2*s+3-2*(i+1)=2*(s-i)+1 by omega]
  · intro i _ j _ he
    dsimp at he
    omega

lemma upper_lower (s : ℕ) :
    (shape upper lower s).card ≤ (oddSum 2 (2*s+3)).card := by
  apply card_le_card_of_injOn (fun i => (s-i)+1)
  · intro i hi
    obtain ⟨hi,⟨h1,hp⟩,h2,hq⟩ := mem_filter.mp hi
    rw [mem_range] at hi
    dsimp
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hq,by omega,?_⟩
    rwa [show 2*s+3-2*(s-i+1)=2*i+1 by omega]
  · intro i hi j hj he
    have := mem_range.mp (mem_filter.mp hi).1
    have := mem_range.mp (mem_filter.mp hj).1
    dsimp at he
    omega

lemma odd_empty {s : ℕ} (hs : s%2=1) : oddSum 1 s = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨hi,hp',h1,hq',h2⟩ := mem_filter.mp hp
  rw [mem_range] at hi
  have := h1.eq_two_or_odd
  have := h2.eq_two_or_odd
  omega


lemma prime_change {k : ℕ} (hk : 1 < k) (he : intervalCount k ≠ intervalCount (k+1)) :
    lower k ∨ upper k :=
  (changes (by omega) he).elim (fun h => .inl ⟨hk,h.1⟩) (fun h => .inr ⟨hk,h.2⟩)

lemma p_change {k : ℕ} (h : P k ≠ P (k+1)) : lower k ∨ upper k := by
  have hk : 1 < k := by
    by_contra! hv
    interval_cases k <;> exact (h (by decide)).elim
  apply prime_change hk
  intro e
  apply h
  rw [P,P,e]

lemma s_change {k : ℕ} (h : S k ≠ S (k+1)) : k=0 ∨ lower k ∨ upper k := by
  by_cases h0 : k=0
  · exact .inl h0
  have hk : 1 < k := by
    by_contra! hv
    rw [show k=1 by omega] at h
    exact (h (by decide)).elim
  right
  apply prime_change hk
  intro e
  apply h
  simp [S,show 0<k by omega,e]

def amount (s : ℕ) := (oddSum 1 (s+2)).card + (oddSum 1 (2*s+2)).card +
  2*(oddSum 2 (2*s+3)).card

def simultaneous (s : ℕ) := (range (s+1)).filter fun i =>
  P i ≠ P (i+1) ∧ S (s-i) ≠ S (s-i+1)

lemma change_count (s : ℕ) : (simultaneous s).card ≤ amount s + 1 := by
  have h : simultaneous s ⊆
      shape lower lower s ∪ shape upper upper s ∪ shape lower upper s ∪
      shape upper lower s ∪ {s} := by
    intro i hi
    obtain ⟨hi,hp,hs⟩ := mem_filter.mp hi
    rw [mem_range] at hi
    rcases s_change hs with h0|hh
    · simp [show i=s by omega]
    simp only [mem_union,mem_singleton,shape,mem_filter,mem_range]
    have := p_change hp
    tauto
  have hl := (card_le_card h).trans (card_union_le _ _)
  let x := shape lower lower s
  let y := shape upper upper s
  let z := shape lower upper s
  let w := shape upper lower s
  have h1 := card_union_le x y
  have h2 := card_union_le (x ∪ y) z
  have h3 := card_union_le (x ∪ y ∪ z) w
  rw [card_singleton] at hl
  have h4 := lower_lower s
  have h5 := upper_upper s
  have h6 := lower_upper s
  have h7 := upper_lower s
  unfold amount
  unfold x y z w at *
  omega

lemma conv_change_bound (f : (ℕ → ℕ) → ℕ → ℕ)
    (h1 : ∀ (a : ℕ → ℕ) (x : ℕ), a x = a (x+1) → f a x = 0)
    (h2 : ∀ (a : ℕ → ℕ) (x : ℕ), f a x ≤ max (a x) (a (x+1))) (s : ℕ) :
    conv (f P) (f S) s ≤ amount s + 1 := by
  apply le_trans _ (change_count s)
  rw [simultaneous,card_filter,conv]
  apply sum_le_sum
  intro i _
  split
  · have hp : f P i ≤ 1 := (h2 P i).trans (by unfold P; split_ifs <;> decide)
    have hs : f S (s-i) ≤ 1 := (h2 S _).trans (by unfold S; split_ifs <;> decide)
    exact Nat.mul_le_mul hp hs
  · rename_i h
    by_cases hp : P i = P (i+1)
    · rw [h1 P _ hp,zero_mul]
    · rw [h1 S _ (by by_contra h'; exact h ⟨hp,h'⟩),mul_zero]


lemma start_amount (n : ℕ) : starts n ≤ amount n + 1 :=
  conv_change_bound leftAt (by intros; unfold leftAt; omega)
    (by intros; unfold leftAt; omega) n

lemma end_amount (n : ℕ) : ends n ≤ amount (n+1) + 1 :=
  conv_change_bound rightAt (by intros; unfold rightAt; omega)
    (by intros; unfold rightAt; omega) (n+1)

open Filter

theorem prime_alternative : ∀ᶠ d : ℕ in atTop, ∀ n : ℕ,
    n+1 ∈ Ioc (2^d) (2^(d+1)) → a (n+1) < 2 →
    ∀ T : ℕ, 1 ≤ T → 10*(T:ℝ)^3 ≤ (41/40:ℝ)^d →
      (∃ u ∈ Ico (n-2*T) (n+2*T), T ≤ amount u) ∨
      ∃ j < d, T < 2^j ∧ ∃ q : ℕ, let u := 2^d+q*2^(j+1)
        n+1 ∈ Ioc u (u+2^(j+1)) ∧ Local.jump u (2^j) (n+1) ((41/40:ℝ)^d) := by
  filter_upwards [Local.scale_alternative] with d hd
  intro n hs ha T ht hb
  rcases hd n hs ha T ht hb with ⟨i,hi,h⟩|⟨i,hi,h⟩|hh
  · rw [mem_Ico] at hi
    have := start_amount i
    exact .inl ⟨i,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
  · rw [mem_Ico] at hi
    have := end_amount i
    exact .inl ⟨i+1,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
  · exact .inr hh

