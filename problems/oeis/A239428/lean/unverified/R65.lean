import R64
namespace A239428.Grid
open Finset Filter
open Triple (order order_tends)
open Translates (retain)
open scoped Classical

theorem select_rows {D : Finset ℕ} {N b h : ℕ} (hn : 0 < N) (hb : 0 < b)
    (hd : D ⊆ Ioc N (2*N)) (hd' : N ≤ D.card*b) (hh : 2*h ≤ D.card)
    (j : ℕ) (hj : j ≤ h) :
    ∃ L T : Finset ℕ, L.card = j ∧ N ≤ (6*b)^j*T.card ∧
      (∀ r ∈ T, r ≤ N) ∧ (∀ l ∈ L, ∀ r ∈ T, l+r ∈ D) := by
  induction j with
  | zero =>
    exact ⟨∅,range N,rfl,by simp,fun i hi => (mem_range.mp hi).le,by simp⟩
  | succ j ih =>
    obtain ⟨L,T,hl,ht,hu,hv⟩ := ih (by omega)
    obtain ⟨l,h₁,h₂⟩ := choose_shift hn hb hd hd' hh hu (by omega : L.card < h)
    refine ⟨insert l L,retain T (shifts D) l,by rw [card_insert_of_notMem h₁,hl],?_,
      fun r hr => hu _ (mem_filter.mp hr).1,?_⟩
    · rw [pow_succ,mul_assoc]
      exact ht.trans (Nat.mul_le_mul_left _ h₂)
    · intro i hi r hr
      obtain ⟨hr,h'⟩ := mem_filter.mp hr
      rcases mem_insert.mp hi with h|h
      · rw [h]
        exact (shift_degree hd (hu _ hr)).2.2 _ h'
      · exact hv _ h _ hr

theorem rectangle {D : Finset ℕ} {N b h : ℕ} (hn : 0 < N) (hb : 0 < b)
    (hd : D ⊆ Ioc N (2*N)) (hd' : N ≤ D.card*b)
    (hh : 0 < h) (hc : h*(6*b)^h ≤ N) :
    ∃ L R : Finset ℕ, L.card = h ∧ R.card = h ∧ ∀ l ∈ L, ∀ r ∈ R, l+r ∈ D := by
  have h₂ : 2*h ≤ D.card := by
    have he := Nat.le_self_pow hh.ne' (6*b)
    apply Nat.le_of_mul_le_mul_right _ hb
    linarith only [hc,hd',Nat.mul_le_mul_left h he, Nat.zero_le (h*b)]
  obtain ⟨L,T,hl,ht,_,hv⟩ := select_rows hn hb hd hd' h₂ h le_rfl
  have he : h ≤ T.card := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (6*b)^h)
    rw [mul_comm]
    exact hc.trans ht
  obtain ⟨R,hr,he⟩ := exists_subset_card_eq he
  exact ⟨L,R,hl,he,fun l h r h' => hv _ h _ (hr h')⟩

theorem rare {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, (Four.drops A N).card * saving (order N) < N := by
  filter_upwards [no_frame ha,order_tends.eventually (room ha),
    order_tends.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0,
    (root_tends.comp order_tends).eventually (eventually_ge_atTop 8)]
    with N hf hr hk hn hu
  by_contra! hd
  have hh : 0 < side (order N) := pow_pos (root_pos _) _
  obtain ⟨L,R,hl,h₁,h₂⟩ := rectangle hn (by unfold saving;positivity)
    (show Four.drops A N ⊆ Ioc N (2*N) from filter_subset ..) hd hh (capacity hn hk hu)
  apply hf (side (order N)) hh _ hr L R hl h₁ h₂
  unfold side
  rw [← pow_mul,mul_comm 3 4,pow_mul]
  exact Nat.pow_le_pow_left (root_low hk) _
end A239428.Grid
#print axioms A239428.Grid.rare
