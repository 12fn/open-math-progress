import LocalCard
open Finset OMA.S_oeis_a268298
namespace A268298

def localLeaf (R : ℕ) (L : ℝ) (g h z r s l n : ℕ) : Prop :=
  let B := 14*L*(R:ℝ)^36/(l*s)
  ∃ u : ℕ, (z*r+l=g*u ∨ z*r=g*u+l) ∧ (g:ℝ)*r ≤ B ∧
    ∃ t : ℕ, 3*n=g*h*(r*t)*(s*u) ∧ localBox g h L B (r*t : ℝ) (s*u : ℝ)

def localGroup (R : ℕ) (L : ℝ) (g h n : ℕ) : Prop :=
  ∃ z ∈ (g*h).divisors, ∃ r ∈ Icc 1 (R^24), ∃ s ∈ Icc 1 (R^24),
    ∃ l ∈ Icc 1 (R^24), localLeaf R L g h z r s l n

def localCluster (R : ℕ) (L : ℝ) (n : ℕ) : Prop :=
  ∃ g h, SmallRatio (R^2) L g h ∧ localGroup R L g h n

lemma local_leaf_card {R g h z r s l : ℕ} {L : ℝ} {S : Finset ℕ}
    (hl : 1 ≤ L) (hg : 0<g) (hr : 0<r)
    (hc : ∀ n ∈ S, localLeaf R L g h z r s l n) :
    (S.card:ℝ) ≤ 435568*L^2*(R:ℝ)^36/g/r/s/l := by
  let B := 14*L*(R:ℝ)^36/(l*s)
  have hL : 0<L := by linarith
  have hb : 0 ≤ B := by unfold B;positivity
  have hh : 2*(15556*L*B/((g:ℝ)*r))=435568*L^2*(R:ℝ)^36/g/r/s/l := by unfold B;ring
  rw [← hh]
  apply count_layer (fun (u n : ℕ) => (z*r+l=g*u ∨ z*r=g*u+l) ∧ (g:ℝ)*r ≤ B ∧
    ∃ t : ℕ, 3*n=g*h*(r*t)*(s*u) ∧ localBox g h L B (r*t : ℝ) (s*u : ℝ))
    (by positivity) hc
  · intro I hi
    have hh' : I ⊆ {(z*r+l)/g,(z*r-l)/g} := by
      intro i hi'
      obtain ⟨n,h,_⟩ := hi i hi'
      simp only [mem_insert,mem_singleton]
      rcases h with h|h
      · exact .inl (by rw [h,Nat.mul_div_cancel_left _ hg])
      exact .inr (by rw [h,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ hg])
    exact_mod_cast (card_le_card hh').trans (card_le_two)
  intro u T ht
  rcases T.eq_empty_or_nonempty with rfl|hne
  · simp;positivity
  obtain ⟨n,hn⟩ := hne
  exact ent_card_image (fun t => localBox g h L B (r*t : ℝ) (s*u : ℝ)) (fun t => g*h*(r*t)*(s*u)) _
    (fun m hm => by obtain ⟨t,he,h⟩ := (ht m hm).2.2;exact ⟨t,h,he⟩)
    (fun _ hh' => local_count (by positivity) (by positivity) hl (ht n hn).2.1 hh')
