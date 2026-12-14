import Rounded
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word

variable {A N L E M c r : ℕ} {y : ℕ → ℕ} {u l : List ℕ} {S : Finset ℕ}

structure GridCover (S : Finset ℕ) (A N L E M : ℕ) (y : ℕ → ℕ) : Prop where
  approx : ∀ r ∈ S, Grid L E M y r
  positive : ∀ r ∈ S, 0 < r ∧ 0 < y r
  ratio : ∀ r ∈ S, ∀ t ∈ S, t ≤ A*r
  margin : (N+N*A)*E+M*N < L

namespace GridCover
variable (w : GridCover S A N L E M y)
include w

theorem restrict (r : ℕ) : GridCover (S.erase r) A N L E M y := by
  have he : S.erase r ⊆ S := erase_subset _ _
  exact ⟨fun s hs => w.approx s (he hs),fun s hs => w.positive s (he hs),
    fun s hs t ht => w.ratio s (he hs) t (he ht),w.margin⟩

theorem min_letter (hne : S.Nonempty) : ∃ r ∈ S, ∀ s ∈ S, y r * s ≤ y s * r := by
  obtain ⟨r,hr,hs⟩ := S.exists_min_image (fun t => (y t : ℚ) / t) hne
  refine ⟨r,hr,fun s ht => ?_⟩
  have hu := (div_le_div_iff₀ (by exact_mod_cast (w.positive r hr).1 : (0:ℚ) < r)
    (by exact_mod_cast (w.positive s ht).1 : (0:ℚ) < s)).mp (hs s ht)
  exact_mod_cast hu

theorem tail_free (h : Word c (r::u)) (ha : ∀ s ∈ r::u, s ∈ S) (hn : (r::u).length ≤ N)
    (hy : ∀ s ∈ S, y r*s ≤ y s*r) : r ∉ u := by
  intro ht
  obtain ⟨p,q,rfl⟩ := List.append_of_mem ht
  have hp : ∀ s ∈ r::p, s ∈ S := by
    intro s hs
    apply ha s
    simp only [List.mem_cons,List.mem_append] at *
    tauto
  have hr := hp r (by simp)
  exact (not_le_of_gt w.margin) (h.grid_spacing
    (fun s hs => w.approx _ (hp s hs)) (w.positive _ hr).2
    (fun s hs => hy _ (hp s hs)) (fun s hs => w.ratio _ hr _ (hp s hs))
    (by simp only [List.length_cons,List.length_append] at *; omega))


theorem short_word (h : Word c l) (ha : ∀ s ∈ l, s ∈ S) (hn : l.length ≤ N)
    {d : ℕ} (hd : S.card = d) : l.length < 2^d := by
  induction d generalizing c l S with
  | zero =>
    have he := Finset.card_eq_zero.mp hd
    have hl : l = [] := by
      by_contra hu
      obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ hu
      have := ha r hr
      simp [he] at this
    simp [hl]
  | succ d ih =>
    obtain ⟨r,hr,hy⟩ := w.min_letter (card_pos.mp (by omega))
    have hu : (S.erase r).card = d := by rw [card_erase_of_mem hr,hd];omega
    have ww := w.restrict r
    have he (p : List ℕ) (hp : ∀ s ∈ p, s ∈ S) (hf : r ∉ p) :
        ∀ s ∈ p, s ∈ S.erase r :=
      fun s hs => mem_erase.mpr ⟨fun e => hf (e ▸ hs),hp s hs⟩
    rw [pow_succ]
    by_cases hb : r ∈ l
    · obtain ⟨p,q,rfl⟩ := List.append_of_mem hb
      have h₁ : ∀ s ∈ p, s ∈ S := fun s hs => ha s (List.mem_append_left _ hs)
      have h₂ : ∀ s ∈ r::q, s ∈ S := fun s hs => ha s (List.mem_append_right _ hs)
      have hx : r ∉ p := by
        intro hm
        obtain ⟨a,b,rfl⟩ := List.append_of_mem hm
        rw [List.append_assoc,List.cons_append] at h ha hn
        have hb := h.split.2
        have ha' : ∀ s ∈ r::(b++r::q), s ∈ S := fun s hs => ha s (List.mem_append_right _ hs)
        exact w.tail_free hb ha' (by rw [List.length_append] at hn;omega) hy
          (by simp)
      obtain ⟨hl,hr⟩ := h.split
      rw [List.length_append] at hn ⊢
      have hq := w.tail_free hr h₂ (by omega) hy
      cases hr with
      | link _ _ _ _ ht =>
        have hp' := ih ww hl (he _ h₁ hx) (by omega) hu
        have hq' := ih ww ht (he _ (fun s hs => h₂ s (List.mem_cons_of_mem r hs)) hq)
          (by simp only [List.length_cons] at hn;omega) hu
        rw [List.length_cons];omega
    · have := ih ww h (he _ ha hb) hn hu
      omega


theorem length_bound (h : Word c l) (ha : ∀ s ∈ l, s ∈ S) (hn : 2^S.card ≤ N) :
    l.length < 2^S.card := by
  have ht := (h.cut N).1
  have hl := w.short_word ht (fun s hs => ha s (List.take_subset N _ hs))
    (by simp [List.length_take]) rfl
  rw [List.length_take] at hl
  omega

end GridCover
end ZeroSpacing.Word
