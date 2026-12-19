import Chart
open Finset
namespace Indicated.Plane
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable {q : ℕ} (D : Plane A B q)

/-- Each point of X has a gain-one line response. -/
def Private (X : Finset A) (Y : Finset B) : Prop :=
  ∀ a ∈ X, ∃ b ∈ D.star a, b ∉ Y ∧ X ∩ D.line b = {a}

variable {D} {X : Finset A} {Y : Finset B}

lemma Private.sub (h : D.Private X Y) {X' Y'} (hx : X' ⊆ X) (hy : Y' ⊆ Y) :
    D.Private X' Y' := by
  intro a ha
  obtain ⟨b,hb,hn,he⟩ := h a (hx ha)
  refine ⟨b,hb,fun h' => hn (hy h'),?_⟩
  rw [eq_singleton_iff_unique_mem]
  refine ⟨mem_inter.mpr ⟨ha,(D.inc _ _).mp hb⟩,?_⟩
  intro c hc
  obtain ⟨h1,h2⟩ := mem_inter.mp hc
  have hh : c ∈ X ∩ D.line b := mem_inter.mpr ⟨hx h1,h2⟩
  rwa [he,mem_singleton] at hh

lemma Wins.private_lower {k} (hw : D.Wins X Y k)
    (hx : D.Private X Y) (hy : D.dual.Private Y X) : X.card + Y.card ≤ k := by
  induction hw with
  | done => simp
  | @point X Y k a ha _ _ _ ih =>
    obtain ⟨b,hb,hn,he⟩ := hx a ha
    specialize ih b hb (hx.sub sdiff_subset (erase_subset ..)) (hy.sub (erase_subset ..) sdiff_subset)
    rw [erase_eq_of_notMem hn] at ih
    have h := card_sdiff_add_card_inter X (D.line b)
    rw [he,card_singleton] at h
    omega
  | @line X Y k b hb _ _ _ ih =>
    obtain ⟨a,ha,hn,he⟩ := hy b hb
    specialize ih a ha (hx.sub (erase_subset ..) sdiff_subset) (hy.sub sdiff_subset (erase_subset ..))
    rw [erase_eq_of_notMem hn] at ih
    have h := card_sdiff_add_card_inter Y (D.star a)
    change Y ∩ D.star a = {b} at he
    rw [he,card_singleton] at h
    omega

section
variable {F : Plane A B 2} {p : A} {l : B}

lemma priv_fano (off : p ∉ F.line l) :
    F.Private ((univ.erase p) \ F.line l) ((univ.erase l) \ F.star p) := by
  intro a ha
  obtain ⟨hap,hal⟩ := mem_sdiff.mp ha
  obtain ⟨m,hm,hp⟩ := join_exists (D := F) (ne_of_mem_erase hap)
  refine ⟨m,(F.inc _ _).mpr hm,fun h => (mem_sdiff.mp h).2 ((F.inc _ _).mpr hp),?_⟩
  have ne : m ≠ l := fun e => off (e ▸ hp)
  obtain ⟨w,hw,hw'⟩ := F.meet_exists ne
  have hwp : w ≠ p := fun e => off (e ▸ hw')
  have haw : a ≠ w := fun e => hal (e ▸ hw')
  have hap' := ne_of_mem_erase hap
  have he : ({a,w,p} : Finset A) = F.line m := by
    refine eq_of_subset_of_card_le (by intro u hu; simp at hu; rcases hu with rfl|rfl|rfl <;> assumption) ?_
    simp [F.onLine,haw,hap',hwp]
  refine eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨ha,hm⟩,?_⟩
  intro c hc
  obtain ⟨hc1,hc2⟩ := mem_inter.mp hc
  rw [← he] at hc2
  simp only [mem_insert,mem_singleton] at hc2
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hc1
  have := ne_of_mem_erase h1
  rcases hc2 with h|rfl|rfl
  · exact h
  · contradiction
  · contradiction

lemma rem_size (off : p ∉ F.line l) : ((univ.erase p) \ F.line l).card = 3 := by
  have hs : F.line l ⊆ univ.erase p := by
    intro a ha
    exact mem_erase.mpr ⟨fun e => off (e ▸ ha),mem_univ _⟩
  rw [card_sdiff_of_subset hs,card_erase_of_mem (mem_univ _),card_univ,F.points,F.onLine]
  decide

lemma after_two {k} (off : p ∉ F.line l)
    (h : F.Wins ((univ.erase p) \ F.line l) ((univ \ F.star p).erase l) k) : 6 ≤ k := by
  have eq : (univ \ F.star p).erase l = (univ.erase l) \ F.star p := by
    ext; simp
  rw [eq] at h
  have hoff : l ∉ F.dual.line p := (F.inc _ _).not.mpr off
  have hh := h.private_lower (priv_fano off) (priv_fano (F := F.dual) hoff)
  have hu : ((univ.erase l) \ F.star p).card = 3 := rem_size (F := F.dual) hoff
  rw [rem_size off, hu] at hh
  exact hh

lemma after_one {k} (h : F.Wins (univ.erase p) (univ \ F.star p) k) : 7 ≤ k := by
  have hu : (univ.erase p).card = 6 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,F.points]; decide
  generalize hx : univ.erase p = X at h hu
  generalize hy : univ \ F.star p = Y at h
  cases h with
  | done => simp at hu
  | line b hb h1 _ =>
    subst X Y
    have off := (F.inc _ _).not.mp (mem_sdiff.mp hb).2
    exact Nat.succ_le_succ (after_two off h1)
  | point a ha _ h2 =>
    subst X Y
    have hap := ne_of_mem_erase ha
    have ht := card_sdiff_add_card_inter (F.star a) (F.star p)
    rw [F.join a p hap,F.through] at ht
    obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (F.star a \ F.star p).card by omega)
    obtain ⟨hl1,hl2⟩ := mem_sdiff.mp hl
    exact Nat.succ_le_succ (after_two ((F.inc _ _).not.mp hl2) (h2 l hl1))

lemma fano_lower {k} (h : F.Wins univ univ k) : 8 ≤ k := by
  have hu : (univ : Finset A).card = 7 := by rw [card_univ,F.points]; decide
  generalize hx : (univ : Finset A) = X at h hu
  generalize hy : (univ : Finset B) = Y at h
  cases h with
  | done => simp at hu
  | point a _ h1 _ =>
    subst X Y
    exact Nat.succ_le_succ (after_one h1)
  | line b _ h1 _ =>
    subst X Y
    exact Nat.succ_le_succ (after_one (F := F.dual) h1.flip)
end
end Indicated.Plane
