import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Rooks and equal attack counts, from Friedman's November 2011 problem. -/
namespace Rooks
open Finset
abbrev Square (n : ℕ) := Fin n × Fin n
abbrev Board (n : ℕ) := Finset (Square n)
variable {n : ℕ} (B : Board n)

/-- A ray contributes one if it contains a rook. Only the nearest can attack. -/
def along (f g : Square n → Fin n) (p : Square n) : ℕ :=
  (if ∃ q ∈ B, f q = f p ∧ g q < g p then 1 else 0) +
  (if ∃ q ∈ B, f q = f p ∧ g p < g q then 1 else 0)

def attacks (p : Square n) : ℕ :=
  along B Prod.fst Prod.snd p + along B Prod.snd Prod.fst p

def bin (i : ℕ) := Bᶜ.filter (fun p => attacks B p = i)

def Balanced (b : ℕ) : Prop :=
  ∃ t : ℕ, 0 < t ∧ (∀ i ≤ b, (bin B i).card = t) ∧
    ∀ p ∉ B, attacks B p ≤ b

def rows := B.image Prod.fst
def cols := B.image Prod.snd
def mixed := (rows B ×ˢ (cols B)ᶜ) ∪ ((rows B)ᶜ ×ˢ cols B)

variable {B} {p : Square n}

theorem mem_bin {i : ℕ} : p ∈ bin B i ↔ p ∉ B ∧ attacks B p = i := by
  simp [bin]

theorem mem_mixed : p ∈ mixed B ↔
    (p.1 ∈ rows B ∧ p.2 ∉ cols B) ∨ (p.1 ∉ rows B ∧ p.2 ∈ cols B) := by
  simp [mixed]

theorem rook_active (hp : p ∈ B) : p.1 ∈ rows B ∧ p.2 ∈ cols B :=
  ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩

theorem along_bounds (f g : Square n → Fin n)
    (sep : ∀ x y, f x = f y → g x = g y → x = y) (hp : p ∉ B) :
    (f p ∈ B.image f → 1 ≤ along B f g p ∧ along B f g p ≤ 2) ∧
    (f p ∉ B.image f → along B f g p = 0) := by
  unfold along
  constructor
  · intro h
    obtain ⟨q, hq, he⟩ := mem_image.mp h
    rcases lt_trichotomy (g q) (g p) with hlt | heq | hgt
    · rw [if_pos (show ∃ x ∈ B, f x = f p ∧ g x < g p from ⟨q,hq,he,hlt⟩)]
      split <;> omega
    · exact (hp (sep q p he heq ▸ hq)).elim
    · rw [if_pos (show ∃ x ∈ B, f x = f p ∧ g p < g x from ⟨q,hq,he,hgt⟩)]
      split <;> omega
  · intro h
    have hn : ∀ q ∈ B, f q ≠ f p := fun q hq e => h (mem_image.mpr ⟨q,hq,e⟩)
    rw [if_neg (by rintro ⟨q,hq,e,_⟩; exact hn q hq e),
        if_neg (by rintro ⟨q,hq,e,_⟩; exact hn q hq e)]

theorem row_bounds (hp : p ∉ B) :
    (p.1 ∈ rows B → 1 ≤ along B Prod.fst Prod.snd p ∧ along B Prod.fst Prod.snd p ≤ 2) ∧
    (p.1 ∉ rows B → along B Prod.fst Prod.snd p = 0) :=
  along_bounds _ _ (fun _ _ => Prod.ext) hp

theorem col_bounds (hp : p ∉ B) :
    (p.2 ∈ cols B → 1 ≤ along B Prod.snd Prod.fst p ∧ along B Prod.snd Prod.fst p ≤ 2) ∧
    (p.2 ∉ cols B → along B Prod.snd Prod.fst p = 0) :=
  along_bounds _ _ (fun _ _ h k => Prod.ext k h) hp

/-- Local classification of all vacancies by the status of their two lines. -/
theorem classify (hp : p ∉ B) :
    (attacks B p = 0 ↔ p.1 ∉ rows B ∧ p.2 ∉ cols B) ∧
    (p ∈ mixed B → 1 ≤ attacks B p ∧ attacks B p ≤ 2) ∧
    (attacks B p = 1 → p ∈ mixed B) ∧
    (3 ≤ attacks B p → p.1 ∈ rows B ∧ p.2 ∈ cols B) := by
  obtain ⟨hr,hr'⟩ := row_bounds hp
  obtain ⟨hc,hc'⟩ := col_bounds hp
  rw [mem_mixed]
  unfold attacks
  by_cases h : p.1 ∈ rows B <;> by_cases k : p.2 ∈ cols B <;>
    simp [h,k] at * <;> omega

theorem mixed_vacant (h : p ∈ mixed B) : p ∉ B := by
  intro hp
  obtain ⟨hr,hc⟩ := rook_active hp
  rcases mem_mixed.mp h with h'|h'
  · exact h'.2 hc
  · exact h'.1 hr

theorem zero_bin (B : Board n) : bin B 0 = (rows B)ᶜ ×ˢ (cols B)ᶜ := by
  ext p
  rw [mem_bin, mem_product, mem_compl, mem_compl]
  constructor
  · exact fun ⟨hp,e⟩ => (classify hp).1.mp e
  · intro h
    have hp : p ∉ B := fun h' => h.1 (rook_active h').1
    exact ⟨hp,(classify hp).1.mpr h⟩

theorem mixed_count (B : Board n) :
    (mixed B).card = (rows B).card * (cols B)ᶜ.card + (rows B)ᶜ.card * (cols B).card := by
  unfold mixed
  rw [card_union_of_disjoint, card_product, card_product]
  exact disjoint_left.mpr fun _ h k => mem_compl.mp (mem_product.mp k).1 (mem_product.mp h).1

theorem mixed_le (B : Board n) :
    (mixed B).card ≤ (bin B 1).card + (bin B 2).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro p h
  have hp := mixed_vacant h
  have := (classify hp).2.1 h
  rw [mem_union, mem_bin, mem_bin]
  exact (show attacks B p = 1 ∨ attacks B p = 2 by omega).imp (And.intro hp) (And.intro hp)

theorem full_one (h : ∀ p ∉ B, attacks B p ≤ 1) : mixed B = bin B 1 := by
  ext p
  rw [mem_bin]
  constructor
  · intro hm
    have hp := mixed_vacant hm
    exact ⟨hp, le_antisymm (h p hp) ((classify hp).2.1 hm).1⟩
  · exact fun ⟨hp,e⟩ => (classify hp).2.2.1 e

theorem room_for_three (B : Board n) :
    B.card + (bin B 3).card ≤ (rows B).card * (cols B).card := by
  have hd : Disjoint B (bin B 3) :=
    disjoint_left.mpr fun _ h k => (mem_bin.mp k).1 h
  rw [← card_union_of_disjoint hd, ← card_product]
  apply card_le_card
  intro p h
  rw [mem_product]
  rcases mem_union.mp h with h'|h'
  · exact rook_active h'
  · obtain ⟨hp,e⟩ := mem_bin.mp h'
    exact (classify hp).2.2.2 e.ge

/-- Active lines containing just one rook. -/
def singles (B : Board n) (f : Square n → Fin n) :=
  (B.image f).filter fun i => (B.filter fun q => f q = i).card = 1

theorem many_singles (B : Board n) (f : Square n → Fin n) :
    2 * (B.image f).card - B.card ≤ (singles B f).card := by
  have hm : Set.MapsTo f ↑B ↑(B.image f) := fun _ h => mem_image_of_mem _ h
  have hs : (∑ _i ∈ B.image f, (2 : ℕ)) ≤ B.card + (singles B f).card := by
    unfold singles
    rw [card_filter, card_eq_sum_card_fiberwise hm, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    obtain ⟨q,hq,e⟩ := mem_image.mp hi
    have hp : 0 < (B.filter fun z => f z = i).card :=
      card_pos.mpr ⟨q,mem_filter.mpr ⟨hq,e⟩⟩
    split <;> omega
  simp at hs
  omega

theorem along_single (f g : Square n → Fin n) (hi : f p ∈ singles B f) :
    along B f g p ≤ 1 := by
  have hu := card_le_one.mp (mem_filter.mp hi).2.le
  unfold along
  split
  · rename_i hl
    split
    · rename_i hr
      obtain ⟨q,hq,hf,hlt⟩ := hl
      obtain ⟨s,hs,hg,hgt⟩ := hr
      have e := hu q (mem_filter.mpr ⟨hq,hf⟩) s (mem_filter.mpr ⟨hs,hg⟩)
      subst s
      exact (lt_asymm hlt hgt).elim
    · exact le_refl _
  · split <;> omega

theorem forced (B : Board n) :
    (2*(rows B).card - B.card) * (cols B)ᶜ.card +
    (rows B)ᶜ.card * (2*(cols B).card - B.card) ≤ (bin B 1).card := by
  apply le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ (many_singles B Prod.fst))
    (Nat.mul_le_mul_left _ (many_singles B Prod.snd)))
  rw [← card_product, ← card_product, ← card_union_of_disjoint]
  · apply card_le_card
    intro p h
    rcases mem_union.mp h with h|h
    · obtain ⟨hr,hc⟩ := mem_product.mp h
      have h' := mem_compl.mp hc
      have hrow : p.1 ∈ rows B := (mem_filter.mp hr).1
      have hv := mixed_vacant (mem_mixed.mpr (Or.inl ⟨hrow,h'⟩))
      have hlo := ((row_bounds hv).1 hrow).1
      have hhi := along_single (p := p) Prod.fst Prod.snd hr
      rw [mem_bin, attacks, (col_bounds hv).2 h']
      exact ⟨hv, by omega⟩
    · obtain ⟨hr,hc⟩ := mem_product.mp h
      have h' := mem_compl.mp hr
      have hcol : p.2 ∈ cols B := (mem_filter.mp hc).1
      have hv := mixed_vacant (mem_mixed.mpr (Or.inr ⟨h',hcol⟩))
      have hlo := ((col_bounds hv).1 hcol).1
      have hhi := along_single (p := p) Prod.snd Prod.fst hc
      rw [mem_bin, attacks, (row_bounds hv).2 h']
      exact ⟨hv, by omega⟩
  · exact disjoint_left.mpr fun _ h k =>
      mem_compl.mp (mem_product.mp k).1 (mem_filter.mp (mem_product.mp h).1).1

theorem occupied_pos (h : 0 < (bin B 1).card) : 0 < B.card := by
  obtain ⟨p,hp⟩ := card_pos.mp h
  obtain ⟨hv,e⟩ := mem_bin.mp hp
  apply card_pos.mpr
  rcases mem_mixed.mp ((classify hv).2.2.1 e) with h'|h'
  · obtain ⟨q,hq,_⟩ := mem_image.mp h'.1
    exact ⟨q,hq⟩
  · obtain ⟨q,hq,_⟩ := mem_image.mp h'.2
    exact ⟨q,hq⟩

theorem total {b t : ℕ} (he : ∀ i ≤ b, (bin B i).card = t)
    (hu : ∀ p ∉ B, attacks B p ≤ b) :
    B.card + (b+1) * t = n*n := by
  have hm : Set.MapsTo (attacks B) ↑Bᶜ ↑(range (b+1)) := by
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (hu p (mem_compl.mp hp)))
  have hc := card_eq_sum_card_fiberwise hm
  change Bᶜ.card = ∑ i ∈ range (b+1), (bin B i).card at hc
  have hv : Bᶜ.card = (b+1) * t := by
    rw [hc, sum_congr rfl (g := fun _ => t) (fun i hi => he i (Nat.le_of_lt_succ (mem_range.mp hi)))]
    simp
  rw [← hv, Nat.add_comm, card_compl_add_card]
  simp [Square]

/-- Bounding the mixed area by twice the zero bin forces the active rectangle
to be no larger than the rectangle of zeros. -/
theorem area {u v r c : ℕ} (hpos : 0 < r*c) (hr : u + r = n) (hc : v + c = n)
    (h : u*c + r*v ≤ r*c + r*c) : u*v ≤ r*c := by
  have hs : n * (r+c) ≤ (r+c) * (r+c) := by
    have ht : n * (r+c) ≤ 4*r*c := by
      nlinarith only [congrArg (· * c) hr, congrArg (r * ·) hc, h]
    rcases le_total r c with hrc | hcr
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hrc
      nlinarith only [ht, Nat.zero_le (d*d)]
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hcr
      nlinarith only [ht, Nat.zero_le (d*d)]
  have hz : r+c ≠ 0 := by
    intro hz
    have : r = 0 := by omega
    simp [this] at hpos
  have hn := Nat.le_of_mul_le_mul_right hs (Nat.pos_of_ne_zero hz)
  have hu : u ≤ c := by omega
  have hv : v ≤ r := by omega
  rw [Nat.mul_comm r c]
  exact Nat.mul_le_mul hu hv

theorem split_lines (S : Finset (Fin n)) : S.card + Sᶜ.card = n := by
  rw [Nat.add_comm, card_compl_add_card, Fintype.card_fin]

/-- The first four frequencies alone are inconsistent if positive and equal. -/
theorem no_four_equal (B : Board n) {t : ℕ} (ht : 0 < t)
    (h0 : (bin B 0).card = t) (h1 : (bin B 1).card = t)
    (h2 : (bin B 2).card = t) (h3 : (bin B 3).card = t) : False := by
  rw [zero_bin, card_product] at h0
  have hm := mixed_le B
  rw [mixed_count, h1, h2, ← h0] at hm
  have ha := area (h0.symm ▸ ht) (split_lines (rows B)) (split_lines (cols B)) hm
  have hroom := room_for_three B
  have hk := occupied_pos (B := B) (h1.symm ▸ ht)
  omega

theorem no_long (B : Board n) {b : ℕ} (hb : 3 ≤ b) : ¬ Balanced B b := by
  rintro ⟨t,ht,h,_⟩
  exact no_four_equal B ht (h 0 (by omega)) (h 1 (by omega)) (h 2 (by omega)) (h 3 hb)

/-- Necessary arithmetic test for [0,1], in the active line counts. -/
def OneTest (n u v : ℕ) : Prop :=
  let r := n-u
  let c := n-v
  0 < u ∧ 0 < v ∧ 0 < r*c ∧ u*c + r*v = r*c
  deriving Decidable

theorem one_test (h : Balanced B 1) : OneTest n (rows B).card (cols B).card := by
  obtain ⟨t,ht,he,hu⟩ := h
  have h0 := he 0 (by decide)
  have h1 := he 1 le_rfl
  obtain ⟨p,hp⟩ := card_pos.mp (occupied_pos (B := B) (h1.symm ▸ ht))
  have hm := full_one hu
  rw [zero_bin, card_product, card_compl, card_compl, Fintype.card_fin] at h0
  rw [← hm, mixed_count, card_compl, card_compl, Fintype.card_fin] at h1
  exact ⟨card_pos.mpr ⟨_, (rook_active hp).1⟩, card_pos.mpr ⟨_, (rook_active hp).2⟩,
    h0.symm ▸ ht, h1.trans h0.symm⟩

/-- Necessary arithmetic test for [0,2]. Restore the total explicitly,
since subtraction in the natural numbers truncates. -/
def TwoTest (n u v : ℕ) : Prop :=
  let r := n-u
  let c := n-v
  let t := r*c
  let k := n*n - 3*t
  0 < t ∧ k + 3*t = n*n ∧ u ≤ k ∧ v ≤ k ∧ k ≤ u*v ∧
    (2*u-k)*c + r*(2*v-k) ≤ t
  deriving Decidable

theorem two_test (h : Balanced B 2) : TwoTest n (rows B).card (cols B).card := by
  obtain ⟨t,ht,he,hu⟩ := h
  have h0 := he 0 (by decide)
  have h1 := he 1 (by decide)
  have hk : B.card + 3*t = n*n := total he hu
  have hle : B.card ≤ (rows B).card * (cols B).card := by
    rw [← card_product]
    exact card_le_card (fun _ hp => mem_product.mpr (rook_active hp))
  rw [zero_bin, card_product, card_compl, card_compl, Fintype.card_fin] at h0
  unfold TwoTest
  dsimp only
  rw [h0, Nat.sub_eq_of_eq_add hk.symm]
  refine ⟨ht,hk,card_image_le,card_image_le,hle,?_⟩
  simpa only [card_compl, Fintype.card_fin, h1] using forced B

theorem one_exhausted_7 : ∀ u v : Fin 8, ¬ OneTest 7 u.val v.val := by decide +kernel
theorem one_exhausted_8 : ∀ u v : Fin 9, ¬ OneTest 8 u.val v.val := by decide +kernel
theorem two_exhausted_7 : ∀ u v : Fin 8, ¬ TwoTest 7 u.val v.val := by decide +kernel

def index (s : Finset (Fin n)) : Fin (n+1) :=
  ⟨s.card, Nat.lt_succ_of_le (by simpa using card_le_univ s)⟩

theorem seven (B : Board 7) (b : ℕ) (hb : 1 ≤ b) : ¬ Balanced B b := by
  rcases (show b = 1 ∨ b = 2 ∨ 3 ≤ b by omega) with rfl | rfl | hb'
  · exact fun h => one_exhausted_7 (index (rows B)) (index (cols B)) (one_test h)
  · exact fun h => two_exhausted_7 (index (rows B)) (index (cols B)) (two_test h)
  · exact no_long B hb'

theorem eight (B : Board 8) (b : ℕ) (hb : 1 ≤ b) (h2 : b ≠ 2) : ¬ Balanced B b := by
  rcases (show b = 1 ∨ 3 ≤ b by omega) with rfl | hb'
  · exact fun h => one_exhausted_8 (index (rows B)) (index (cols B)) (one_test h)
  · exact no_long B hb'

theorem item7 :
    (∀ B : Board 7, ¬ Balanced B 1 ∧ ¬ Balanced B 2 ∧ ¬ Balanced B 3 ∧ ¬ Balanced B 4) ∧
    (∀ B : Board 8, ¬ Balanced B 1 ∧ ¬ Balanced B 3 ∧ ¬ Balanced B 4) := by
  exact ⟨fun B => ⟨seven B 1 (by decide), seven B 2 (by decide),
      seven B 3 (by decide), seven B 4 (by decide)⟩,
    fun B => ⟨eight B 1 (by decide) (by decide), eight B 3 (by decide) (by decide),
      eight B 4 (by decide) (by decide)⟩⟩

/- The neighbouring, already illustrated, [0,2] cell on the eight-board. -/

/-- Empty lines strictly between two active lines. -/
def gaps (s : Finset (Fin n)) := sᶜ.filter fun i =>
  (∃ j ∈ s, j < i) ∧ (∃ j ∈ s, i < j)

theorem gap_bound (s : Finset (Fin n)) : (gaps s).card ≤ n - s.card := by
  have h : (gaps s).card ≤ sᶜ.card := card_filter_le _ _
  simpa only [card_compl, Fintype.card_fin] using h

theorem both_rays (f g : Square n → Fin n) :
    along B f g p = 2 ↔ (∃ q ∈ B, f q = f p ∧ g q < g p) ∧
      (∃ q ∈ B, f q = f p ∧ g p < g q) := by
  unfold along
  split <;> split <;> simp_all

theorem doubles_full (hf : B = rows B ×ˢ cols B) :
    bin B 2 = (rows B ×ˢ gaps (cols B)) ∪ (gaps (rows B) ×ˢ cols B) := by
  ext p
  simp only [mem_bin, mem_union, mem_product, gaps, mem_filter, mem_compl]
  by_cases hr : p.1 ∈ rows B
  · by_cases hc : p.2 ∈ cols B
    · have h : p ∈ B := hf.symm ▸ mem_product.mpr ⟨hr,hc⟩
      simp [h,hr,hc]
    · have hp := mixed_vacant (mem_mixed.mpr (Or.inl ⟨hr,hc⟩))
      simp only [hp, not_false_eq_true, true_and, attacks, (col_bounds hp).2 hc,
        Nat.add_zero, both_rays, hr, hc, not_true_eq_false, false_and, or_false]
      constructor
      · rintro ⟨⟨q,hq,_,hq'⟩,⟨w,hw,_,hw'⟩⟩
        exact ⟨⟨_,(rook_active hq).2,hq'⟩,⟨_,(rook_active hw).2,hw'⟩⟩
      · rintro ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩
        exact ⟨⟨(p.1,a),hf.symm ▸ mem_product.mpr ⟨hr,ha⟩,rfl,ha'⟩,
               ⟨(p.1,b),hf.symm ▸ mem_product.mpr ⟨hr,hb⟩,rfl,hb'⟩⟩
  · by_cases hc : p.2 ∈ cols B
    · have hp := mixed_vacant (mem_mixed.mpr (Or.inr ⟨hr,hc⟩))
      simp only [hp, not_false_eq_true, true_and, attacks, (row_bounds hp).2 hr,
        Nat.zero_add, both_rays, hr, hc, false_and, false_or, and_true]
      constructor
      · rintro ⟨⟨q,hq,_,hq'⟩,⟨w,hw,_,hw'⟩⟩
        exact ⟨⟨_,(rook_active hq).1,hq'⟩,⟨_,(rook_active hw).1,hw'⟩⟩
      · rintro ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩
        exact ⟨⟨(a,p.2),hf.symm ▸ mem_product.mpr ⟨ha,hc⟩,rfl,ha'⟩,
               ⟨(b,p.2),hf.symm ▸ mem_product.mpr ⟨hb,hc⟩,rfl,hb'⟩⟩
    · have hp : p ∉ B := fun h => hr (rook_active h).1
      have hz := (classify hp).1.mpr ⟨hr,hc⟩
      simp [hr,hc,hz]

theorem full_equation (he : B.card = (rows B).card * (cols B).card) :
    (bin B 2).card = (rows B).card * (gaps (cols B)).card +
      (gaps (rows B)).card * (cols B).card := by
  have hf : B = rows B ×ˢ cols B :=
    eq_of_subset_of_card_le (fun _ hp => mem_product.mpr (rook_active hp))
      (by rw [card_product, he])
  rw [doubles_full hf, card_union_of_disjoint, card_product, card_product]
  exact disjoint_left.mpr fun _ h k =>
    mem_compl.mp (mem_filter.mp (mem_product.mp k).1).1 (mem_product.mp h).1

theorem small_eight : ∀ u v : Fin 9, TwoTest 8 u.val v.val →
    64 - 3*((8-u.val)*(8-v.val)) < 16 →
    (u.val = 5 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 5) := by decide +kernel

theorem eight_lower (B : Board 8) (h : Balanced B 2) : 16 ≤ B.card := by
  have ht := two_test h
  obtain ⟨t,_,he,hu⟩ := h
  have h0 := he 0 (by decide)
  rw [zero_bin, card_product, card_compl, card_compl, Fintype.card_fin] at h0
  have hk : B.card + 3*t = 64 := total he hu
  by_contra! hlt
  have hs : ((rows B).card = 5 ∧ (cols B).card = 2) ∨
      ((rows B).card = 2 ∧ (cols B).card = 5) := by
    apply small_eight (index (rows B)) (index (cols B)) ht
    change 64 - 3*((8-(rows B).card)*(8-(cols B).card)) < 16
    omega
  have haf : B.card = (rows B).card * (cols B).card := by
    rcases hs with ⟨hr,hc⟩ | ⟨hr,hc⟩ <;> rw [hr,hc] at h0 ⊢ <;> omega
  have hd := full_equation haf
  rw [he 2 le_rfl] at hd
  have ha := gap_bound (rows B)
  have hb := gap_bound (cols B)
  rcases hs with ⟨hr,hc⟩ | ⟨hr,hc⟩ <;>
    rw [hr,hc] at h0 hd <;> omega

/-- The GS diagram, indexing from zero. -/
def used : Finset (Fin 8) := {1,2,5,6}
def exampleBoard : Board 8 := used ×ˢ used

set_option maxHeartbeats 2000000 in
theorem example_ok : exampleBoard.card = 16 ∧ Balanced exampleBoard 2 := by
  refine ⟨by decide +kernel, 16, by decide, ?_, ?_⟩
  · have h : ∀ i : Fin 3, (bin exampleBoard i.val).card = 16 := by decide +kernel
    exact fun i hi => h ⟨i,Nat.lt_succ_of_le hi⟩
  · decide +kernel

theorem minimum_eight : (∃ B : Board 8, B.card = 16 ∧ Balanced B 2) ∧
    ∀ B : Board 8, Balanced B 2 → 16 ≤ B.card :=
  ⟨⟨exampleBoard,example_ok⟩,eight_lower⟩

#print axioms no_four_equal
#print axioms seven
#print axioms eight
#print axioms item7
#print axioms minimum_eight
end Rooks
