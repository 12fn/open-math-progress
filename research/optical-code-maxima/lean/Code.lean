import Linear
import Mathlib.Data.Finset.Prod

namespace OOC
open Finset
abbrev Word (v : ℕ) := Finset (ZMod v)
abbrev Code (v : ℕ) := Finset (Word v)
variable {v k : ℕ}
abbrev Pt (v : ℕ) := ZMod v × ZMod v
def diff (p : Pt v) := p.1 - p.2
def hits (A B : Word v) (t : ZMod v) := (A ×ˢ B).filter fun p => diff p = t
def Auto (A : Word v) := ∀ t ≠ (0 : ZMod v), (hits A A t).card ≤ 2
def Cross (A B : Word v) := ∀ t, (hits A B t).card ≤ 1
def Ooc (k : ℕ) (C : Code v) :=
  (∀ A ∈ C, A.card = k ∧ Auto A) ∧
  ∀ A ∈ C, ∀ B ∈ C, A ≠ B → Cross A B
def Maximum (v k s : ℕ) :=
  (∃ C : Code v, Ooc k C ∧ C.card = s) ∧ ∀ C : Code v, Ooc k C → C.card ≤ s

theorem hits_overlap (A B : Word v) (t : ZMod v) :
    (hits A B t).card = (A ∩ B.image (fun b => b + t)).card := by
  apply card_bij (fun p _ => p.1)
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,he⟩ := mem_filter.mp h
    have h := And.intro (mem_product.mp ha) he
    simp only [diff] at h
    exact mem_inter.mpr ⟨h.1.1,mem_image.mpr ⟨b,h.1.2,by dsimp; rw [← h.2]; abel⟩⟩
  · rintro ⟨a,b⟩ ha ⟨c,d⟩ hc h
    have h1 := (mem_filter.mp ha).2
    have h2 := (mem_filter.mp hc).2
    simp only [diff] at h1 h2
    change a = c at h
    subst c
    have : b = d := by linear_combination h2 - h1
    rw [this]
  · intro a ha
    obtain ⟨ha,h⟩ := mem_inter.mp ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    exact ⟨(b+t,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,by simp [diff]⟩,rfl⟩

theorem pair_forced {α : Type} [DecidableEq α] {A : Finset α} {a b c : α}
    (size : A.card ≤ 2) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (ab : a ≠ b) (ac : a ≠ c) : b = c := by
  by_contra h
  have le : ({a,b,c} : Finset α).card ≤ A.card :=
    card_le_card (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc)))
  rw [card_insert_of_notMem (by simp [ab,ac]),card_pair h] at le
  omega

variable {A B : Word v} {p q : Pt v} {t : ZMod v}
theorem mem_hits : p ∈ hits A B t ↔ p.1 ∈ A ∧ p.2 ∈ B ∧ diff p = t := by
  simp [hits,and_assoc]

theorem nonzero (h : p ∈ A.offDiag) : diff p ≠ 0 :=
  sub_ne_zero.mpr (mem_offDiag.mp h).2.2

theorem hits_of_off (h : p ∈ A.offDiag) : p ∈ hits A A (diff p) :=
  mem_hits.mpr ⟨(mem_offDiag.mp h).1,(mem_offDiag.mp h).2.1,rfl⟩

theorem atMost (auto : Auto A) {D : Finset (Pt v)} (hd : D ⊆ A.offDiag) (t : ZMod v) :
    (D.filter fun p => diff p = t).card ≤ 2 := by
  by_cases ht : t = 0
  · have : (D.filter fun p => diff p = t) = ∅ := by
      ext p
      simp only [mem_filter,notMem_empty,iff_false]
      exact fun h => nonzero (hd h.1) (h.2.trans ht)
    simp [this]
  · apply le_trans _ (auto t ht)
    apply card_le_card
    intro p hp
    obtain ⟨hm,rfl⟩ := mem_filter.mp hp
    exact hits_of_off (hd hm)

theorem many (auto : Auto A) (wt : A.card = k) :
    k*(k-1)/2 ≤ (A.offDiag.image diff).card := by
  have h := card_eq_sum_card_fiberwise (s := A.offDiag) (t := A.offDiag.image diff)
    (f := diff) (fun p hp => mem_image_of_mem _ hp)
  have le := sum_le_sum (s := A.offDiag.image diff) (fun t _ => atMost auto (Subset.refl _) t)
  rw [← h,offDiag_card,wt,sum_const,nsmul_eq_mul,Nat.cast_id] at le
  rw [Nat.mul_sub_one]
  omega

variable [NeZero v]
theorem small_subgroup (auto : Auto A) (wt : A.card = k) (g : ℕ)
    (hg : g.gcd v < k*(k-1)/2) (hz : ∀ a ∈ A, ∀ b ∈ A, (g : ZMod v)*(a-b) = 0) : False := by
  let m := g.gcd v
  have mv : 0 < v := NeZero.pos v
  have mm : 0 < m := Nat.gcd_pos_of_pos_right g mv
  have hc : (A.offDiag.image diff).card ≤ (range m).card := by
    have h (z : ZMod v) (hz' : z ∈ A.offDiag.image diff) :
        m*z.val = v*(m*z.val/v) := by
      obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hz'
      obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hp
      have h0 : ((m*(diff (a,b)).val : ℕ) : ZMod v) = 0 := by
        rw [Nat.cast_mul,ZMod.natCast_zmod_val]
        exact gcd_kill g _ (hz a ha b hb)
      have div := (ZMod.natCast_eq_zero_iff _ _).mp h0
      exact (Nat.mul_div_cancel' div).symm
    apply card_le_card_of_injOn (fun z : ZMod v => m*z.val/v)
    · intro z _
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul mv).mpr (Nat.mul_lt_mul_of_pos_left z.val_lt mm))
    · intro y hy z hz' e
      apply ZMod.val_injective v
      apply Nat.eq_of_mul_eq_mul_left mm
      exact (h y hy).trans ((congrArg (v*·) e).trans (h z hz').symm)
  rw [card_range] at hc
  exact (not_le.mpr hg) ((many auto wt).trans hc)

def forward (p : Pt v) : Bool :=
  (diff p).val < (diff p.swap).val ||
   ((diff p).val == (diff p.swap).val && p.1.val < p.2.val)

def sides (A : Word v) := A.offDiag.filter (fun p => forward p = true)
def supp (A : Word v) := (sides A).image diff

omit [NeZero v] in
theorem side_sub (A : Word v) : sides A ⊆ A.offDiag := filter_subset _ _
omit [NeZero v] in
theorem flip_mem (p : Pt v) : p.swap ∈ A.offDiag ↔ p ∈ A.offDiag := by
  simp only [mem_offDiag,Prod.fst_swap,Prod.snd_swap]
  exact ⟨fun h => ⟨h.2.1,h.1,h.2.2.symm⟩,fun h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩

theorem backward (h : p ∈ A.offDiag) :
    forward p.swap = true ↔ ¬ forward p = true := by
  have ne : p.1.val ≠ p.2.val :=
    fun e => (mem_offDiag.mp h).2.2 (ZMod.val_injective _ e)
  simp only [forward,Prod.swap_swap,Prod.fst_swap,Prod.snd_swap,Bool.or_eq_true,
    Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  omega

theorem sides_card (wt : A.card = k) : (sides A).card = k*(k-1)/2 := by
  let R := A.offDiag.filter fun p => ¬forward p = true
  have eq : (sides A).card = R.card := by
    apply card_bij (fun p _ => p.swap)
    · intro p hp
      obtain ⟨hm,hf⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨(flip_mem _).mpr hm,fun e => (backward hm).mp e hf⟩
    · exact fun _ _ _ _ e => Prod.swap_injective e
    · intro p hp
      obtain ⟨hm,hf⟩ := mem_filter.mp hp
      exact ⟨_,mem_filter.mpr ⟨(flip_mem _).mpr hm,(backward hm).mpr hf⟩,Prod.swap_swap _⟩
  have un : sides A ∪ R = A.offDiag := filter_union_filter_not_eq _ _
  have hd : Disjoint (sides A) R :=
    disjoint_left.mpr (fun _ a b => (mem_filter.mp b).2 (mem_filter.mp a).2)
  have := card_union_of_disjoint hd
  rw [un,offDiag_card,wt,eq] at this
  rw [eq,Nat.mul_sub_one]; omega

theorem capacity (p : Pt v) (hp : p ∈ sides A) :
    (diff p).val ∈ Icc 1 (v/2) := by
  obtain ⟨hm,hf⟩ := mem_filter.mp hp
  have hn := nonzero hm
  have nz := mt (ZMod.val_eq_zero _).mp hn
  let : NeZero (diff p) := ⟨hn⟩
  have rev : diff p.swap = -diff p := (neg_sub _ _).symm
  simp only [forward,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    rev,ZMod.val_neg_of_ne_zero] at hf
  have := (diff p).val_lt
  rw [mem_Icc]; omega

end OOC
