import Mathlib
namespace ZeroSpacing
open Finset

def square (M : ℕ) := Icc 1 M ×ˢ Icc 1 M
def triangle (M N x y : ℕ) := (square M).filter fun z =>
  Nat.Coprime z.1 z.2 ∧ (x+1)*z.1 + (y+1)*z.2 ≤ N+1

theorem mem_triangle {a b M N x y : ℕ} :
    (a,b) ∈ triangle M N x y ↔
      ((1 ≤ a ∧ a ≤ M) ∧ (1 ≤ b ∧ b ≤ M)) ∧
      Nat.Coprime a b ∧ (x+1)*a + (y+1)*b ≤ N+1 := by
  simp [triangle, square]

theorem tri_size (M N x y : ℕ) :
    (triangle M N x y).card ≤
      (triangle M N x (x+y+1)).card + (triangle M N (x+y+1) y).card + 1 := by
  let l : ℕ × ℕ → ℕ × ℕ := fun (a,b) => (a+b,b)
  let r : ℕ × ℕ → ℕ × ℕ := fun (a,b) => (a,a+b)
  have hs : triangle M N x y ⊆ insert (1,1)
      ((triangle M N x (x+y+1)).image l ∪ (triangle M N (x+y+1) y).image r) := by
    rintro ⟨a,b⟩ hz
    obtain ⟨⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩, hp, ht⟩ := mem_triangle.mp hz
    rcases lt_trichotomy b a with h | h | h
    · apply mem_insert_of_mem
      apply mem_union_left
      refine mem_image.mpr ⟨(a-b,b), mem_triangle.mpr ⟨by omega,
        (Nat.coprime_sub_self_left h.le).mpr hp, ?_⟩, ?_⟩
      · nlinarith only [ht, congrArg (fun k => (x+1)*k) (Nat.sub_add_cancel h.le)]
      · simp [l, Nat.sub_add_cancel h.le]
    · subst b
      have := (Nat.coprime_self a).mp hp
      simp [this]
    · apply mem_insert_of_mem
      apply mem_union_right
      refine mem_image.mpr ⟨(a,b-a), mem_triangle.mpr ⟨by omega,
        (Nat.coprime_sub_self_right h.le).mpr hp, ?_⟩, ?_⟩
      · nlinarith only [ht, congrArg (fun k => (y+1)*k) (Nat.sub_add_cancel h.le)]
      · simp [r, Nat.add_sub_of_le h.le]
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _))

theorem tri_empty {M N x y : ℕ} (h : N < x+y+1) :
    triangle M N x y = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨a,b⟩ hz
  obtain ⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, _, ht⟩ := mem_triangle.mp hz
  have := Nat.le_mul_of_pos_right (x+1) ha
  have := Nat.le_mul_of_pos_right (y+1) hb
  omega

theorem sum_floor (M k : ℕ) (hk : 2 ≤ k) :
    4*k*(∑ d ∈ Ico 2 (k+1), (M/d)^2) + 4*M^2 ≤ 3*k*M^2 := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [sum_Ico_succ_top le_rfl, Ico_self, sum_empty]
    have h := Nat.div_mul_le_self M 2
    nlinarith only [Nat.mul_le_mul h h]
  | succ k hk ih =>
    rw [sum_Ico_succ_top (show 2 ≤ k+1 by omega)]
    have hh := Nat.div_mul_le_self M (k+1)
    have hq : k*(k+1)*(M/(k+1))^2 ≤ M^2 := by
      have h1 := Nat.mul_le_mul_right ((M/(k+1))^2)
        (Nat.mul_le_mul_right (k+1) (Nat.le_succ k))
      nlinarith only [h1, Nat.mul_le_mul hh hh]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
    nlinarith only [Nat.mul_le_mul_left (k+1) ih, hq]

theorem sq_card (M : ℕ) : (square M).card = M^2 := by
  simp [square, Nat.card_Icc, pow_two]

def multiples (M d : ℕ) :=
  (square (M/d)).image (fun z => (d*z.1, d*z.2))

theorem cover {M N : ℕ} (hM : 5*M ≤ N+1) :
    square M ⊆ triangle M N 2 1 ∪ (Ico 2 (M+1)).biUnion (multiples M) := by
  rintro ⟨a,b⟩ hab
  have hh : (1 ≤ a ∧ a ≤ M) ∧ (1 ≤ b ∧ b ≤ M) := by
    simpa [square] using hab
  by_cases h : a.Coprime b
  · exact mem_union_left _ (mem_triangle.mpr ⟨hh,h,by omega⟩)
  let d := a.gcd b
  have hd : 2 ≤ d := by
    have hd1 : d ≠ 1 := h
    have hd2 : 0 < d := Nat.gcd_pos_of_pos_left _ hh.1.1
    omega
  have ha : d ∣ a := Nat.gcd_dvd_left _ _
  have hb : d ∣ b := Nat.gcd_dvd_right _ _
  have hda := Nat.le_of_dvd hh.1.1 ha
  have hdb := Nat.le_of_dvd hh.2.1 hb
  apply mem_union_right
  refine mem_biUnion.mpr ⟨d, mem_Ico.mpr ⟨hd,by omega⟩, ?_⟩
  unfold multiples
  refine mem_image.mpr ⟨(a/d,b/d), ?_, ?_⟩
  · simp only [square, mem_product, mem_Icc]
    exact ⟨⟨Nat.div_pos hda (by omega), Nat.div_le_div_right hh.1.2⟩,
           ⟨Nat.div_pos hdb (by omega), Nat.div_le_div_right hh.2.2⟩⟩
  · simp [Nat.mul_div_cancel' ha, Nat.mul_div_cancel' hb]

theorem tri_lower {M N : ℕ} (hm : 2 ≤ M) (hM : 5*M ≤ N+1) :
    M^2 ≤ 4*(triangle M N 2 1).card := by
  have hs : ((Ico 2 (M+1)).biUnion (multiples M)).card ≤
      ∑ d ∈ Ico 2 (M+1), (M/d)^2 := by
    apply card_biUnion_le.trans
    apply Finset.sum_le_sum
    intro d _
    exact card_image_le.trans (sq_card _).le
  have hh := (card_le_card (cover hM)).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left hs _))
  rw [sq_card] at hh
  have hf := sum_floor M M hm
  have hp : 0 < M := by omega
  have he := Nat.le_of_mul_le_mul_left
    (show M * (4*(∑ d ∈ Ico 2 (M+1), (M/d)^2)) ≤ M * (3*M^2) by
      nlinarith only [hf, Nat.zero_le (M^2)]) hp
  omega

