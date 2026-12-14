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


theorem flip_triangle (M N x y : ℕ) :
    (triangle M N x y).card ≤ (triangle M N y x).card := by
  apply card_le_card_of_injOn Prod.swap
  · rintro ⟨a,b⟩ h
    obtain ⟨⟨ha,hb⟩,hc,hw⟩ := mem_triangle.mp h
    exact mem_triangle.mpr ⟨⟨hb,ha⟩,hc.symm,by simpa [Nat.add_comm] using hw⟩
  · exact Prod.swap_injective.injOn

theorem tri_loss (M N x d t : ℕ) :
    (triangle M N x d).card ≤ (triangle M N x (d+t)).card +
      t*(min M ((N+1)/(d+1)))^2 := by
  let L := min M ((N+1)/(d+1))
  let S := triangle M N x d \ triangle M N x (d+t)
  let f : ℕ × ℕ → ℕ × ℕ := fun (a,b) => (N+1-((x+1)*a+(d+1)*b),b)
  have hc : S.card ≤ ((range (t*L)) ×ˢ Icc 1 L).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨a,b⟩ h
      obtain ⟨hz,hm⟩ := mem_sdiff.mp h
      obtain ⟨hpair,hcp,hw⟩ := mem_triangle.mp hz
      have hb : b ≤ L := le_min hpair.2.2 ((Nat.le_div_iff_mul_le (by omega : 0 < d+1)).mpr
        (by rw [mul_comm]; omega))
      have he : N+1 < (x+1)*a+(d+t+1)*b :=
        lt_of_not_ge (fun h => hm (mem_triangle.mpr ⟨hpair,hcp,h⟩))
      rw [show d+t+1=d+1+t by omega,Nat.add_mul (d+1) t] at he
      have := Nat.mul_le_mul_left t hb
      exact mem_product.mpr ⟨mem_range.mpr (show N+1-((x+1)*a+(d+1)*b)<t*L by omega),
        mem_Icc.mpr ⟨hpair.2.1,hb⟩⟩
    · rintro ⟨a,b⟩ hp ⟨c,e⟩ hq he
      have h1 := (mem_triangle.mp (mem_sdiff.mp hp).1).2.2
      have h2 := (mem_triangle.mp (mem_sdiff.mp hq).1).2.2
      simp [f] at he
      obtain ⟨he,rfl⟩ := he
      have : a=c := Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+1) (by omega)
      rw [this]
  have hs : triangle M N x d ⊆ triangle M N x (d+t) ∪ S := by
    intro z hz
    by_cases h : z ∈ triangle M N x (d+t)
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hz,h⟩)
  rw [card_product,card_range,Nat.card_Icc, Nat.add_sub_cancel, mul_assoc, ← sq] at hc
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hc _))



theorem tri_square (M N z m : ℕ) (hm : m ≤ M) (hz : 2*(z+1)*m ≤ N+1) :
    m^2+1 ≤ 4*((triangle M N z z).card+1) := by
  by_cases h2 : 2 ≤ m
  · have hs : triangle m (5*m) 2 1 ⊆ triangle M N z z := by
      rintro ⟨a,b⟩ hu
      obtain ⟨⟨ha,hb⟩,hc,_⟩ := mem_triangle.mp hu
      exact mem_triangle.mpr ⟨by omega,hc,by
        nlinarith only [hz,Nat.mul_le_mul_left (z+1) ha.2,Nat.mul_le_mul_left (z+1) hb.2]⟩
    have := (tri_lower (N := 5*m) h2 (by omega)).trans (Nat.mul_le_mul_left 4 (card_le_card hs))
    omega
  · interval_cases m <;> (simp; omega)

theorem loss_bound (M N d t : ℕ) :
    (min M ((N+1)/(d+1)))^2 ≤ 32*(t+1)^2*((triangle M N (d+t) (d+t)).card+1) := by
  let L := min M ((N+1)/(d+1))
  let m := L/(2*(t+1))
  have hml : 2*(t+1)*m ≤ L := Nat.mul_div_le _ _
  have hmn : m ≤ M := (Nat.div_le_self L _).trans (min_le_left _ _)
  have hln : (d+1)*L ≤ N+1 := (Nat.mul_le_mul_left _ (min_le_right _ _)).trans
    (Nat.mul_div_le _ _)
  have hsz : 2*(d+t+1)*m ≤ N+1 := by
    nlinarith only [Nat.mul_le_mul_left (d+1) hml, hln, Nat.zero_le (d*t*m)]
  have hcard := tri_square M N (d+t) m hmn hsz
  have hlt : L < 2*(t+1)*(m+1) := Nat.lt_mul_div_succ _ (by omega)
  have hh : (m+1)^2 ≤ 8*((triangle M N (d+t) (d+t)).card+1) := by
    have hq : 2*m ≤ m^2 + 1 := by cases m <;> nlinarith
    nlinarith only [hcard,hq,Nat.zero_le ((triangle M N (d+t) (d+t)).card)]
  calc
    _ ≤ (2*(t+1)*(m+1))^2 := Nat.pow_le_pow_left hlt.le _
    _ = 4*(t+1)^2*(m+1)^2 := by ring
    _ ≤ 4*(t+1)^2 * (8*((triangle M N (d+t) (d+t)).card+1)) := Nat.mul_le_mul_left _ hh
    _ = _ := by ring


theorem pivot_budget (M N x y t : ℕ) :
    (triangle M N x y).card ≤
      (triangle M N x (x+y+1+t)).card + (triangle M N (x+y+1+t) y).card + 1 +
      64*8^t*((triangle M N (x+y+1+t) (x+y+1+t)).card+1) := by
  let d := x+y+1
  let L := min M ((N+1)/(d+1))
  have h1 := tri_loss M N x d t
  have h2 := (flip_triangle M N d y).trans ((tri_loss M N y d t).trans
    (Nat.add_le_add_right (flip_triangle M N y (d+t)) _))
  have hp : t*(t+1)^2 ≤ 8^t := by
    have h : t+1 ≤ 2^t := Nat.lt_two_pow_self
    calc
      _ ≤ 2^t*(2^t)^2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h _)
      _ = 8^t := by rw [← pow_mul, mul_comm t 2, pow_mul, ← mul_pow]; norm_num
  have hh : 2*(t*L^2) ≤ 64*8^t*((triangle M N (d+t) (d+t)).card+1) := by
    calc
      _ ≤ 2*(t*(32*(t+1)^2*((triangle M N (d+t) (d+t)).card+1))) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left t (loss_bound M N d t))
      _ = 64*(t*(t+1)^2)*((triangle M N (d+t) (d+t)).card+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 hp)
  have h0 := tri_size M N x y
  unfold L d at *
  omega



#print axioms ZeroSpacing.pivot_budget
