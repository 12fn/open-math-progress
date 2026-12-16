import Vlight
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def RowRich (P : ℕ → ℕ → Prop) (R m g t : ℕ) :=
  repeatCount R ≤ ((runHits P R m g (t / jump R)).filter (· < t)).card

lemma not_early {P : ℕ → ℕ → Prop} {R Y m g t : ℕ}
    (hm : 0 < m) (hg : 0 < g) (ht : jump R ≤ t)
    (hk : m * rowQ g t ≤ Y) (hh : RowHit P m g t)
    (hout : rowP m g t ∉ runOut P R Y) :
    RowRich P R m g t := by
  classical
  let i := t/jump R
  have hw := jump_pos R
  have hit : i*jump R ≤ t := Nat.div_mul_le_self ..
  have hi : 0 < i := Nat.div_pos ht hw
  have him : i*(m*g*jump R) ≤ Y := by
    rw [mul_left_comm,mul_assoc]
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hit)).trans ?_
    exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans hk
  have h1 : m*g ≤ Y := by
    have h2 : 1 ≤ t := hw.trans_le ht
    refine (Nat.mul_le_mul_left m ((Nat.le_mul_of_pos_right g h2).trans
      (Nat.le_succ _))).trans hk
  have hmY := (Nat.le_mul_of_pos_right m hg).trans h1
  have hgY := (Nat.le_mul_of_pos_left g hm).trans h1
  have ht' : t < (i+1)*jump R := (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self i)
  by_contra h
  apply hout
  refine mem_biUnion.mpr ⟨(m,g),mem_product.mpr ⟨mem_Icc.mpr ⟨hm,hmY⟩,
    mem_Icc.mpr ⟨hg,hgY⟩⟩,mem_biUnion.mpr ⟨i,
    mem_Icc.mpr ⟨hi,(Nat.le_div_iff_mul_le (by dsimp; positivity)).mpr him⟩,
    mem_image.mpr ⟨t,mem_filter.mpr ⟨?_,lt_of_not_ge h⟩,rfl⟩⟩⟩
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hit,ht'⟩,hh⟩

theorem rich_rows (P : ℕ → ℕ → Prop) :
    Regular fun R p => ∀ m g t : ℕ, 0 < m → 0 < g → jump R ≤ t →
      rowP m g t = p → RowHit P m g t → RowRich P R m g t := by
  refine ⟨_,runOut_light P,?_⟩
  filter_upwards [eventually_ge_atTop 1] with R hr p hp hsc Y hpY hy hout m g t hm hg ht he hh
  subst p
  have h2 := (level_ge R).trans_lt (scale_prime hsc hr)
  have hk : m * rowQ g t ≤ Y := by
    obtain ⟨_,_,hk,he,_⟩ := hh
    obtain ⟨hpk,ho,hs,hn⟩ := witness_shape hp h2.ne' hk he
    have := two_lam_lt (by omega) ho hs hn
    omega
  exact not_early hm hg ht hk hh hout
#print axioms rich_rows
end OMA.A277312
