import Qkey
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma short_size (p : ℕ) : (shortlist p).card^5 ≤ (2*p)^3 := by
  rcases (shortlist p).eq_empty_or_nonempty with h|h
  · simp [h]
  let m := (shortlist p).max' h
  have hm : m ∈ shortlist p := max'_mem _ _
  have hs : shortlist p ⊆ Icc 1 m := fun u hu => mem_Icc.mpr
    ⟨(mem_Icc.mp (mem_filter.mp hu).1).1,le_max' _ _ hu⟩
  have hc : (shortlist p).card ≤ m := (card_le_card hs).trans (by simp [Nat.card_Icc])
  exact (Nat.pow_le_pow_left hc 5).trans (mem_filter.mp hm).2

lemma index_size {p u : ℕ} (hu : u ∈ shortlist p) :
    (p-u)*carmichael u ≤ (2*p)^2 := by
  obtain ⟨h0,h1⟩ := mem_Icc.mp (mem_filter.mp hu).1
  rw [sq]
  exact Nat.mul_le_mul (by omega) ((lam_le_self h0).trans h1)

lemma number_size {p u w : ℕ} (hp : 1 ≤ p) (hu : u ∈ shortlist p)
    (hw : w ∈ ((p-u)*carmichael u).divisors) :
    keyNumber p u (layers u*w) ≤ (2*p)^9 := by
  let X := 2*p
  have h2 : 2 ≤ X := by unfold X; omega
  have hpu : p ≤ X := by unfold X; omega
  have hu' : u ≤ X := (mem_Icc.mp (mem_filter.mp hu).1).2
  have hφ := (Nat.totient_le u).trans hu'
  have hd : layers u*w ≤ X^3 := by
    have h1 : layers u ≤ X := (Nat.div_le_self ..).trans hφ
    exact (Nat.mul_le_mul h1 ((Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hw).2) (Nat.dvd_of_mem_divisors hw)).trans (index_size hu))).trans_eq (by ring)
  have hc : keySlope u (layers u*w) ≤ X^4 :=
    (Nat.sub_le ..).trans ((Nat.mul_le_mul hd hu').trans_eq (by ring))
  have he : X^4*X + X*X ≤ X^6 := by
    have hi := Nat.pow_le_pow_right (by omega : 0 < X) (by decide : 2 ≤ 5)
    linarith only [hi,Nat.mul_le_mul_right (X^5) h2]
  unfold keyNumber
  exact (Nat.mul_le_mul hd ((Nat.add_le_add (Nat.mul_le_mul hc hpu)
    (Nat.mul_le_mul hφ hu')).trans he)).trans_eq (by unfold X; ring)

lemma union_power {α : Type*} {s : Finset α} {g : α → Finset ℕ} {k B : ℕ} (hk : 0 < k)
    (hb : ∀ a ∈ s, (g a).card^k ≤ B) :
    (s.biUnion g).card^k ≤ s.card^k * B := by
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h,zero_pow hk.ne']
  obtain ⟨a,ha,hm⟩ := exists_max_image s (fun a => (g a).card) h
  have hu : (s.biUnion g).card ≤ s.card * (g a).card := by
    refine card_biUnion_le.trans ?_
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum hm
  refine (Nat.pow_le_pow_left hu k).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (hb a ha)
#print axioms number_size
end OMA.A277312
