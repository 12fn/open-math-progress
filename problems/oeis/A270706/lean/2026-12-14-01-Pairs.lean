import Squares
namespace A270706.Level
open Finset Real Filter Moment
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

open Grid Sift
open OMA.S_oeis_a270706

lemma rough_bound {m B : ℕ} (hm : 0 < m) (h8 : m%8 = 1)
    (hB : 1 < B) (hle : m < B^4) (h : ∀ p, Inert p → p ∣ m → B < p) :
    badCount m ≤ 2 := by
  have hx : B^badCount m ≤ m := by
    rw [badCount,←prod_pow_eq_pow_sum]
    apply le_trans _ (Nat.prod_factorization_pow_eq_self hm.ne').le
    refine prod_le_prod' fun p hp => ?_
    obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
    unfold badOrder
    split
    · rename_i e
      have hi : Inert p := ⟨h1,by unfold chi at e;split_ifs at e;omega⟩
      exact Nat.pow_le_pow_left (h _ hi h2).le _
    · rw [pow_zero]
      exact one_le_pow₀ h1.pos
  have hlt := (Nat.pow_lt_pow_iff_right hB).mp (hx.trans_lt hle)
  obtain ⟨u,hu⟩ := bad_even h8
  omega

def qualified (n i : ℕ) : Prop :=
  let m := (shift n (i+1)).toNat
  1 < shift n (i+1) ∧ ¬axis n i ∧ badCount m ≤ 2 ∧
    (∀ p, Inert p → p ∣ m → 8*n+1 < p^4) ∧
    ((∃ p q, Inert p ∧ Inert q ∧ p ≠ q ∧ p*q ∣ m) ∨ ∃ v, Represents n v ∧ v.1 = i+1)

def Abundant (n : ℕ) := ∃ S : Finset ℕ, n^249 < S.card^1000 ∧ ∀ i ∈ S, qualified n i

lemma qualifies {n X B i : ℕ} (hn : X^4 < n) (hb : 8*n+1 < B^4)
    (hi : i ∈ live n X B \ axes n X) : qualified n i := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
  obtain ⟨hx,ha⟩ := mem_filter.mp h1
  have hns : ¬axis n i := fun h => h2 (mem_filter.mpr ⟨hx,h⟩)
  have hm := positive_window hn (mem_range.mp hx)
  let m := (shift n (i+1)).toNat
  have he : shift n (i+1) = m := by unfold m;omega
  have hl : m ≤ 8*n+1 := by
    have h0 : 0 ≤ 4*((i:ℤ)+1)^3*(i+1+1) := by positivity
    unfold shift at he
    omega
  have h8 : m%8 = 1 := by have := shift_mod n (i+1);omega
  have hz : (shift n (i+1) : ZMod 5) ≠ 0 :=
    fun h => ha 5 (mem_insert_self ..) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h)
  have h (p) (hp : Inert p) (hd : p ∣ m) : B < p := by
    have hd' : (p:ℤ) ∣ shift n (i+1) := by rw [he];exact_mod_cast hd
    exact outside (fun q hq => ha q (mem_insert_of_mem hq)) hz hp hd'
  have hB : 1 < B := by
    by_contra! e
    have := Nat.pow_le_pow_left e 4
    omega
  refine ⟨hm,hns,rough_bound (by omega : 0 < m) h8 hB (hl.trans_lt hb) h,
    fun p hp hd => hb.trans_le (Nat.pow_le_pow_left (h p hp hd).le _),?_⟩
  by_cases hf : PositiveNorm m
  · exact .inr (from_norm (by omega) he hf)
  left
  refine inert_pair h8 ?_ hf
  rintro ⟨u,hu⟩
  change m = u^2 at hu
  exact hns ⟨u,by rw [he,hu];push_cast;rfl⟩


def removed (t H : ℕ) := excluded t H ∪
  many_axes (t^(100000*H)) (t^(200000*H+1)) (t^(100000*H-3))

lemma removal {H : ℕ} (hH : 10000000 ≤ H) :
    ∀ᶠ t : ℕ in atTop, (removed t H).card ≤ 3*t^(249800*H+2) := by
  filter_upwards [eventually_gt_atTop 1,excluded_bound hH] with t ht he
  apply (card_union_le ..).trans
  rw [show 3*t^(249800*H+2)=2*t^(249800*H+2)+t^(249800*H+2) by ring]
  apply Nat.add_le_add he
  apply le_of_mul_le_mul_right _ (by positivity : 0 < t^(100000*H-3))
  apply (axes_bound ..).trans
  rw [←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

lemma outside_removed {n t H : ℕ} (hH : 10000000 ≤ H) (ht : 1 < t)
    (hn : t^(400000*H) < n) (hu : 8*n+1 ≤ t^(400000*H+1))
    (he : n ∉ removed t H) : Abundant n := by
  have hn' : n < t^(400000*H+1) := by omega
  obtain ⟨he',ha⟩ := not_or.mp (mt mem_union.mpr he)
  obtain ⟨hi,hs⟩ := not_or.mp (mt mem_union.mpr he')
  let X := t^(100000*H)
  let B := t^(100000*H+1)
  have hl : t^(100000*H-2) < (live n X B).card :=
    lt_of_not_ge fun h => hs (mem_filter.mpr ⟨mem_range.mpr hn',regular_of hn' hi,h⟩)
  have hu' : 8*n+1 < (t^(200000*H+1))^2 := by
    rw [←pow_mul]
    exact hu.trans_lt (Nat.pow_lt_pow_right ht (by omega))
  have hl' : (axes n X).card < t^(100000*H-3) :=
    lt_of_not_ge fun h => ha (mem_filter.mpr ⟨mem_range.mpr (by omega),hu',h⟩)
  have hX : X^4 < n := by
    unfold X
    rw [←pow_mul,show 100000*H*4=400000*H by omega]
    exact hn
  have hB : 8*n+1 < B^4 := by
    unfold B
    rw [←pow_mul]
    exact hu.trans_lt (Nat.pow_lt_pow_right ht (by omega))
  refine ⟨_,?_,fun _ h => qualifies hX hB h⟩
  have hv : t^(100000*H-3)*2 ≤ t^(100000*H-2) := by
    apply (Nat.mul_le_mul_left _ ht).trans
    rw [←pow_succ,show 100000*H-3+1=100000*H-2 by omega]
  have hw : t^(100000*H-3) ≤ (live n X B \ axes n X).card := by
    have h1 : (live n X B).card ≤ (live n X B \ axes n X).card + (axes n X).card := card_le_card_sdiff_add_card
    omega
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left hw 1000)
  apply (Nat.pow_lt_pow_left hn' (by decide : 249 ≠ 0)).trans_le
  rw [←pow_mul,←pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

end
end A270706.Level
