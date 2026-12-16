import Mathlib
namespace OMA.S_oeis_a347943

def q (m : ℕ) : ℕ := (Nat.Partition.distincts m).card

open PowerSeries
open scoped PowerSeries.WithPiTopology

noncomputable def qSeries : ℤ⟦X⟧ := PowerSeries.mk (fun n => (q n : ℤ))

lemma qSeries_hasProd : HasProd (fun i : ℕ => (1 + X^(i+1) : ℤ⟦X⟧)) qSeries := by
  simpa [qSeries, q, Nat.Partition.countRestricted_two, Finset.sum_range_succ] using
    (Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℤ (m := 2) (by decide))

lemma expanded_pentagonal_hasProd :
    HasProd (fun i : ℕ => (1 - X^((i+1)*2) : ℤ⟦X⟧))
      (PowerSeries.expand 2 (by decide) (pentagonalSeries ℤ)) := by
  have h := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at h ⊢
  intro n
  have hprod (s : Finset ℕ) :
      (∏ i ∈ s, (1-X^((i+1)*2) : ℤ⟦X⟧)) =
        PowerSeries.expand 2 (by decide) (∏ i ∈ s, (1-X^(i+1) : ℤ⟦X⟧)) := by
    simp only [map_prod, map_sub, map_one, map_pow, expand_X]
    congr 1
    funext i
    rw [← pow_mul, Nat.mul_comm 2]
  simp_rw [hprod, PowerSeries.coeff_expand]
  by_cases hn : 2 ∣ n
  · simpa only [if_pos hn] using h (n/2)
  · simp only [if_neg hn]
    exact tendsto_const_nhds

lemma qSeries_mul_pentagonal :
    qSeries * pentagonalSeries ℤ = PowerSeries.expand 2 (by decide) (pentagonalSeries ℤ) := by
  have h := qSeries_hasProd.mul (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ)
  have h' : HasProd (fun i : ℕ => (1-X^((i+1)*2) : ℤ⟦X⟧))
      (qSeries * pentagonalSeries ℤ) := by
    have he : (fun i : ℕ => (1-X^((i+1)*2) : ℤ⟦X⟧)) =
        (fun i : ℕ => (1+X^(i+1))*(1-X^(i+1))) := by
      funext i
      simp only [pow_mul]
      ring
    rw [he]
    exact h
  exact h'.unique expanded_pentagonal_hasProd


lemma q_pentagonal_recurrence (n : ℕ) :
    (q n : ℤ) =
      (if 2 ∣ n then (pentagonalSeries ℤ).coeff (n/2) else 0) -
        ∑ i ∈ Finset.range n, (q i : ℤ) * (pentagonalSeries ℤ).coeff (n-i) := by
  have h := congrArg (PowerSeries.coeff (R := ℤ) n) qSeries_mul_pentagonal
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_expand, Finset.sum_range_succ] at h
  have h0 : (pentagonalSeries ℤ).coeff 0 = 1 := by
    simpa [pentagonal] using PowerSeries.coeff_pentagonalSeries_pentagonal ℤ 0
  simp only [qSeries, PowerSeries.coeff_mk, Nat.sub_self, h0, mul_one] at h
  omega



lemma pentagonal_index_bound (k : ℤ) :
    -(pentagonal k : ℤ) ≤ k ∧ k ≤ (pentagonal k : ℤ) := by
  have he := two_mul_natCast_pentagonal k
  have hs := sq_nonneg k
  constructor
  · by_cases hk : 0 ≤ k
    · nlinarith
    · have hk' : k ≤ -1 := by omega
      nlinarith [mul_nonneg (show 0 ≤ -k by omega) (show 0 ≤ -k-1 by omega)]
  · by_cases hk : k ≤ 0
    · nlinarith
    · have hk' : 1 ≤ k := by omega
      nlinarith [mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ k-1 by omega)]

def eCoeff (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (2*n+1),
    if pentagonal ((i : ℤ) - n) = n then (Int.negOnePow ((i : ℤ) - n) : ℤ) else 0

lemma eCoeff_eq (n : ℕ) : eCoeff n = (pentagonalSeries ℤ).coeff n := by
  by_cases hn : ∃ k, pentagonal k = n
  · obtain ⟨k, rfl⟩ := hn
    obtain ⟨hlo,hhi⟩ := pentagonal_index_bound k
    let i := (k + (pentagonal k : ℤ)).toNat
    have hi : i ∈ Finset.range (2*pentagonal k+1) := by
      simp only [Finset.mem_range]
      dsimp [i]
      omega
    have hie : (i : ℤ) - pentagonal k = k := by dsimp [i]; omega
    unfold eCoeff
    rw [Finset.sum_eq_single i]
    · rw [hie, if_pos rfl, PowerSeries.coeff_pentagonalSeries_pentagonal]
      simp only [Int.cast_id]
    · intro j hj hji
      apply if_neg
      intro he
      have hk := pentagonal_injective he
      have : j = i := by omega
      exact hji this
    · exact fun h => (h hi).elim
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hn]
    apply Finset.sum_eq_zero
    intro k hk
    exact if_neg (fun h => hn ⟨_,h⟩)

lemma q_euler_recurrence (n : ℕ) :
    (q n : ℤ) = (if 2 ∣ n then eCoeff (n/2) else 0) -
      ∑ i ∈ Finset.range n, (q i : ℤ) * eCoeff (n-i) := by
  simp only [eCoeff_eq]
  exact q_pentagonal_recurrence n



lemma q_eq_of_euler_certificate {N : ℕ} (v : ℕ → ℕ)
    (hv : ∀ n : Fin (N+1), (v n : ℤ) = (if 2 ∣ n.val then eCoeff (n.val/2) else 0) -
      ∑ i ∈ Finset.range n.val, (v i : ℤ) * eCoeff (n.val-i))
    {n : ℕ} (hn : n ≤ N) : q n = v n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hq := q_euler_recurrence n
    have he : (∑ i ∈ Finset.range n, (q i : ℤ) * eCoeff (n-i)) =
        ∑ i ∈ Finset.range n, (v i : ℤ) * eCoeff (n-i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [ih i hi' (by omega)]
    rw [he] at hq
    have hc := hv ⟨n, by omega⟩
    dsimp at hc
    exact_mod_cast hq.trans hc.symm

def qArray : Array ℕ := #[1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104, 122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585, 668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2048, 2304, 2590, 2910, 3264, 3658, 4097, 4582, 5120, 5718, 6378, 7108, 7917, 8808, 9792, 10880, 12076, 13394, 14848, 16444, 18200, 20132, 22250, 24576, 27130, 29927, 32992, 36352, 40026, 44046, 48446, 53250, 58499, 64234, 70488, 77312, 84756, 92864, 101698, 111322, 121792, 133184, 145578, 159046, 173682, 189586, 206848, 225585, 245920, 267968, 291874, 317788, 345856, 376256, 409174, 444793, 483330, 525016, 570078, 618784, 671418, 728260, 789640, 855906, 927406, 1004544, 1087744, 1177438, 1274118, 1378304, 1490528, 1611388, 1741521, 1881578, 2032290, 2194432, 2368800, 2556284, 2757826, 2974400, 3207086, 3457027, 3725410, 4013544, 4322816, 4654670, 5010688, 5392550, 5802008, 6240974, 6711480, 7215644, 7755776, 8334326, 8953856, 9617150, 10327156, 11086968, 11899934, 12769602, 13699699, 14694244, 15757502, 16893952, 18108418, 19406016, 20792120, 22272512, 23853318, 25540982, 27342421, 29264960, 31316314, 33504746, 35839008, 38328320, 40982540, 43812110, 46828032, 50042056, 53466624, 57114844, 61000704, 65139008, 69545358, 74236384, 79229676, 84543782, 90198446, 96214550, 102614114, 109420549, 116658616, 124354422, 132535702, 141231780, 150473568, 160293888, 170727424, 181810744, 193582642, 206084096, 219358315, 233451098, 248410816, 264288462, 281138048, 299016608, 317984256, 338104630, 359444904, 382075868, 406072422, 431513602, 458482688, 487067746]

def eArray : Array ℤ := #[1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def qArrayValue (n : ℕ) : ℕ := qArray[n]?.getD 0
def eArrayValue (n : ℕ) : ℤ := eArray[n]?.getD 0

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

lemma eArray_certificate : ∀ n : Fin 201, eCoeff n = eArrayValue n := by decide

lemma qArray_raw_certificate : ∀ n : Fin 201,
    (qArrayValue n : ℤ) = (if 2 ∣ n.val then eArrayValue (n.val/2) else 0) -
      ∑ i ∈ Finset.range n.val, (qArrayValue i : ℤ) * eArrayValue (n.val-i) := by
  decide

lemma qArray_certificate : ∀ n : Fin 201,
    (qArrayValue n : ℤ) = (if 2 ∣ n.val then eCoeff (n.val/2) else 0) -
      ∑ i ∈ Finset.range n.val, (qArrayValue i : ℤ) * eCoeff (n.val-i) := by
  intro n
  have ht := eArray_certificate ⟨n.val/2, by omega⟩
  have hs : (∑ i ∈ Finset.range n.val, (qArrayValue i : ℤ) * eCoeff (n.val-i)) =
      ∑ i ∈ Finset.range n.val, (qArrayValue i : ℤ) * eArrayValue (n.val-i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [eArray_certificate ⟨n.val-i, by omega⟩]
  rw [ht, hs]
  exact qArray_raw_certificate n

lemma q_eq_array {n : ℕ} (hn : n ≤ 200) : q n = qArrayValue n :=
  q_eq_of_euler_certificate qArrayValue qArray_certificate hn

end OMA.S_oeis_a347943
