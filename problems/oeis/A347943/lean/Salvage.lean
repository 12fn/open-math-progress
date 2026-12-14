import Mathlib

namespace OMA.S_oeis_a347943

def q (m : ℕ) : ℕ := (Nat.Partition.distincts m).card
noncomputable def a (n : ℕ) : ℕ := Set.ncard {mk : ℕ × ℕ | q mk.1 + q mk.2 = n}

lemma q_eq_odds (n : ℕ) : q n = (Nat.Partition.odds n).card :=
  (Nat.Partition.card_odds_eq_card_distincts n).symm

private def addOne {n : ℕ} (p : Nat.Partition n) : Nat.Partition (n+1) where
  parts := 1 ::ₘ p.parts
  parts_pos := by simp only [Multiset.mem_cons]; intro i hi; rcases hi with rfl | hi; omega; exact p.parts_pos hi
  parts_sum := by simp [p.parts_sum, Nat.add_comm]

lemma q_monotone : Monotone q := by
  apply monotone_nat_of_le_succ
  intro n
  rw [q_eq_odds, q_eq_odds]
  apply Finset.card_le_card_of_injOn (fun p => addOne p)
  · intro p hp
    simp only [Finset.mem_coe, Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro i hi
    simp only [addOne, Multiset.mem_cons] at hi
    rcases hi with rfl | hi
    · decide
    · exact hp i hi
  · intro p hp r hr he
    apply Nat.Partition.ext
    simpa [addOne] using congrArg Nat.Partition.parts he

lemma q_pos (n : ℕ) : 0 < q n := by
  apply Finset.card_pos.mpr
  refine ⟨Nat.Partition.indiscrete n, ?_⟩
  simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (Multiset.nodup_singleton n).filter _

private lemma addOne_mem {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Nat.Partition.odds n) : addOne p ∈ Nat.Partition.odds (n+1) := by
  simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
    Finset.mem_univ, true_and] at hp ⊢
  intro i hi
  simp only [addOne, Multiset.mem_cons] at hi
  rcases hi with rfl | hi
  · decide
  · exact hp i hi

private lemma oddPartition_without_one (n : ℕ) (hn : 5 ≤ n) :
    ∃ p ∈ Nat.Partition.odds (n+1), 1 ∉ p.parts := by
  by_cases he : Even (n+1)
  · let p : Nat.Partition (n+1) :=
      { parts := 3 ::ₘ (n-2) ::ₘ 0
        parts_pos := by simp only [Multiset.mem_cons, Multiset.mem_cons, Multiset.notMem_zero, or_false]; intros i hi; omega
        parts_sum := by simp; omega }
    refine ⟨p, ?_, ?_⟩
    · simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
        Finset.mem_univ, true_and]
      intro i hi
      simp only [p, Multiset.mem_cons, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hi
      rcases hi with rfl | rfl
      · decide
      · simp only [Nat.even_iff] at he ⊢
        omega
    · simp only [p, Multiset.mem_cons, Multiset.mem_cons, Multiset.notMem_zero, or_false]
      omega
  · refine ⟨Nat.Partition.indiscrete (n+1), ?_, ?_⟩
    · simp [Nat.Partition.odds, Nat.Partition.restricted,
        Nat.Partition.indiscrete_parts, Nat.odd_iff, Nat.even_iff] at he ⊢
      omega
    · simp
      omega

lemma q_lt_succ {n : ℕ} (hn : 5 ≤ n) : q n < q (n+1) := by
  rw [q_eq_odds, q_eq_odds]
  have hinj : Function.Injective (@addOne n) := by
    intro p r h
    apply Nat.Partition.ext
    simpa [addOne] using congrArg Nat.Partition.parts h
  rw [← Finset.card_image_of_injective _ hinj]
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.image_subset_iff.mpr (fun _ hp => addOne_mem hp), ?_⟩
  obtain ⟨p, hp, h1⟩ := oddPartition_without_one n hn
  intro heq
  rw [← heq] at hp
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
  exact h1 (by simp [addOne])

lemma index_le_q_add_four (n : ℕ) : n ≤ q n + 4 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : 5 ≤ n
    · have := q_lt_succ hn
      omega
    · have := q_pos (n+1)
      omega

lemma pair_indices_bounded {n i j : ℕ} (h : q i + q j = n) :
    i < n + 4 ∧ j < n + 4 := by
  have := index_le_q_add_four i
  have := index_le_q_add_four j
  have := q_pos i
  have := q_pos j
  omega

lemma pairs_finite (n : ℕ) :
    Set.Finite {ij : ℕ × ℕ | q ij.1 + q ij.2 = n} := by
  apply (Finset.finite_toSet ((Finset.range (n+4)) ×ˢ (Finset.range (n+4)))).subset
  intro ij hij
  simpa only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] using pair_indices_bounded hij



def subsetCount (k n : ℕ) : ℕ :=
  ∑ s ∈ (Finset.Icc 1 k).powerset, if ∑ x ∈ s, x = n then 1 else 0

lemma subsetCount_zero (n : ℕ) : subsetCount 0 n = if n = 0 then 1 else 0 := by
  simp only [subsetCount, Finset.Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1),
    Finset.powerset_empty, Finset.sum_singleton, Finset.sum_empty]
  simp only [eq_comm]

lemma subsetCount_succ (k n : ℕ) :
    subsetCount (k+1) n = subsetCount k n +
      if k+1 ≤ n then subsetCount k (n-(k+1)) else 0 := by
  have he : Finset.Icc 1 (k+1) = insert (k+1) (Finset.Icc 1 k) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hn : k+1 ∉ Finset.Icc 1 k := by simp
  simp only [subsetCount, he, Finset.sum_powerset_insert hn]
  congr 1
  by_cases hk : k+1 ≤ n
  · simp only [if_pos hk]
    apply Finset.sum_congr rfl
    intro s hs
    have hns : k+1 ∉ s := fun h => hn (Finset.mem_powerset.mp hs h)
    rw [Finset.sum_insert hns]
    have heq : (k+1 + ∑ x ∈ s, x) = n ↔ (∑ x ∈ s, x) = n-(k+1) := by omega
    simp only [heq]
  · simp only [if_neg hk]
    apply Finset.sum_eq_zero
    intro s hs
    have hns : k+1 ∉ s := fun h => hn (Finset.mem_powerset.mp hs h)
    rw [Finset.sum_insert hns]
    split_ifs with h
    · omega
    · rfl

lemma q_eq_subsetCount (n : ℕ) : q n = subsetCount n n := by
  rw [q, subsetCount, Finset.sum_boole, Nat.cast_id]
  apply Finset.card_bij (fun p hp => p.parts.toFinset)
  · intro p hp
    have hnd : p.parts.Nodup := (Finset.mem_filter.mp hp).2
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro x hx
      have hm : x ∈ p.parts := Multiset.mem_toFinset.mp hx
      exact Finset.mem_Icc.mpr ⟨p.parts_pos hm, p.le_of_mem_parts hm⟩
    · have hv : p.parts.toFinset.val = p.parts := by
        rw [Multiset.toFinset_val, hnd.dedup]
      change (p.parts.toFinset.val.map id).sum = n
      rw [hv]
      simpa using p.parts_sum
  · intro p hp r hr h
    apply Nat.Partition.ext
    have hp' : p.parts.Nodup := (Finset.mem_filter.mp hp).2
    have hr' : r.parts.Nodup := (Finset.mem_filter.mp hr).2
    have hh := congrArg Finset.val h
    simpa only [Multiset.toFinset_val, hp'.dedup, hr'.dedup] using hh
  · intro s hs
    obtain ⟨hb, hsum⟩ := Finset.mem_filter.mp hs
    have hb' := Finset.mem_powerset.mp hb
    let p : Nat.Partition n :=
      { parts := s.val
        parts_pos := by
          intro i hi
          exact (Finset.mem_Icc.mp (hb' hi)).1
        parts_sum := by simpa using hsum }
    refine ⟨p, ?_, ?_⟩
    · simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact s.nodup
    · simp [p]

def countRec : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | k+1, n => countRec k n + if k+1 ≤ n then countRec k (n-(k+1)) else 0

lemma countRec_eq (k n : ℕ) : countRec k n = subsetCount k n := by
  induction k generalizing n with
  | zero => exact (subsetCount_zero n).symm
  | succ k ih => simp only [countRec, subsetCount_succ, ih]

lemma q_eq_countRec (n : ℕ) : q n = countRec n n := by
  rw [countRec_eq, q_eq_subsetCount]


lemma q_five : q 5 = 3 := by rw [q_eq_countRec]; decide

lemma q_strictMono_tail : StrictMono (fun n => q (n+5)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  simpa only [Nat.add_right_comm n 1 5] using q_lt_succ (n := n+5) (by omega)

lemma q_injective_large {i j : ℕ} (hi : 5 ≤ i) (hj : 5 ≤ j)
    (h : q i = q j) : i = j := by
  have h' : q ((i-5)+5) = q ((j-5)+5) := by simpa [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj]
  have := q_strictMono_tail.injective h'
  omega

lemma pair_indices_of_le_q {n B i j : ℕ} (hB : n ≤ q B)
    (h : q i + q j = n) : i < B ∧ j < B := by
  have hi : 0 < q i := q_pos i
  have hj : 0 < q j := q_pos j
  constructor
  · by_contra hh
    have := q_monotone (show B ≤ i by omega)
    omega
  · by_contra hh
    have := q_monotone (show B ≤ j by omega)
    omega

def pairsBelow (B n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range B) ×ˢ (Finset.range B)).filter (fun ij => q ij.1 + q ij.2 = n)

lemma a_eq_card_pairsBelow {n B : ℕ} (hB : n ≤ q B) :
    a n = (pairsBelow B n).card := by
  rw [a, ← Set.ncard_coe_finset]
  congr 1
  ext ij
  simp only [pairsBelow, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Set.mem_setOf_eq]
  exact ⟨fun h => ⟨pair_indices_of_le_q hB h, h⟩, fun h => h.2⟩

lemma a_eq_card_bounded (n : ℕ) : a n = (pairsBelow (n+4) n).card := by
  rw [a, ← Set.ncard_coe_finset]
  congr 1
  ext ij
  simp only [pairsBelow, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Set.mem_setOf_eq]
  exact ⟨fun h => ⟨pair_indices_bounded h, h⟩, fun h => h.2⟩

lemma pairsBelow_card_decomposition (B n : ℕ) :
    (pairsBelow B n).card =
      2 * ((pairsBelow B n).filter (fun ij => ij.1 < ij.2)).card +
        ((Finset.range B).filter (fun i => 2*q i = n)).card := by
  let s := pairsBelow B n
  have hswap : (s.filter (fun ij => ij.1 < ij.2)).card =
      (s.filter (fun ij => ij.2 < ij.1)).card := by
    apply Finset.card_bij (fun ij _ => ij.swap)
    · intro ij hij
      simpa [s, pairsBelow, Nat.add_comm, and_assoc, and_left_comm, and_comm] using hij
    · intro ij hij kl hkl he
      exact Prod.swap_injective he
    · intro ij hij
      refine ⟨ij.swap, ?_, Prod.swap_swap ij⟩
      simpa [s, pairsBelow, Nat.add_comm, and_assoc, and_left_comm, and_comm] using hij
  have hdiag : (s.filter (fun ij => ij.1 = ij.2)).card =
      ((Finset.range B).filter (fun i => 2*q i = n)).card := by
    apply Finset.card_bij (fun ij _ => ij.1)
    · intro ij hij
      simp only [s, pairsBelow, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij ⊢
      rcases hij with ⟨⟨⟨hi, hj⟩, hs⟩, he⟩
      exact ⟨hi, by rw [he] at hs ⊢; omega⟩
    · intro ij hij kl hkl he
      have hi := (Finset.mem_filter.mp hij).2
      have hk := (Finset.mem_filter.mp hkl).2
      exact Prod.ext he (by omega)
    · intro i hi
      refine ⟨(i,i), ?_, rfl⟩
      simpa [s, pairsBelow, two_mul] using hi
  have hpart : s.card = (s.filter (fun ij => ij.1 < ij.2)).card +
      (s.filter (fun ij => ij.2 < ij.1)).card +
      (s.filter (fun ij => ij.1 = ij.2)).card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := s) (p := fun ij => ij.1 < ij.2)
    have h2 := Finset.card_filter_add_card_filter_not
      (s := s.filter (fun ij => ¬ij.1 < ij.2)) (p := fun ij => ij.2 < ij.1)
    have he1 : (s.filter (fun ij => ¬ij.1 < ij.2)).filter (fun ij => ij.2 < ij.1) =
        s.filter (fun ij => ij.2 < ij.1) := by
          apply Finset.ext
          intro ij
          simp only [Finset.mem_filter]
          constructor
          · intro h; exact ⟨h.1.1, h.2⟩
          · intro h; exact ⟨⟨h.1, by omega⟩, h.2⟩
    have he2 : (s.filter (fun ij => ¬ij.1 < ij.2)).filter (fun ij => ¬ij.2 < ij.1) =
        s.filter (fun ij => ij.1 = ij.2) := by
          apply Finset.ext
          intro ij
          simp only [Finset.mem_filter]
          constructor
          · intro h; exact ⟨h.1.1, by omega⟩
          · intro h; exact ⟨⟨h.1, by omega⟩, by omega⟩
    rw [he1, he2] at h2
    omega
  dsimp [s] at hpart hswap hdiag
  omega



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

lemma sqrt_pentagonal (k : ℤ) : Nat.sqrt (24*pentagonal k+1) = (6*k-1).natAbs := by
  have he := two_mul_natCast_pentagonal k
  have hs : ((24*pentagonal k+1 : ℕ) : ℤ) = (6*k-1)^2 := by push_cast; nlinarith
  have hn : 24*pentagonal k+1 = (6*k-1).natAbs^2 := by
    have hh := congrArg Int.natAbs hs
    simpa only [Int.natAbs_natCast, Int.natAbs_pow] using hh
  rw [hn, pow_two, Nat.sqrt_eq]

lemma pentagonal_candidates (k : ℤ) :
    k = ((Nat.sqrt (24*pentagonal k+1)+1)/6 : ℕ) ∨
    k = -(((Nat.sqrt (24*pentagonal k+1)-1)/6 : ℕ) : ℤ) := by
  rw [sqrt_pentagonal]
  by_cases hk : 1 ≤ k
  · left
    have hh := Int.natAbs_of_nonneg (show 0 ≤ 6*k-1 by omega)
    omega
  · right
    have hh := Int.ofNat_natAbs_of_nonpos (show 6*k-1 ≤ 0 by omega)
    omega

def fastECoeff (n : ℕ) : ℤ :=
  let s := Nat.sqrt (24*n+1)
  let kp : ℤ := (((s+1)/6 : ℕ) : ℤ)
  let km : ℤ := -(((s-1)/6 : ℕ) : ℤ)
  if pentagonal kp = n then (Int.negOnePow kp : ℤ)
  else if pentagonal km = n then (Int.negOnePow km : ℤ) else 0

lemma fastECoeff_eq (n : ℕ) : fastECoeff n = (PowerSeries.pentagonalSeries ℤ).coeff n := by
  unfold fastECoeff
  dsimp only
  split_ifs with hp hm
  · simpa only [hp, Int.cast_id] using
      (PowerSeries.coeff_pentagonalSeries_pentagonal ℤ
        (((Nat.sqrt (24*n+1)+1)/6 : ℕ) : ℤ)).symm
  · simpa only [hm, Int.cast_id] using
      (PowerSeries.coeff_pentagonalSeries_pentagonal ℤ
        (-(((Nat.sqrt (24*n+1)-1)/6 : ℕ) : ℤ))).symm
  · symm
    apply PowerSeries.coeff_pentagonalSeries_eq_zero
    rintro ⟨k, hk⟩
    have hc := pentagonal_candidates k
    rw [hk] at hc
    rcases hc with hc | hc
    · apply hp
      rw [← hc]
      exact hk
    · apply hm
      rw [← hc]
      exact hk


lemma eArray_fast_certificate : ∀ n : Fin 201, fastECoeff n = eArrayValue n := by decide +kernel

lemma eArray_certificate : ∀ n : Fin 201, eCoeff n = eArrayValue n := by
  intro n
  rw [eCoeff_eq, ← fastECoeff_eq]
  exact eArray_fast_certificate n

lemma qArray_raw_certificate : ∀ n : Fin 201,
    (qArrayValue n : ℤ) = (if 2 ∣ n.val then eArrayValue (n.val/2) else 0) -
      ∑ i ∈ Finset.range n.val, (qArrayValue i : ℤ) * eArrayValue (n.val-i) := by
  decide +kernel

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



lemma diagonal_card_le_one {n B : ℕ} (hn : 6 < n) :
    ((Finset.range B).filter (fun i => 2*q i = n)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨_, hi⟩ := Finset.mem_filter.mp hi
  obtain ⟨_, hj⟩ := Finset.mem_filter.mp hj
  have hil : 5 ≤ i := by
    by_contra h
    have := q_monotone (show i ≤ 5 by omega)
    rw [q_five] at this
    omega
  have hjl : 5 ≤ j := by
    by_contra h
    have := q_monotone (show j ≤ 5 by omega)
    rw [q_five] at this
    omega
  exact q_injective_large hil hjl (by omega)

lemma diagonal_card_eq_one {n B k : ℕ} (hn : 6 < n) (hk : k < B)
    (he : 2*q k = n) :
    ((Finset.range B).filter (fun i => 2*q i = n)).card = 1 := by
  have hl := diagonal_card_le_one (B := B) hn
  have hp : 0 < ((Finset.range B).filter (fun i => 2*q i = n)).card :=
    Finset.card_pos.mpr ⟨k, by simp [hk, he]⟩
  omega

lemma no_progression_of_claim
    (hmain : ∀ n : ℕ, 29696 < n → a n ∈ ({0,1,2,4,6} : Finset ℕ))
    {i j k : ℕ} (hk : 29696 < 2*q k) (he : q i + q j = 2*q k) : i = j := by
  let n := 2*q k
  have hiB := pair_indices_bounded he
  have hkB : k < n+4 := (pair_indices_bounded (i := k) (j := k) (n := n)
    (by dsimp [n]; omega)).1
  have hd := diagonal_card_eq_one (B := n+4) (n := n) (k := k) (by dsimp [n]; omega) hkB rfl
  have hc := pairsBelow_card_decomposition (n+4) n
  rw [← a_eq_card_bounded, hd] at hc
  have hm := hmain n hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  have hz : ((pairsBelow (n+4) n).filter (fun ij => ij.1 < ij.2)).card = 0 := by omega
  have heq : (pairsBelow (n+4) n).filter (fun ij => ij.1 < ij.2) = ∅ := Finset.card_eq_zero.mp hz
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hmem : (i,j) ∈ (pairsBelow (n+4) n).filter (fun ij => ij.1 < ij.2) := by
      simp only [pairsBelow, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hiB, he⟩, hij⟩
    rw [heq] at hmem
    exact Finset.notMem_empty _ hmem
  · have hmem : (j,i) ∈ (pairsBelow (n+4) n).filter (fun ij => ij.1 < ij.2) := by
      simp only [pairsBelow, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨hiB.2, hiB.1⟩, by omega⟩, hji⟩
    rw [heq] at hmem
    exact Finset.notMem_empty _ hmem


def upperCount (n : ℕ) : ℕ :=
  ((pairsBelow (n+4) n).filter (fun ij => ij.1 < ij.2)).card

def diagonalCount (n : ℕ) : ℕ :=
  ((Finset.range (n+4)).filter (fun i => 2*q i = n)).card

lemma a_decomposition (n : ℕ) : a n = 2*upperCount n + diagonalCount n := by
  rw [a_eq_card_bounded]
  exact pairsBelow_card_decomposition (n+4) n

lemma diagonalCount_le_one {n : ℕ} (hn : 6 < n) : diagonalCount n ≤ 1 :=
  diagonal_card_le_one hn

lemma diagonalCount_pos_iff (n : ℕ) : 0 < diagonalCount n ↔ ∃ k, 2*q k = n := by
  rw [diagonalCount, Finset.card_pos, Finset.filter_nonempty_iff]
  constructor
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    have hB : k < n+4 := (pair_indices_bounded (i := k) (j := k) (by omega : q k+q k=n)).1
    exact ⟨k, Finset.mem_range.mpr hB, hk⟩

lemma odd_a_iff {n : ℕ} (hn : 6 < n) : Odd (a n) ↔ ∃ k, 2*q k = n := by
  rw [← diagonalCount_pos_iff, Nat.odd_iff, a_decomposition]
  have hd := diagonalCount_le_one hn
  omega

lemma allowed_iff {n : ℕ} (hn : 6 < n) :
    a n ∈ ({0,1,2,4,6} : Finset ℕ) ↔
      upperCount n ≤ 3 ∧ ((∃ k, 2*q k = n) → upperCount n = 0) := by
  rw [← diagonalCount_pos_iff, a_decomposition]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hd := diagonalCount_le_one hn
  omega

lemma conjecture_equiv :
    (∀ n : ℕ, 29696 < n → a n ∈ ({0,1,2,4,6} : Finset ℕ)) ↔
    (∀ n : ℕ, 29696 < n → upperCount n ≤ 3 ∧
      ((∃ k, 2*q k = n) → upperCount n = 0)) := by
  constructor
  · intro h n hn
    exact (allowed_iff (by omega)).mp (h n hn)
  · intro h n hn
    exact (allowed_iff (by omega)).mpr (h n hn)

def allowed : Finset ℕ := {0,1,2,4,6}

def runCheck (cutoff x c : ℕ) : List ℕ → Bool
  | [] => decide (x ≤ cutoff ∨ c ∈ allowed)
  | y :: ys => if y = x then runCheck cutoff x (c+1) ys
    else decide (x ≤ cutoff ∨ c ∈ allowed) && runCheck cutoff y 1 ys

lemma count_cons_normal (n x : ℕ) (xs : List ℕ) :
    (x::xs).count n = xs.count n + (if n=x then 1 else 0) := by
  simp only [List.count_cons, beq_iff_eq, eq_comm (a := x) (b := n)]

lemma runCheck_sound {cutoff x c : ℕ} {xs : List ℕ}
    (hs : (x :: xs).Pairwise (· ≤ ·)) (hc : runCheck cutoff x c xs = true) :
    ∀ n, cutoff < n → xs.count n + (if n = x then c else 0) ∈ allowed := by
  induction xs generalizing x c with
  | nil =>
    intro n hn
    simp only [runCheck, decide_eq_true_eq] at hc
    by_cases he : n = x
    · simp only [List.count_nil, he, if_pos rfl, zero_add]
      exact hc.resolve_left (by omega)
    · simp [he, allowed]
  | cons y ys ih =>
    obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp hs
    have hxy : x ≤ y := hfirst y (by simp)
    by_cases he : y = x
    · subst y
      simp only [runCheck, if_pos rfl] at hc
      have hi := ih htail hc
      intro n hn
      have h := hi n hn
      by_cases hn' : n = x <;> simp_all [count_cons_normal, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · simp only [runCheck, if_neg he, Bool.and_eq_true, decide_eq_true_eq] at hc
      have hi := ih htail hc.2
      intro n hn
      by_cases hn' : n = x
      · subst n
        have hnot : x ∉ y :: ys := by
          intro hm
          rcases List.mem_cons.mp hm with heq | hm
          · exact he heq.symm
          · have hyz := (List.pairwise_cons.mp htail).1 x hm
            omega
        have hz := List.count_eq_zero.mpr hnot
        simp only [hz, if_pos rfl, zero_add]
        exact hc.1.resolve_left (by omega)
      · have h := hi n hn
        simpa [count_cons_normal, hn', Nat.add_comm] using h

def countsCheck (cutoff : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => runCheck cutoff x 1 xs

lemma countsCheck_sound {cutoff : ℕ} {xs : List ℕ}
    (hs : xs.Pairwise (· ≤ ·)) (hc : countsCheck cutoff xs = true) :
    ∀ n, cutoff < n → xs.count n ∈ allowed := by
  cases xs with
  | nil => simp [allowed]
  | cons x xs =>
    intro n hn
    have h := runCheck_sound hs hc n hn
    simpa [count_cons_normal, Nat.add_comm] using h

def allSums (v : ℕ → ℕ) (B : ℕ) : List ℕ :=
  (List.range B).flatMap (fun i => (List.range B).map (fun j => v i + v j))

lemma count_map_eq_sum (v : ℕ → ℕ) (xs : List ℕ) (n : ℕ) :
    (xs.map v).count n = (xs.map (fun i => if v i = n then 1 else 0)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, List.count_cons, Nat.add_comm]

lemma allSums_count (v : ℕ → ℕ) (B n : ℕ) :
    (allSums v B).count n =
      (((Finset.range B) ×ˢ (Finset.range B)).filter (fun ij => v ij.1+v ij.2=n)).card := by
  have hc : (((Finset.range B) ×ˢ (Finset.range B)).filter
      (fun ij => v ij.1+v ij.2=n)).card =
      ∑ ij ∈ (Finset.range B) ×ˢ (Finset.range B), if v ij.1+v ij.2=n then 1 else 0 := by
    symm
    exact Finset.sum_boole _ _
  rw [hc, Finset.sum_product]
  simp only [allSums, List.count_flatMap, Function.comp_def, count_map_eq_sum]
  rw [← List.sum_toFinset _ List.nodup_range]
  simp only [List.toFinset_range]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← List.sum_toFinset _ List.nodup_range]
  simp only [List.toFinset_range]

lemma sorted_sums_check_sound (v : ℕ → ℕ) (B cutoff : ℕ)
    (hc : countsCheck cutoff ((allSums v B).mergeSort (fun x y => decide (x ≤ y))) = true) :
    ∀ n, cutoff < n →
      (((Finset.range B) ×ˢ (Finset.range B)).filter (fun ij => v ij.1+v ij.2=n)).card ∈ allowed := by
  intro n hn
  have hs := List.pairwise_mergeSort' (· ≤ ·) (allSums v B)
  have hh := countsCheck_sound hs hc n hn
  have hp := (List.mergeSort_perm (allSums v B) (fun x y => decide (x ≤ y))).count_eq n
  rw [hp, allSums_count] at hh
  exact hh



def mergeSafe : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | d+1, x::xs, y::ys => if x ≤ y then x :: mergeSafe d xs (y::ys)
    else y :: mergeSafe d (x::xs) ys

lemma mergeSafe_eq (d : ℕ) (xs ys : List ℕ) (hd : xs.length+ys.length ≤ d) :
    mergeSafe d xs ys = xs.merge ys (fun x y => decide (x ≤ y)) := by
  induction d generalizing xs ys with
  | zero =>
    have hx : xs = [] := by simpa using (show xs.length = 0 by omega)
    have hy : ys = [] := by simpa using (show ys.length = 0 by omega)
    subst xs; subst ys
    simp [mergeSafe, List.merge]
  | succ d ih =>
    cases xs with
    | nil => simp [mergeSafe, List.merge]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeSafe, List.merge]
      | cons y ys =>
        simp only [List.length_cons] at hd
        simp only [mergeSafe, List.merge, decide_eq_true_eq]
        split_ifs
        · congr 1; apply ih; simp; omega
        · congr 1; apply ih; simp; omega

def sortSafe : ℕ → List ℕ → List ℕ
  | 0, xs => xs
  | d+1, xs => if xs.length ≤ 1 then xs else
    mergeSafe xs.length (sortSafe d (xs.take (xs.length/2))) (sortSafe d (xs.drop (xs.length/2)))

lemma sortSafe_perm (d : ℕ) (xs : List ℕ) : (sortSafe d xs).Perm xs := by
  induction d generalizing xs with
  | zero => simp [sortSafe]
  | succ d ih =>
    simp only [sortSafe]
    split_ifs
    · exact List.Perm.refl _
    · have hl := ih (xs.take (xs.length/2))
      have hr := ih (xs.drop (xs.length/2))
      have hlen : (sortSafe d (xs.take (xs.length/2))).length +
          (sortSafe d (xs.drop (xs.length/2))).length ≤ xs.length := by
        rw [hl.length_eq, hr.length_eq, List.length_take, List.length_drop]
        omega
      rw [mergeSafe_eq _ _ _ hlen]
      apply (List.merge_perm_append _).trans
      simpa only [List.take_append_drop] using hl.append hr

private lemma sorted_of_length_le_one (xs : List ℕ) (h : xs.length ≤ 1) :
    xs.Pairwise (· ≤ ·) := by
  cases xs with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y ys => simp at h

lemma sortSafe_sorted (d : ℕ) (xs : List ℕ) (hd : xs.length ≤ 2^d) :
    (sortSafe d xs).Pairwise (· ≤ ·) := by
  induction d generalizing xs with
  | zero => exact sorted_of_length_le_one xs (by simpa using hd)
  | succ d ih =>
    simp only [sortSafe]
    split_ifs with hs
    · exact sorted_of_length_le_one xs hs
    · have hl := sortSafe_perm d (xs.take (xs.length/2))
      have hr := sortSafe_perm d (xs.drop (xs.length/2))
      have hlen : (sortSafe d (xs.take (xs.length/2))).length +
          (sortSafe d (xs.drop (xs.length/2))).length ≤ xs.length := by
        rw [hl.length_eq, hr.length_eq, List.length_take, List.length_drop]
        omega
      rw [mergeSafe_eq _ _ _ hlen]
      simp only [pow_succ] at hd
      have hsl := ih (xs.take (xs.length/2)) (by simp only [List.length_take]; omega)
      have hsr := ih (xs.drop (xs.length/2)) (by simp only [List.length_drop]; omega)
      have hh := List.pairwise_merge (le := fun a b : ℕ => decide (a ≤ b))
        (by intros; simp_all; omega) (by intros; simp; omega)
        _ _ (by simpa using hsl) (by simpa using hsr)
      simpa only [decide_eq_true_eq] using hh


lemma allSums_length (v : ℕ → ℕ) (B : ℕ) : (allSums v B).length = B*B := by
  simp [allSums, List.length_flatMap]

lemma safe_sums_check_sound (v : ℕ → ℕ) (B cutoff d : ℕ)
    (hlen : B*B ≤ 2^d)
    (hc : countsCheck cutoff (sortSafe d (allSums v B)) = true) :
    ∀ n, cutoff < n →
      (((Finset.range B) ×ˢ (Finset.range B)).filter (fun ij => v ij.1+v ij.2=n)).card ∈ allowed := by
  intro n hn
  have hs := sortSafe_sorted d (allSums v B) (by rw [allSums_length]; exact hlen)
  have hh := countsCheck_sound hs hc n hn
  have hp := (sortSafe_perm d (allSums v B)).count_eq n
  rw [hp, allSums_count] at hh
  exact hh

end OMA.S_oeis_a347943

namespace OMA.S_oeis_a347943
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma sorted_check_200 :
    countsCheck 29696 (sortSafe 16 (allSums qArrayValue 200)) = true := by
  decide +kernel

lemma pairsBelow_eq_array {B n : ℕ} (hB : B ≤ 201) : pairsBelow B n =
    ((Finset.range B) ×ˢ (Finset.range B)).filter
      (fun ij => qArrayValue ij.1 + qArrayValue ij.2 = n) := by
  apply Finset.filter_congr
  intro ij hij
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
  rw [Finset.mem_range] at hi hj
  rw [q_eq_array (by omega), q_eq_array (by omega)]

lemma bounded_claim {n : ℕ} (hn : 29696 < n) (hb : n ≤ 487067746) :
    a n ∈ ({0,1,2,4,6} : Finset ℕ) := by
  have h200 : q 200 = 487067746 := by rw [q_eq_array (by omega)]; decide
  rw [a_eq_card_pairsBelow (B := 200) (by omega), pairsBelow_eq_array (by omega)]
  exact safe_sums_check_sound qArrayValue 200 29696 16 (by norm_num) sorted_check_200 n hn

lemma a_cutoff : a 29696 = 3 := by
  have h70 : q 70 = 29927 := by rw [q_eq_array (by omega)]; decide
  rw [a_eq_card_pairsBelow (B := 70) (by omega), pairsBelow_eq_array (by omega)]
  decide +kernel

end OMA.S_oeis_a347943

namespace OMA.S_oeis_a347943

lemma q_first_three (i : ℕ) (hi : i < 3) : q i = 1 := by
  interval_cases i <;> rw [q_eq_countRec] <;> decide

lemma shifted_one_has_seven {i j k : ℕ} (hi : 5 ≤ i) (hj : 5 ≤ j)
    (hk : 5 ≤ k) (he : q i+q j=q k+1) : 7 ≤ a (q k+1) := by
  let n := q k+1
  let s : Finset (ℕ × ℕ) := {(0,k),(1,k),(2,k),(k,0),(k,1),(k,2),(i,j)}
  have hc : s.card = 7 := by
    simp (disch := simp [Prod.mk.injEq]; omega) [s, Finset.card_insert_of_notMem]
  have hq0 := q_first_three 0 (by omega)
  have hq1 := q_first_three 1 (by omega)
  have hq2 := q_first_three 2 (by omega)
  have hB := pair_indices_bounded he
  have hkB : k < n+4 := by
    have := index_le_q_add_four k
    dsimp [n]; omega
  have hs : s ⊆ pairsBelow (n+4) n := by
    intro ij hij
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hij
    rcases hij with h|h|h|h|h|h|h <;> subst ij <;>
      simp only [pairsBelow, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        hq0, hq1, hq2, Prod.fst, Prod.snd] <;> dsimp [n] at * <;> omega
  have hh := Finset.card_le_card hs
  rw [hc, ← a_eq_card_bounded] at hh
  exact hh

lemma no_shifted_one_of_claim
    (hmain : ∀ n : ℕ, 29696 < n → a n ∈ ({0,1,2,4,6} : Finset ℕ))
    {i j k : ℕ} (hi : 5 ≤ i) (hj : 5 ≤ j) (hn : 29696 < q k+1) :
    q i+q j ≠ q k+1 := by
  intro he
  have hk : 5 ≤ k := by
    by_contra hk
    have := q_monotone (show k ≤ 5 by omega)
    rw [q_five] at this
    omega
  have hh := shifted_one_has_seven hi hj hk he
  have hm := hmain (q k+1) hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  omega

lemma progression_search_bounds {i j k : ℕ}
    (hi : 5 ≤ i) (hj : 5 ≤ j) (hk : 5 ≤ k)
    (hij : i < j) (he : q i+q j=2*q k) :
    i < k ∧ k < j ∧ q j < 2*q k := by
  have hstrict : q i < q j := by
    have := q_strictMono_tail (show i-5 < j-5 by omega)
    simpa [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj] using this
  constructor
  · by_contra h
    have := q_monotone (show k ≤ i by omega)
    omega
  constructor
  · by_contra h
    have := q_monotone (show j ≤ k by omega)
    omega
  · have := q_pos i
    omega
end OMA.S_oeis_a347943

namespace OMA.S_oeis_a347943

def rowCount (i n : ℕ) : ℕ :=
  ((Finset.range (n+4)).filter (fun j => q i+q j=n ∧ i<j)).card

def shiftedCount (c n : ℕ) : ℕ :=
  ((Finset.range (n+4)).filter (fun j => c+q j=n)).card

def tailUpperCount (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico 5 (n+4), rowCount i n

lemma upperCount_eq_sum_rows (n : ℕ) :
    upperCount n = ∑ i ∈ Finset.range (n+4), rowCount i n := by
  simp only [upperCount, rowCount, pairsBelow, Finset.filter_filter,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_product]

lemma q_initial (i : ℕ) (hi : i < 5) : q i = if i < 3 then 1 else 2 := by
  interval_cases i <;> rw [q_eq_countRec] <;> decide

lemma rowCount_initial {n i : ℕ} (hn : 4 < n) (hi : i < 5) :
    rowCount i n = shiftedCount (q i) n := by
  unfold rowCount shiftedCount
  congr 1
  apply Finset.filter_congr
  intro j hj
  constructor
  · exact And.left
  · intro he
    refine ⟨he, ?_⟩
    by_contra h
    have hji : j ≤ i := by omega
    have := q_monotone hji
    have hqi := q_initial i hi
    split_ifs at hqi <;> omega

lemma shiftedCount_le_one {n c : ℕ} (hn : 4 < n) (hc : c ≤ 2) :
    shiftedCount c n ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨_, hi⟩ := Finset.mem_filter.mp hi
  obtain ⟨_, hj⟩ := Finset.mem_filter.mp hj
  have hil : 5 ≤ i := by
    by_contra h
    have := q_initial i (by omega)
    split_ifs at this <;> omega
  have hjl : 5 ≤ j := by
    by_contra h
    have := q_initial j (by omega)
    split_ifs at this <;> omega
  exact q_injective_large hil hjl (by omega)

lemma upperCount_plateau_formula {n : ℕ} (hn : 4 < n) :
    upperCount n = 3*shiftedCount 1 n+2*shiftedCount 2 n+tailUpperCount n := by
  rw [upperCount_eq_sum_rows,
    ← Finset.sum_range_add_sum_Ico (fun i => rowCount i n) (show 5 ≤ n+4 by omega)]
  change (∑ i ∈ Finset.range 5, rowCount i n) + tailUpperCount n = _
  have hrows : (∑ i ∈ Finset.range 5, rowCount i n) =
      ∑ i ∈ Finset.range 5, shiftedCount (q i) n := by
    apply Finset.sum_congr rfl
    intro i hi
    exact rowCount_initial hn (Finset.mem_range.mp hi)
  rw [hrows]
  norm_num [Finset.sum_range_succ, q_initial]
  omega

lemma a_plateau_formula {n : ℕ} (hn : 4 < n) :
    a n = 6*shiftedCount 1 n+4*shiftedCount 2 n+2*tailUpperCount n+diagonalCount n := by
  rw [a_decomposition, upperCount_plateau_formula hn]
  omega
end OMA.S_oeis_a347943

namespace OMA.S_oeis_a347943

def qEulerStep (v : Array ℤ) (n : ℕ) : ℤ :=
  (if 2 ∣ n then fastECoeff (n/2) else 0) -
    ∑ i ∈ Finset.range n, v[i]?.getD 0 * fastECoeff (n-i)

def qEulerTable : ℕ → Array ℤ
  | 0 => #[]
  | n+1 => let v := qEulerTable n; v.push (qEulerStep v n)

lemma qEulerTable_size (N : ℕ) : (qEulerTable N).size = N := by
  induction N with
  | zero => rfl
  | succ n ih => simp [qEulerTable, ih]

lemma qEulerStep_correct {n : ℕ} {v : Array ℤ}
    (hv : ∀ i < n, v[i]?.getD 0 = (q i : ℤ)) :
    qEulerStep v n = (q n : ℤ) := by
  rw [q_euler_recurrence]
  unfold qEulerStep
  have he : ∀ j, fastECoeff j = eCoeff j := fun j =>
    (fastECoeff_eq j).trans (eCoeff_eq j).symm
  simp_rw [he]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [hv i (Finset.mem_range.mp hi)]

lemma qEulerTable_correct {N i : ℕ} (hi : i < N) :
    (qEulerTable N)[i]?.getD 0 = (q i : ℤ) := by
  induction N generalizing i with
  | zero => omega
  | succ n ih =>
    have hs := qEulerTable_size n
    have hv : ∀ j < n, (qEulerTable n)[j]?.getD 0 = (q j : ℤ) := by
      intro j hj
      exact ih hj
    by_cases hin : i < n
    · simpa [qEulerTable, Array.getElem?_push, hs, hin, Nat.ne_of_lt hin] using ih hin
    · have hi' : i = n := by omega
      subst i
      simp only [qEulerTable, Array.getElem?_push, hs, lt_self_iff_false,
        ↓reduceIte, beq_self_eq_true, Option.getD_some]
      exact qEulerStep_correct hv

end OMA.S_oeis_a347943

namespace OMA.S_oeis_a347943

lemma twoOddPartitions_without_one (n : ℕ) (hn : 8 ≤ n) :
    ∃ p ∈ Nat.Partition.odds (n+1), ∃ r ∈ Nat.Partition.odds (n+1),
      1 ∉ p.parts ∧ 1 ∉ r.parts ∧ p ≠ r := by
  by_cases he : Even (n+1)
  · let p : Nat.Partition (n+1) :=
      { parts := 3 ::ₘ (n-2) ::ₘ 0
        parts_pos := by simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false]; intros i hi; omega
        parts_sum := by simp; omega }
    let r : Nat.Partition (n+1) :=
      { parts := 5 ::ₘ (n-4) ::ₘ 0
        parts_pos := by simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false]; intros i hi; omega
        parts_sum := by simp; omega }
    refine ⟨p, ?_, r, ?_, ?_, ?_, ?_⟩
    · simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
        Finset.mem_univ, true_and]
      intro i hi
      simp only [p, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hi
      simp only [Nat.even_iff, Nat.odd_iff] at he ⊢
      omega
    · simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
        Finset.mem_univ, true_and]
      intro i hi
      simp only [r, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hi
      simp only [Nat.even_iff, Nat.odd_iff] at he ⊢
      omega
    · simp only [p, Multiset.mem_cons, Multiset.notMem_zero, or_false]; omega
    · simp only [r, Multiset.mem_cons, Multiset.notMem_zero, or_false]; omega
    · intro h
      have hp : 3 ∈ p.parts := by simp [p]
      rw [h] at hp
      simp only [r, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hp
      simp only [Nat.even_iff] at he
      omega
  · let p := Nat.Partition.indiscrete (n+1)
    let r : Nat.Partition (n+1) :=
      { parts := 3 ::ₘ 3 ::ₘ (n-5) ::ₘ 0
        parts_pos := by simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false]; intros i hi; omega
        parts_sum := by simp; omega }
    refine ⟨p, ?_, r, ?_, ?_, ?_, ?_⟩
    · simp [p, Nat.Partition.odds, Nat.Partition.restricted,
        Nat.Partition.indiscrete_parts, Nat.odd_iff, Nat.even_iff] at he ⊢
      omega
    · simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
        Finset.mem_univ, true_and]
      intro i hi
      simp only [r, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hi
      simp only [Nat.even_iff, Nat.odd_iff] at he ⊢
      omega
    · simp [p]; omega
    · simp only [r, Multiset.mem_cons, Multiset.notMem_zero, or_false]; omega
    · intro h
      have hr : 3 ∈ r.parts := by simp [r]
      rw [← h] at hr
      simp [p] at hr
      omega

lemma q_add_two_le_succ {n : ℕ} (hn : 8 ≤ n) : q n+2 ≤ q (n+1) := by
  let f : Nat.Partition n → Nat.Partition (n+1) := fun p =>
    { parts := 1 ::ₘ p.parts
      parts_pos := by
        intro i hi
        rcases Multiset.mem_cons.mp hi with rfl | hi
        · omega
        · exact p.parts_pos hi
      parts_sum := by simp [p.parts_sum, Nat.add_comm] }
  have hf : Function.Injective f := by
    intro p r h
    apply Nat.Partition.ext
    simpa [f] using congrArg Nat.Partition.parts h
  have hfmem : ∀ p ∈ Nat.Partition.odds n, f p ∈ Nat.Partition.odds (n+1) := by
    intro p hp
    simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp ⊢
    intro i hi
    rcases Multiset.mem_cons.mp hi with rfl | hi
    · decide
    · exact hp i hi
  obtain ⟨p,hp,r,hr,hp1,hr1,hpr⟩ := twoOddPartitions_without_one n hn
  let s := (Nat.Partition.odds n).image f
  have hpnot : p ∉ s := by
    intro h
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
    exact hp1 (by simp [f])
  have hrnot : r ∉ s := by
    intro h
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
    exact hr1 (by simp [f])
  have hs : insert p (insert r s) ⊆ Nat.Partition.odds (n+1) := by
    apply Finset.insert_subset hp
    apply Finset.insert_subset hr
    exact Finset.image_subset_iff.mpr hfmem
  have hh := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem (by simp [hpnot, hpr]),
    Finset.card_insert_of_notMem hrnot] at hh
  have hc : s.card = q n := by
    dsimp only [s]
    rw [Finset.card_image_of_injective _ hf, ← q_eq_odds]
  rw [hc, ← q_eq_odds] at hh
  omega

lemma no_consecutive_q {i j : ℕ} (hi : 8 ≤ i) : q i+1 ≠ q j := by
  intro he
  have hij : i < j := by
    by_contra h
    have := q_monotone (show j ≤ i by omega)
    omega
  have hstep := q_add_two_le_succ hi
  have hle := q_monotone (show i+1 ≤ j by omega)
  omega
end OMA.S_oeis_a347943

namespace OMA.S_oeis_a347943

lemma shiftedCounts_disjoint {n : ℕ} (hn : 8 < n) :
    shiftedCount 1 n = 0 ∨ shiftedCount 2 n = 0 := by
  by_contra h
  push_neg at h
  have h1 := Finset.card_pos.mp (Nat.pos_of_ne_zero h.1)
  have h2 := Finset.card_pos.mp (Nat.pos_of_ne_zero h.2)
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  obtain ⟨_, hi⟩ := Finset.mem_filter.mp hi
  obtain ⟨_, hj⟩ := Finset.mem_filter.mp hj
  have hq8 : q 8 = 6 := by rw [q_eq_countRec]; decide
  have hjl : 8 ≤ j := by
    by_contra h
    have := q_monotone (show j ≤ 8 by omega)
    rw [hq8] at this
    omega
  exact no_consecutive_q hjl (by omega : q j+1=q i)

lemma shiftedCounts_product_zero {n : ℕ} (hn : 8 < n) :
    shiftedCount 1 n * shiftedCount 2 n = 0 :=
  Nat.mul_eq_zero.mpr (shiftedCounts_disjoint hn)
end OMA.S_oeis_a347943

namespace OMA.S_oeis_a347943
open PowerSeries
open scoped PowerSeries.WithPiTopology

lemma q_mod_two_eq_pentagonal (n : ℕ) :
    (q n : ZMod 2) = (pentagonalSeries (ZMod 2)).coeff n := by
  have hq : HasProd (fun i : ℕ => (1+X^(i+1) : (ZMod 2)⟦X⟧))
      (PowerSeries.mk (fun j => (q j : ZMod 2))) := by
    simpa [q, Nat.Partition.countRestricted_two, Finset.sum_range_succ] using
      (Nat.Partition.hasProd_powerSeriesMk_card_countRestricted (ZMod 2) (m := 2) (by decide))
  have he := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow (ZMod 2)
  have hsub (i : ℕ) : (1-X^(i+1) : (ZMod 2)⟦X⟧) = 1+X^(i+1) := by
    ext k
    simp only [map_sub, map_add, CharTwo.sub_eq_add]
  simp_rw [hsub] at he
  have hh := hq.unique he
  simpa only [coeff_mk] using congrArg (PowerSeries.coeff n) hh

lemma q_odd_iff_pentagonal (n : ℕ) :
    Odd (q n) ↔ ∃ k : ℤ, pentagonal k = n := by
  have he : Even (q n) ↔ n ∉ Set.range pentagonal := by
    rw [← ZMod.natCast_eq_zero_iff_even, q_mod_two_eq_pentagonal,
      PowerSeries.coeff_pentagonalSeries_eq_zero_iff]
  simpa only [Nat.not_even_iff_odd, not_not, Set.mem_range] using not_congr he
end OMA.S_oeis_a347943
