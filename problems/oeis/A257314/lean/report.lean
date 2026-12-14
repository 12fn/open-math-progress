import OMAStatements.S_oeis_a257314

open OMA.S_oeis_a257314

namespace ShiftedEKG

noncomputable def x (i : ℕ) := (f i).headD 0

def pool (i : ℕ) : Set ℕ :=
  {m | Nat.Prime (m - 16) ∧ m ∉ f i ∧ 1 < Nat.gcd m (x i)}

theorem step (i : ℕ) : f (i+1) = x (i+1) :: f i := by rfl

theorem atHead (i : ℕ) : a (i+2) = x i := by simp [a, x]

theorem large (d : ℕ) (hd : Odd d) (N : ℕ) :
    ∃ m > N, Nat.Prime (m - 16) ∧ d ∣ m := by
  have hd0 : d ≠ 0 := by have := Nat.odd_iff.mp hd; omega
  have hc : Nat.Coprime 16 d := by
    have h := Nat.coprime_two_left.mpr hd
    exact h.pow_left 4
  have hi : IsCoprime (-16 : ℤ) d := by
    simpa using (Nat.isCoprime_iff_coprime.mpr hc).neg_left
  obtain ⟨p, hp, hpr, he⟩ := Nat.forall_exists_prime_gt_and_zmodEq N hd0 hi
  refine ⟨p + 16, by omega, by simpa using hpr, ?_⟩
  have h : (d : ℤ) ∣ (p : ℤ) - -16 := he.symm.dvd
  have ht : (d : ℤ) ∣ ((p + 16 : ℕ) : ℤ) := by push_cast; simpa using h
  exact_mod_cast ht

theorem gcd_gt {b c d : ℕ} (hb : 0 < b) (hd : 1 < d) (hdb : d ∣ b) (hdc : d ∣ c) :
    1 < Nat.gcd b c :=
  hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hb) (Nat.dvd_gcd hdb hdc))

theorem history (i m : ℕ) :
    m ∈ f i ↔ m = 18 ∨ ∃ j ≤ i, x j = m := by
  induction i with
  | zero => simp [f, x, eq_comm, or_comm]
  | succ i ih =>
    rw [step, List.mem_cons, ih]
    constructor
    · rintro (rfl | h | ⟨j, hj, he⟩)
      · exact Or.inr ⟨_, le_rfl, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, he⟩
    · rintro (h | ⟨j, hj, he⟩)
      · exact Or.inr (Or.inl h)
      rcases Nat.eq_or_lt_of_le hj with rfl | h
      · exact Or.inl he.symm
      · exact Or.inr (Or.inr ⟨j, by omega, he⟩)

theorem choice_spec (i : ℕ) (hi : 19 ≤ x i) (ho : Odd (x i)) :
    x (i+1) ∈ pool i := by
  obtain ⟨m, hm, hp, hd⟩ := large _ ho (f i).sum
  have hs : (pool i).Nonempty :=
    ⟨m, hp, fun h => hm.not_ge (List.le_sum_of_mem h),
      gcd_gt (by omega) (by exact lt_of_lt_of_le (by decide : 1 < 19) hi) hd dvd_rfl⟩
  exact Nat.sInf_mem hs

theorem invariant (i : ℕ) : 19 ≤ x i ∧ Odd (x i) ∧ (x i - 16).Prime := by
  induction i with
  | zero => change 19 ≤ 19 ∧ Odd (19 : ℕ) ∧ Nat.Prime (19 - 16); norm_num
  | succ i ih =>
    obtain ⟨hp, hnew, -⟩ := choice_spec i ih.1 ih.2.1
    have hne : x (i+1) ≠ 18 := fun h => hnew ((history _ _).mpr (Or.inl h))
    have ht := hp.two_le
    have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    exact ⟨by omega, Nat.odd_iff.mpr (by omega), hp⟩

theorem chosen (i : ℕ) : x (i+1) ∈ pool i :=
  choice_spec i (invariant i).1 (invariant i).2.1

theorem distinct : Function.Injective x := by
  have hd : ∀ i j, i < j → x i ≠ x j := by
    rintro i (_ | j) hij he
    · omega
    · exact (chosen j).2.1 ((history _ _).mpr (.inr ⟨i, by omega, he⟩))
  intro i j h
  exact le_antisymm (le_of_not_gt fun h' => hd j i h' h.symm)
    (le_of_not_gt fun h' => hd i j h' h)

theorem escapes (B : ℕ) : ∃ J, ∀ i > J, B < x i := by
  obtain ⟨J, hJ⟩ := ((Set.finite_Iic B).preimage distinct.injOn).bddAbove
  exact ⟨J, fun i hi => lt_of_not_ge fun he => hi.not_ge (hJ (show x i ∈ Set.Iic B from he))⟩

theorem earlier {m d i : ℕ} (hp : (m - 16).Prime) (hd : 1 < d)
    (hdm : d ∣ m) (hdi : d ∣ x i) (hlt : m < x (i+1)) :
    m = 18 ∨ ∃ j ≤ i, x j = m := by
  apply (history i m).mp
  by_contra h
  have hpos := hp.two_le
  have hmem : m ∈ pool i := ⟨hp, h, gcd_gt (by omega) hd hdm hdi⟩
  exact hlt.not_ge (Nat.sInf_le hmem)

def Recurs (d : ℕ) := ∀ N, ∃ i > N, d ∣ x i

def Covers := ∀ p, Nat.Prime p → ∃ n ≥ 1, a n = p + 16

theorem occurs {d m : ℕ} (hd : 1 < d) (hr : Recurs d)
    (hm : (m-16).Prime) (hdm : d ∣ m) (hne : m ≠ 18) : ∃ j, x j = m := by
  obtain ⟨J, hJ⟩ := escapes m
  obtain ⟨i, hi, hdi⟩ := hr J
  obtain ⟨j, -, hj⟩ := (earlier hm hd hdm hdi (hJ (i+1) (by omega))).resolve_left hne
  exact ⟨j, hj⟩

theorem recur_of_large {d : ℕ} (h : ∀ B, ∃ i, B < x i ∧ d ∣ x i) : Recurs d := by
  intro N
  obtain ⟨i, hi, hd⟩ := h (f N).sum
  exact ⟨i, lt_of_not_ge fun he => hi.not_ge (List.le_sum_of_mem
    ((history N _).mpr (.inr ⟨i, he, rfl⟩))), hd⟩

theorem transfer {d e : ℕ} (hd : 1 < d) (ho : Odd d) (hr : Recurs d)
    (he : Odd e) : Recurs e := by
  apply recur_of_large
  intro B
  obtain ⟨m, hB, hp, hde⟩ := large _ (ho.mul he) (B+18)
  obtain ⟨i, rfl⟩ := occurs hd hr hp (dvd_trans (dvd_mul_right d e) hde) (by omega)
  exact ⟨i, by omega, dvd_trans (dvd_mul_left e d) hde⟩

theorem covers_of_recurrence {d : ℕ} (hd : 1 < d) (ho : Odd d) (hr : Recurs d) :
    Covers := by
  intro p hp
  by_cases h : p = 2
  · exact ⟨1, le_rfl, by rw [h]; rfl⟩
  have he : Odd (p + 16) := (hp.odd_of_ne_two h).add_even (by decide)
  obtain ⟨i, hi⟩ := occurs (by omega : 1 < p + 16) (transfer hd ho hr he)
    (by simpa using hp : Nat.Prime (p + 16 - 16)) dvd_rfl (by omega)
  exact ⟨i+2, by omega, (atHead i).trans hi⟩

theorem index {n : ℕ} (hn : 1 ≤ n) :
    n = 1 ∧ a n = 18 ∨ ∃ i, n = i+2 ∧ a n = x i := by
  rcases eq_or_ne n 1 with rfl | h
  · exact .inl ⟨rfl, rfl⟩
  · have he : n = n-2+2 := by omega
    exact .inr ⟨n-2, he, (congrArg a he).trans (atHead _)⟩

theorem three_iff : Recurs 3 ↔ Covers := by
  refine ⟨covers_of_recurrence (by decide) (by decide), fun h => recur_of_large ?_⟩
  intro B
  obtain ⟨m, hm, hp, hd⟩ := large 3 (by decide) (B+18)
  obtain ⟨n, hn, he⟩ := h _ hp
  rcases index hn with ⟨-, h1⟩ | ⟨i, -, hi⟩
  · omega
  · have heq : x i = m := by omega
    exact ⟨i, by omega, heq.symm ▸ hd⟩

theorem prime_values (n : ℕ) (hn : 1 ≤ n) : (a n - 16).Prime := by
  rcases index hn with ⟨-, h⟩ | ⟨i, -, h⟩
  · rw [h]; exact Nat.prime_two
  · rw [h]; exact (invariant i).2.2

theorem inj_values : Set.InjOn (fun n => a n - 16) (Set.Ici 1) := by
  intro n hn m hm he
  dsimp only at he
  rcases index hn with ⟨rfl, h⟩ | ⟨i, rfl, hi⟩ <;>
    rcases index hm with ⟨rfl, h'⟩ | ⟨j, rfl, hj⟩
  · rfl
  · have := (invariant j).1; omega
  · have := (invariant i).1; omega
  · have := (invariant i).1
    have := (invariant j).1
    rw [distinct (show x i = x j by omega)]

theorem odd_divisor {i d : ℕ} (hd : d ∣ x i) : Odd d := by
  obtain ⟨k, hk⟩ := hd
  have ho := (invariant i).2.1
  rw [hk] at ho
  exact (Nat.odd_mul.mp ho).1

theorem bounded {d : ℕ} (hn : ¬ Covers) (hd : 1 < d) :
    ∃ B, ∀ i, d ∣ x i → x i ≤ B := by
  by_contra! h
  have h' : ∀ B, ∃ i, B < x i ∧ d ∣ x i := by
    intro B
    obtain ⟨i, hi, hB⟩ := h B
    exact ⟨i, hB, hi⟩
  obtain ⟨i, -, hi⟩ := h' 0
  exact hn (covers_of_recurrence hd (odd_divisor hi) (recur_of_large h'))

theorem bounded_small (hn : ¬ Covers) (B : ℕ) :
    ∃ C, ∀ i d, 1 < d → d ≤ B → d ∣ x i → x i ≤ C := by
  induction B with
  | zero => exact ⟨0, by intros; omega⟩
  | succ B ih =>
    obtain ⟨C, hC⟩ := ih
    by_cases hb : 1 < B + 1
    · obtain ⟨D, hD⟩ := bounded hn hb
      refine ⟨max C D, ?_⟩
      intro i d hd hdb hdi
      rcases Nat.eq_or_lt_of_le hdb with rfl | hlt
      · exact le_max_of_le_right (hD i hdi)
      · exact le_max_of_le_left (hC i d hd (by omega) hdi)
    · exact ⟨0, by intros; omega⟩

theorem cross_factor (hn : ¬ Covers) {X : ℕ} (hX : 19 ≤ X) :
    ∃ i q r, Nat.Prime q ∧ q ≤ X ∧ q ∣ x i ∧ Nat.Prime r ∧ X < r ∧
      q * r ∣ x (i+1) ∧ (∀ s, Nat.Prime s → s ∣ x i → s ≤ X) := by
  classical
  have hex : ∃ i, ∃ r, Nat.Prime r ∧ X < r ∧ r ∣ x i := by
    obtain ⟨C, hC⟩ := bounded_small hn X
    obtain ⟨j, hj⟩ := escapes C
    have hh := (invariant (j+1)).1
    obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (show x (j+1) ≠ 1 by omega)
    exact ⟨j+1, r, hr, lt_of_not_ge (fun h => (hj _ (by omega : j < j+1)).not_ge
      (hC _ r hr.one_lt h hd)), hd⟩
  obtain ⟨r, hr, hxr, hdr⟩ := Nat.find_spec hex
  have prior := @Nat.find_min _ _ hex
  generalize Nat.find hex = k at hdr prior
  cases k with
  | zero =>
    change r ∣ 19 at hdr
    have := Nat.le_of_dvd (by decide : 0 < 19) hdr
    omega
  | succ i =>
    have hs : ∀ s, Nat.Prime s → s ∣ x i → s ≤ X := by
      intro s hp hd
      exact le_of_not_gt fun h => prior (Nat.lt_succ_self i) ⟨s, hp, h, hd⟩
    have hg := (chosen i).2.2
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg)
    obtain ⟨hqn, hqi⟩ := Nat.dvd_gcd_iff.mp hqd
    have hqX := hs q hq hqi
    have hc := (Nat.coprime_primes hq hr).mpr (by omega)
    exact ⟨i, q, r, hq, hqX, hqi, hr, hxr, hc.mul_dvd_of_dvd_of_dvd hqn hdr, hs⟩

theorem smooth_bound (hn : ¬ Covers) (B : ℕ) :
    ∃ T, ∀ i d, T < x (i+1) → 1 < d → d ∣ x i → B < d := by
  obtain ⟨C, hC⟩ := bounded_small hn B
  obtain ⟨J, hJ⟩ := escapes C
  refine ⟨(f (J+1)).sum, ?_⟩
  intro i d hi hd hdi
  have hji : J < i := by
    by_contra! h
    exact hi.not_ge (List.le_sum_of_mem ((history (J+1) _).mpr
      (.inr ⟨i+1, Nat.succ_le_succ h, rfl⟩)))
  exact lt_of_not_ge (fun h => (hJ i hji).not_ge (hC i d hd h hdi))

def Rough (B k : ℕ) := ∀ d, 1 < d → d ≤ B → ¬ d ∣ k

theorem small_multipliers (hn : ¬ Covers) (B : ℕ) :
    ∃ T, ∀ i q k, T < x (i+1) → 1 < q → q ∣ x i →
      q*k < x (i+1) → (q*k-16).Prime → Rough B k := by
  obtain ⟨C, hC⟩ := bounded_small hn B
  obtain ⟨T, hT⟩ := smooth_bound hn (C+18)
  refine ⟨T, ?_⟩
  intro i q k hi hq hqi hm hp
  have hqC := hT i q hi hq hqi
  have hm' := hp.two_le
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hm')
  have hle : q ≤ q*k := Nat.le_mul_of_pos_right _ hk
  obtain h | ⟨j, -, hj⟩ := earlier hp hq (dvd_mul_right _ k) hqi hm
  · omega
  intro d hd hdb hdk
  have hdj : d ∣ x j := hj.symm ▸ dvd_mul_of_dvd_right hdk q
  have := hC j d hd hdb hdj
  omega

theorem gaps (hn : ¬ Covers) (B : ℕ) :
    ∃ T, ∀ X > T, ∃ q, q.Prime ∧ B < q ∧ q ≤ X ∧
      ∀ k ≤ X, (q*k-16).Prime → Rough B k := by
  obtain ⟨U, hU⟩ := smooth_bound hn B
  obtain ⟨V, hV⟩ := small_multipliers hn B
  refine ⟨U+V+19, ?_⟩
  intro X hX
  obtain ⟨i, q, r, hq, hqX, hqi, hr, hxr, hd, -⟩ := cross_factor hn (by omega : 19 ≤ X)
  have hpos := (invariant (i+1)).1
  have hle := Nat.le_of_dvd (by omega : 0 < x (i+1)) hd
  have hlt : X < x (i+1) := hxr.trans_le ((Nat.le_mul_of_pos_left r hq.pos).trans hle)
  refine ⟨q, hq, hU i q (by omega) hq.one_lt hqi, hqX, ?_⟩
  intro k hk hp
  exact hV i q k (by omega) hq.one_lt hqi
    ((Nat.mul_lt_mul_of_pos_left (hk.trans_lt hxr) hq.pos).trans_le hle) hp

theorem sufficient (B : ℕ)
    (h : ∀ T, ∃ X > T, ∀ q, q.Prime → B < q → q ≤ X →
      ∃ k ≤ X, (q*k-16).Prime ∧ ¬ Rough B k) : Covers := by
  by_contra hn
  obtain ⟨T, hT⟩ := gaps hn B
  obtain ⟨X, hX, hu⟩ := h T
  obtain ⟨q, hq, hb, hle, hall⟩ := hT X hX
  obtain ⟨k, hk, hp, hr⟩ := hu q hq hb hle
  exact hr (hall k hk hp)

noncomputable def ctrl (i : ℕ) := (Nat.gcd (x (i+1)) (x i)).minFac

theorem control (i : ℕ) : (ctrl i).Prime ∧ ctrl i ∣ x i ∧ ctrl i ∣ x (i+1) := by
  have h := (chosen i).2.2
  have h' : ctrl i ∣ Nat.gcd (x (i+1)) (x i) := Nat.minFac_dvd _
  exact ⟨Nat.minFac_prime (ne_of_gt h), (Nat.dvd_gcd_iff.mp h').2,
    (Nat.dvd_gcd_iff.mp h').1⟩

theorem last_exists (hn : ¬ Covers) (i : ℕ) :
    ∃ j ≥ i, ctrl j = ctrl i ∧ ∀ k > j, ctrl k ≠ ctrl j := by
  classical
  obtain ⟨C, hC⟩ := bounded hn (control i).1.one_lt
  obtain ⟨J, hJ⟩ := escapes C
  have hb : ∀ k, ctrl k = ctrl i → k ≤ J := by
    intro k he
    exact le_of_not_gt fun h =>
      (hJ k h).not_ge (hC k (he ▸ (control k).2.1))
  let S := (Finset.range (J+1)).filter (fun k => ctrl k = ctrl i)
  have hi : i ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hb i rfl)), rfl⟩
  have hS : S.Nonempty := ⟨i, hi⟩
  have he : ctrl (S.max' hS) = ctrl i := (Finset.mem_filter.mp (S.max'_mem hS)).2
  refine ⟨S.max' hS, Finset.le_max' _ i hi, he, ?_⟩
  intro k hk he'
  have hki := he'.trans he
  exact hk.not_ge (Finset.le_max' S k (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hb k hki)), hki⟩))

noncomputable def lastIdx (hn : ¬ Covers) (i : ℕ) := (last_exists hn i).choose

theorem last_spec (hn : ¬ Covers) (i : ℕ) :
    i ≤ lastIdx hn i ∧ ctrl (lastIdx hn i) = ctrl i ∧
    ∀ k > lastIdx hn i, ctrl k ≠ ctrl (lastIdx hn i) :=
  (last_exists hn i).choose_spec

theorem path_indices (hn : ¬ Covers) (N : ℕ) :
    ∃ I : ℕ → ℕ, StrictMono I ∧ (∀ j, N < I j) ∧
      Function.Injective (ctrl ∘ I) ∧ ∀ j, ctrl (I (j+1)) = ctrl (I j + 1) := by
  let I := Nat.rec (motive := fun _ => ℕ) (lastIdx hn (N+1))
    (fun _ k => lastIdx hn (k+1))
  have h0 : I 0 = lastIdx hn (N+1) := rfl
  have hs : ∀ j, I (j+1) = lastIdx hn (I j + 1) := fun _ => rfl
  have hm : StrictMono I := strictMono_nat_of_lt_succ (fun j => (last_spec hn (I j+1)).1)
  have hlast (j k : ℕ) (h : j < k) : ctrl (I k) ≠ ctrl (I j) := by
    have hlt := hm h
    cases j with
    | zero => exact (last_spec hn (N+1)).2.2 (I k) hlt
    | succ j => exact (last_spec hn (I j+1)).2.2 (I k) hlt
  refine ⟨I, hm, fun j => ((last_spec hn (N+1)).1.trans
    (hm.monotone (Nat.zero_le j))), ?_, fun j => (last_spec hn (I j+1)).2.1⟩
  intro j k he
  rcases lt_trichotomy j k with h|h|h
  · exact (hlast j k h he.symm).elim
  · exact h
  · exact (hlast k j h he).elim

def Clear (B d M : ℕ) :=
  ∀ k, d*k ≤ M → (d*k-16).Prime → Rough B k

def Move (B p q : ℕ) :=
  p.Prime ∧ q.Prime ∧ B < p ∧ B < q ∧ p ≠ q ∧
  ∃ m, (m-16).Prime ∧ p*q ∣ m ∧ Rough B m ∧ Clear B p m ∧
    ∀ d, 1 < d → d ∣ m → Clear B d q

theorem clear_late (hn : ¬ Covers) (B : ℕ) :
    ∃ N, ∀ i > N, Rough B (x (i+1)) ∧ ∀ d, 1 < d → d ∣ x i → Clear B d (x (i+1)) := by
  obtain ⟨C, hC⟩ := bounded_small hn B
  obtain ⟨T, hT⟩ := small_multipliers hn B
  obtain ⟨N, hN⟩ := escapes (C+T)
  refine ⟨N, ?_⟩
  intro i hi
  have h := hN (i+1) (by omega)
  have hr : Rough B (x (i+1)) := by
    intro d hd hdb hdiv
    have := hC (i+1) d hd hdb hdiv
    omega
  refine ⟨hr, ?_⟩
  intro d hd hdi k hk hp
  rcases hk.eq_or_lt with he | hl
  · exact fun s hs hsb hsk => hr s hs hsb (he ▸ dvd_mul_of_dvd_right hsk d)
  · exact hT i d k (by omega) hd hdi hl hp

theorem ray (hn : ¬ Covers) (B : ℕ) :
    ∃ c : ℕ → ℕ, Function.Injective c ∧ ∀ j, Move B (c j) (c (j+1)) := by
  obtain ⟨N, hN⟩ := clear_late hn B
  obtain ⟨I, -, hI, hinj, hs⟩ := path_indices hn N
  refine ⟨ctrl ∘ I, hinj, ?_⟩
  intro j
  have hne : ctrl (I j) ≠ ctrl (I (j+1)) := fun h =>
    Nat.ne_of_lt (Nat.lt_succ_self j) (hinj h)
  simp only [Function.comp_apply, hs] at hne ⊢
  let i := I j
  obtain ⟨hp, hpi, hpm⟩ := control i
  obtain ⟨hq, hqm, hqn⟩ := control (i+1)
  obtain ⟨hr, hd⟩ := hN i (hI j)
  have hpb := lt_of_not_ge (fun h => hr _ hp.one_lt h hpm)
  have hqb := lt_of_not_ge (fun h => hr _ hq.one_lt h hqm)
  have hc := (Nat.coprime_primes hp hq).mpr hne
  refine ⟨hp, hq, hpb, hqb, hne, x (i+1), (invariant _).2.2,
    hc.mul_dvd_of_dvd_of_dvd hpm hqm, hr, hd _ hp.one_lt hpi, ?_⟩
  intro d hs' hdm k hk hpr
  have h := (invariant (i+1+1)).1
  have hle := Nat.le_of_dvd (by omega : 0 < x (i+1+1)) hqn
  exact (hN (i+1) (Nat.lt_succ_of_lt (hI j))).2 d hs' hdm k (hk.trans hle) hpr

theorem finite_moves {B : ℕ} (hB : 3 ≤ B) (p : ℕ) :
    {q | Move B p q}.Finite := by
  by_cases h : p.Prime ∧ B < p
  · have ho := h.1.odd_of_ne_two (by have := h.2; omega)
    obtain ⟨n, -, hpr, hd⟩ := large (p*3) (ho.mul (by decide)) 0
    obtain ⟨k, rfl⟩ := hd
    apply (Set.finite_Iic (p*3*k)).subset
    rintro q ⟨hp, -, -, -, -, m, hm, hpm, -, hc, -⟩
    have hmpos := hm.two_le
    have hlt : m < p*3*k := by
      by_contra! hle
      rw [Nat.mul_assoc] at hle hpr
      exact hc (3*k) hle hpr 3 (by decide) hB (dvd_mul_right _ _)
    exact ((Nat.le_mul_of_pos_left q hp.pos).trans
      (Nat.le_of_dvd (by omega : 0 < m) hpm)).trans hlt.le
  · exact Set.finite_empty.subset (fun q hq => (h ⟨hq.1, hq.2.2.1⟩).elim)

theorem clear_mono {A B d M N : ℕ} (h : Clear B d M) (hab : A ≤ B) (hnm : N ≤ M) :
    Clear A d N := by
  intro k hk hp t ht hta
  exact h k (hk.trans hnm) hp t ht (hta.trans hab)

theorem last_crossing (hn : ¬ Covers) (B : ℕ) :
    ∃ T, ∀ X ≥ T, ∃ p q, p ≤ X ∧ X < q ∧ Move B p q ∧ Clear B q (q*X) := by
  obtain ⟨c, hi, h⟩ := ray hn B
  refine ⟨c 0, ?_⟩
  intro X hX
  obtain ⟨J, hJ⟩ := ((Set.finite_Iic X).preimage hi.injOn).bddAbove
  let S := (Finset.range (J+1)).filter (fun j => c j ≤ X)
  have hs : S.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ J), hX⟩⟩
  let i := S.max' hs
  have hiS : i ∈ S := S.max'_mem hs
  have hl : ∀ j > i, X < c j := by
    intro j hj
    by_contra! hle
    have hj' : j ≤ J := hJ (show c j ∈ Set.Iic X from hle)
    have hjS : j ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj'), hle⟩
    exact hj.not_ge (Finset.le_max' S j hjS)
  refine ⟨c i, c (i+1), (Finset.mem_filter.mp hiS).2,
    hl _ (by omega), h i, ?_⟩
  obtain ⟨-, -, -, -, -, m, hm, hd, -, hc, -⟩ := h (i+1)
  have := hm.two_le
  apply clear_mono hc le_rfl
  exact (Nat.mul_le_mul_left _ (hl (i+1+1) (by omega)).le).trans
    (Nat.le_of_dvd (by omega) hd)

def LongGap (B : ℕ) := ∀ R, ∃ p > R, p.Prime ∧ ∃ M, p^12 ≤ M^5 ∧ Clear B p M

def PairGap (B : ℕ) := ∃ T, ∀ X ≥ T,
  ∃ p q, p.Prime ∧ q.Prime ∧ B < p ∧ p ≤ X ∧ X < q ∧
    (p*q-16).Prime ∧ Clear B p (p*q) ∧ Clear B q (q*X)

theorem extra_factor {p q m d : ℕ} (hpq : p ≤ q) (hd : 1 ≤ d) (hm : p*q*d ≤ m) :
    d^12 ≤ q^5 ∨ p^12 ≤ m^5 := by
  rcases le_total (d^5) (q^2) with h | h
  · left
    calc
      d^12 = (d^5)^2 * d^2 := by ring
      _ ≤ (q^2)^2 * q := by
        have h2 : d^2 ≤ q := by
          by_contra! ht
          have hlt := Nat.pow_lt_pow_left ht (by decide : (2 : ℕ) ≠ 0)
          rw [← pow_mul] at hlt
          exact hlt.not_ge ((Nat.pow_le_pow_right hd (show 2*2 ≤ 5 by decide)).trans h)
        exact Nat.mul_le_mul (Nat.pow_le_pow_left h 2) h2
      _ = q^5 := by ring
  · right
    calc
      p^12 = (p*p)^5 * p^2 := by ring
      _ ≤ (p*q)^5 * d^5 := Nat.mul_le_mul
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left p hpq) 5)
        ((Nat.pow_le_pow_left hpq 2).trans h)
      _ = (p*q*d)^5 := by ring
      _ ≤ m^5 := Nat.pow_le_pow_left hm 5

theorem gap_alternative (hn : ¬ Covers) (B : ℕ) : LongGap B ∨ PairGap B := by
  by_cases h : LongGap B
  · exact .inl h
  right
  unfold LongGap at h
  push Not at h
  obtain ⟨R, hR⟩ := h
  obtain ⟨T, hT⟩ := last_crossing hn (B+R)
  refine ⟨T, ?_⟩
  intro X hX
  obtain ⟨p, q, hpX, hXq, ⟨hp, hq, hpb, -, -, m, hm, hdiv, hr, hc, hu⟩, hqclear⟩ :=
    hT X hX
  have hmpos := hm.two_le
  have hpqm := Nat.le_of_dvd (by omega : 0 < m) hdiv
  refine ⟨p, q, hp, hq, by omega, hpX, hXq, ?_,
    clear_mono hc (by omega) hpqm, clear_mono hqclear (by omega) le_rfl⟩
  obtain ⟨t, ht⟩ := hdiv
  by_cases he : t = 1
  · simpa [ht, he] using hm
  obtain ⟨d, hd, hdt⟩ := Nat.exists_prime_and_dvd he
  have hdm : d ∣ m := by rw [ht]; exact dvd_mul_of_dvd_right hdt _
  have hdb : B+R < d := lt_of_not_ge (fun hle => hr _ hd.one_lt hle hdm)
  have htpos : 0 < t := by
    by_contra! hle
    rw [show t = 0 by omega, Nat.mul_zero] at ht
    omega
  have hmd : p*q*d ≤ m :=
    ht.symm ▸ Nat.mul_le_mul_left (p*q) (Nat.le_of_dvd htpos hdt)
  rcases extra_factor (hpX.trans hXq.le) hd.pos hmd with h1 | h2
  · exact (hR d (by omega) hd q h1 (clear_mono (hu d hd.one_lt hdm) (by omega) le_rfl)).elim
  · exact (hR p (by omega) hp m h2 (clear_mono hc (by omega) le_rfl)).elim

def connectors (p q X : ℕ) : Finset ℕ :=
  (Finset.range (X+1)).filter fun k =>
    19 ≤ q*k ∧ Nat.Prime (q*k-16) ∧ 1 < Nat.gcd (p+16) (q*k)

def smaller (p : ℕ) : Finset ℕ :=
  (Finset.range p).filter fun t => 5 ≤ t ∧ t.Prime

def Hits (p : ℕ) := ∃ n ≥ 1, a n = p+16

theorem missing_successor {p i : ℕ} (hp : p.Prime) (hn : ¬ Hits p)
    (hg : 1 < Nat.gcd (p+16) (x i)) : x (i+1)-16 ∈ smaller p := by
  have hmiss : ∀ j, x j ≠ p+16 := fun j hj =>
    hn ⟨j+2, by omega, (atHead j).trans hj⟩
  have hmem : p+16 ∈ pool i := by
    refine ⟨by simpa using hp, ?_, hg⟩
    rw [history]
    rintro (he | ⟨j, -, hj⟩)
    · exact hn ⟨1, le_rfl, he.symm⟩
    · exact hmiss j hj
  have hle : x (i+1) ≤ p+16 := Nat.sInf_le hmem
  have hne := hmiss (i+1)
  have h19 : x (i+1) ≠ 19 := fun he =>
    (Nat.succ_ne_zero i) (distinct (show x (i+1) = x 0 from he))
  obtain ⟨hlo, -, hpr⟩ := invariant (i+1)
  have ho := Nat.odd_iff.mp (invariant (i+1)).2.1
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hpr⟩

theorem hit_by_count {X p : ℕ} (hX : 19 ≤ X) (hp : p.Prime)
    (hc : ∀ q ≤ X, q.Prime → 2 < q →
      (smaller p).card < (connectors p q X).card) : Hits p := by
  classical
  by_contra hn
  have hn' : ¬ Covers := fun h => hn (h p hp)
  obtain ⟨i, q, r, hq, hqX, hqi, -, hxr, hd, -⟩ := cross_factor hn' hX
  have hq2 : 2 < q := by
    have := hq.two_le
    have := Nat.odd_iff.mp (odd_divisor hqi)
    omega
  have prev : ∀ k ∈ connectors p q X, ∃ j, x j = q*k := by
    intro k hk
    obtain ⟨hkX, hlo, hpr, -⟩ := Finset.mem_filter.mp hk
    have hkr := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hkX)) hxr
    have hi := (invariant (i+1)).1
    have hlt := (Nat.mul_lt_mul_of_pos_left hkr hq.pos).trans_le
      (Nat.le_of_dvd (by omega : 0 < x (i+1)) hd)
    obtain h | ⟨j, -, hj⟩ := earlier hpr hq.one_lt (dvd_mul_right _ _) hqi hlt
    · omega
    · exact ⟨j, hj⟩
  choose! J hJ using prev
  apply (hc q hqX hq hq2).not_ge
  apply Finset.card_le_card_of_injOn (fun k => x (J k+1) - 16)
  · intro k hk
    apply missing_successor hp hn
    rw [hJ k hk]
    exact (Finset.mem_filter.mp hk).2.2.2
  · intro k hk l hl he
    change x (J k+1) - 16 = x (J l+1) - 16 at he
    have := (invariant (J k+1)).1
    have := (invariant (J l+1)).1
    have heq := distinct (show x (J k+1) = x (J l+1) by omega)
    exact Nat.eq_of_mul_eq_mul_left hq.pos
      ((hJ k hk).symm.trans ((congrArg x (Nat.succ.inj heq)).trans (hJ l hl)))

theorem semiprime_forces {p t i : ℕ} (hp : p.Prime) (hm : (p+16).Prime)
    (ht : t.Prime) (he : x i = (p+16)*t) : Hits p := by
  by_contra hn
  cases i with
  | zero =>
    have := hp.two_le
    have := ht.two_le
    change 19 = (p+16)*t at he
    have := Nat.mul_le_mul (by omega : 18 ≤ p+16) ht.two_le
    omega
  | succ i =>
    obtain ⟨hd, hdi, hdm⟩ := control i
    rw [he] at hdm
    have hti : t ∣ x i := by
      rcases hd.dvd_mul.mp hdm with h | h
      · have hl := lt_mul_of_one_lt_right hm.pos ht.one_lt
        rw [← he] at hl
        have hprev := earlier (by simpa using hp : Nat.Prime (p+16-16))
          hd.one_lt h hdi hl
        obtain h18 | ⟨j, -, hj⟩ := hprev
        · exact (hn ⟨1, le_rfl, h18.symm⟩).elim
        · exact (hn ⟨j+2, by omega, (atHead j).trans hj⟩).elim
      · rwa [← (Nat.prime_dvd_prime_iff_eq hd ht).mp h]
    have hg := gcd_gt hm.pos hm.one_lt (dvd_refl (p+16))
      (show p+16 ∣ x (i+1) by rw [he]; exact dvd_mul_right _ _)
    have hs := Finset.mem_range.mp
      (Finset.mem_filter.mp (missing_successor hp hn hg)).1
    obtain ⟨hd', hdm', hdn⟩ := control (i+1)
    rw [he] at hdm'
    have hl := Nat.le_of_dvd (by have := (invariant (i+1+1)).1; omega : 0 < x (i+1+1)) hdn
    rcases hd'.dvd_mul.mp hdm' with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hd' hm).mp h] at hl
      omega
    · rw [(Nat.prime_dvd_prime_iff_eq hd' ht).mp h] at hdn
      have hu := lt_mul_of_one_lt_right hm.pos ht.one_lt
      have hy := (invariant (i+1+1)).1
      have hprior := earlier (invariant (i+1+1)).2.2 ht.one_lt hdn hti (by omega)
      rcases hprior with h|⟨j, hj, hj'⟩
      · omega
      · have := distinct hj'
        omega

def valid (L : List ℕ) (b : ℕ) : Prop :=
  (b-16).Prime ∧ b ∉ L ∧ 1 < Nat.gcd b (L.headD 0)

instance (L : List ℕ) (b : ℕ) : Decidable (valid L b) := by unfold valid; infer_instance

def testStep (L : List ℕ) (b : ℕ) := valid L b ∧ ∀ m < b, ¬valid L m

instance (L : List ℕ) (b : ℕ) : Decidable (testStep L b) := by unfold testStep; infer_instance

theorem tested_step {L : List ℕ} {i b : ℕ} (he : f i = L) (h : testStep L b) :
    f (i+1) = b :: L := by
  subst L
  have hle : x (i+1) ≤ b := Nat.sInf_le (show b ∈ pool i from h.1)
  have hge : b ≤ x (i+1) := le_of_not_gt fun hlt => h.2 _ hlt (chosen i)
  rw [step, le_antisymm hle hge]

def follows (L : List ℕ) : List ℕ → Bool
  | [] => true
  | b :: rest => decide (testStep L b) && follows (b :: L) rest

theorem tested_run {L : List ℕ} {i : ℕ} (he : f i = L) (R : List ℕ)
    (h : follows L R = true) : f (i+R.length) = R.reverse ++ L := by
  induction R generalizing i L with
  | nil => simpa
  | cons b R ih =>
    simp only [follows, Bool.and_eq_true, decide_eq_true_eq] at h
    have h' := ih (tested_step he h.1) h.2
    rw [List.length_cons, List.reverse_cons, ← Nat.add_assoc, Nat.add_right_comm]
    simpa using h'

theorem first_eleven : f 9 = [69,63,35,45,39,33,27,21,57,19,18] := by
  exact tested_run (i := 0) (L := [19,18]) rfl [57,21,27,33,39,45,35,63,69]
    (by decide +kernel)

theorem hit_seven : Hits 7 := by
  apply semiprime_forces (t := 3) (i := 9) (by decide) (by decide) (by decide)
  rw [x, first_eleven]
  rfl

theorem through_eighty_seven :
    f 13 = [87,75,207,23,69,63,35,45,39,33,27,21,57,19,18] := by
  exact tested_run first_eleven [23,207,75,87] (by decide +kernel)

theorem hit_thirteen : Hits 13 := by
  apply semiprime_forces (t := 3) (i := 13) (by decide) (by decide) (by decide)
  rw [x, through_eighty_seven]
  rfl

theorem hit_of_mem {p i : ℕ} (h : p+16 ∈ f i) : Hits p := by
  rcases (history _ _).mp h with he | ⟨j, -, hj⟩
  · exact ⟨1, le_rfl, he.symm⟩
  · exact ⟨j+2, by omega, (atHead j).trans hj⟩

theorem small_targets (p : ℕ) (hp : p.Prime) (hle : p ≤ 30) : Hits p := by
  by_cases h : p = 13
  · exact h.symm ▸ hit_thirteen
  apply hit_of_mem (i := 13)
  rw [through_eighty_seven]
  revert h hp
  exact (by decide : ∀ p ≤ 30, Nat.Prime p → p ≠ 13 →
    p+16 ∈ ([87,75,207,23,69,63,35,45,39,33,27,21,57,19,18] : List ℕ)) p hle

theorem hit_five : Hits 5 := by
  apply hit_by_count (by decide : 19 ≤ 19) (by decide)
  decide +kernel

theorem hit_eleven : Hits 11 := by
  apply hit_by_count (by decide : 19 ≤ 31) (by decide)
  decide +kernel

theorem composite_class (K : ℕ) :
    ∃ a d T : ℕ, 0 < d ∧ a.Coprime d ∧
      ∀ n > T, n ≡ a [MOD d] → ∀ k, 1 ≤ k → k ≤ K → ¬(n*k-16).Prime := by
  induction K with
  | zero =>
    exact ⟨1,1,0, by decide, by decide, by intros; omega⟩
  | succ K ih =>
    obtain ⟨a, d, T, hd, ha, h⟩ := ih
    obtain ⟨r, hr, hpr⟩ := Nat.exists_infinite_primes (d+K+18)
    have co (s : ℕ) (hs : 0 < s) (hsr : s < r) : s.Coprime r :=
      (hpr.coprime_iff_not_dvd.mpr (fun he => hsr.not_ge (Nat.le_of_dvd hs he))).symm
    obtain ⟨v, -, hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime
      (co (K+1) (by omega) (by omega)) hpr.one_lt
    have hv' : (K+1)*v ≡ 1 [MOD r] := by
      change _ = 1 % r
      rwa [Nat.mod_eq_of_lt hpr.one_lt]
    obtain ⟨b, hba, hbv⟩ := Nat.chineseRemainder (co d hd (by omega)) a (16*v)
    have hb : b*(K+1) ≡ 16 [MOD r] := by
      apply (hbv.mul_right (K+1)).trans
      rw [Nat.mul_assoc, Nat.mul_comm v]
      simpa using hv'.mul_left 16
    have hbd : b.Coprime d := by
      have hg := (hba.dvd_iff (Nat.gcd_dvd_right b d)).mp (Nat.gcd_dvd_left b d)
      exact Nat.eq_one_of_dvd_one (ha.gcd_eq_one ▸ Nat.dvd_gcd hg (Nat.gcd_dvd_right b d))
    have hbr : b.Coprime r := by
      apply Nat.Coprime.symm
      apply hpr.coprime_iff_not_dvd.mpr
      intro hdiv
      have h16 := (hb.dvd_iff (dvd_refl r)).mp (dvd_mul_of_dvd_left hdiv (K+1))
      have := Nat.le_of_dvd (by decide : 0 < 16) h16
      omega
    refine ⟨b, d*r, T+r+16, Nat.mul_pos hd hpr.pos, hbd.mul_right hbr, ?_⟩
    intro n hn he k hk hK
    rcases hK.eq_or_lt with rfl | hlt
    · have he' := he.of_dvd (dvd_mul_left r d)
      have hm := (he'.mul_right (K+1)).trans hb
      have hle := Nat.le_mul_of_pos_right n (show 0 < K+1 by omega)
      have hdiv := (Nat.modEq_iff_dvd' (by omega : 16 ≤ n*(K+1))).mp hm.symm
      intro hp
      rcases hp.eq_one_or_self_of_dvd r hdiv with h1 | h1 <;> omega
    · exact h n (by omega) ((he.of_dvd (dvd_mul_right d r)).trans hba) k hk (by omega)

theorem no_fixed_list (K N : ℕ) :
    ∃ q > N, q.Prime ∧ ∀ k, 1 ≤ k → k ≤ K → ¬(q*k-16).Prime := by
  obtain ⟨a, d, T, hd, ha, h⟩ := composite_class K
  obtain ⟨q, hq, hp, he⟩ := Nat.forall_exists_prime_gt_and_modEq (T+N) hd.ne' ha
  exact ⟨q, by omega, hp, h q (by omega) he⟩
theorem via_recurrence (h : Recurs 3) : type_of% @OMA.S_oeis_a257314.main :=
  ⟨prime_values, inj_values, three_iff.mp h⟩

theorem via_paths (B : ℕ)
    (h : ¬ ∃ c : ℕ → ℕ, Function.Injective c ∧ ∀ j, Move B (c j) (c (j+1))) :
    type_of% @OMA.S_oeis_a257314.main :=
  ⟨prime_values, inj_values, by
    change Covers
    by_contra hn
    exact h (ray hn B)⟩

theorem via_gaps (B : ℕ) (hl : ¬ LongGap B) (hp : ¬ PairGap B) :
    type_of% @OMA.S_oeis_a257314.main :=
  ⟨prime_values, inj_values, by
    change Covers
    by_contra hn
    exact (gap_alternative hn B).elim hl hp⟩

theorem via_counts
    (hc : ∀ p, p.Prime → 30 < p → ∃ X ≥ 19, ∀ q ≤ X, q.Prime → 2 < q →
      (smaller p).card < (connectors p q X).card) :
    type_of% @OMA.S_oeis_a257314.main := by
  refine ⟨prime_values, inj_values, ?_⟩
  intro p hp
  rcases le_or_gt p 30 with h|h
  · exact small_targets p hp h
  · obtain ⟨X, hX, ht⟩ := hc p hp h
    exact hit_by_count hX hp ht

end ShiftedEKG
#print axioms ShiftedEKG.via_recurrence
#print axioms ShiftedEKG.via_paths
#print axioms ShiftedEKG.via_gaps
#print axioms ShiftedEKG.via_counts
#print axioms ShiftedEKG.no_fixed_list
#print axioms ShiftedEKG.hit_five
#print axioms ShiftedEKG.hit_eleven
#print axioms ShiftedEKG.semiprime_forces
#print axioms ShiftedEKG.finite_moves
#print axioms ShiftedEKG.sufficient
