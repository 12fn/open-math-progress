import OMAStatements.S_oeis_a225552
namespace OMA.A225552Work
open OMA.S_oeis_a225552

def lengths (n : ℕ) : Set ℕ :=
  {k | ∃ wk q bk, Start n wk q bk ∧ IsLeast {j | Win n j wk q bk} k}

lemma onBoard_finite (n : ℕ) : {s | OnBoard n s}.Finite := by
  have hf := (Set.finite_Ico (0 : ℤ) (n : ℤ)).prod
    (Set.finite_Ico (0 : ℤ) (n : ℤ))
  exact hf.subset (by intro s h; exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩)

lemma least_lengths_subsingleton (n : ℕ) (wk q bk : ℤ × ℤ) :
    {k | IsLeast {j | Win n j wk q bk} k}.Subsingleton := by
  intro i hi j hj
  exact hi.unique hj

lemma lengths_finite (n : ℕ) : (lengths n).Finite := by
  have hf := (onBoard_finite n).biUnion (fun wk _ =>
    (onBoard_finite n).biUnion (fun q _ =>
      (onBoard_finite n).biUnion (fun bk _ =>
        (least_lengths_subsingleton n wk q bk).finite)))
  apply hf.subset
  rintro k ⟨wk, q, bk, hs, hk⟩
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨wk, hs.1, q, hs.2.1, bk, hs.2.2.1, hk⟩

lemma lengths_bddAbove (n : ℕ) : BddAbove (lengths n) :=
  (lengths_finite n).bddAbove

lemma least_length_le_a {n k : ℕ} {wk q bk : ℤ × ℤ}
    (hs : Start n wk q bk) (hk : IsLeast {j | Win n j wk q bk} k) :
    k ≤ a n := by
  exact le_csSup (lengths_bddAbove n) ⟨wk, q, bk, hs, hk⟩

lemma a_attained {n : ℕ} (h : (lengths n).Nonempty) :
    ∃ wk q bk, Start n wk q bk ∧ IsLeast {j | Win n j wk q bk} (a n) :=
  Nat.sSup_mem h (lengths_bddAbove n)


lemma reach_aligned {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ}
    (h : Reach blk q s) : q.1 = s.1 ∨ q.2 = s.2 := by
  obtain ⟨d, hd, k, hk, he, _⟩ := h
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> simp_all

lemma mate_one_start {n : ℕ} (hn : 3 ≤ n) :
    Start n (1,2) (2,1) (0,0) := by
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide, by norm_num [KAdj], ?_⟩
  · unfold OnBoard; dsimp; omega
  · unfold OnBoard; dsimp; omega
  · unfold OnBoard; dsimp; omega
  · intro h
    have ha := reach_aligned h
    norm_num at ha

lemma mate_one_win {n : ℕ} (hn : 3 ≤ n) :
    Win n 1 (1,2) (2,1) (0,0) := by
  refine ⟨(1,2), (2,0), ?_, Or.inl ?_, ?_⟩
  · right
    refine ⟨rfl, ?_, by decide, by decide, ?_⟩
    · unfold OnBoard; dsimp; omega
    · refine ⟨(0,-1), by simp [dirs], 1, by decide, by norm_num, ?_⟩
      intro j hj hjk
      omega
  · refine ⟨(-1,0), by simp [dirs], 2, by decide, by norm_num, ?_⟩
    intro j hj hjk he
    norm_num at he
  · rintro ⟨x,y⟩ ⟨hboard, hadj, hne, hna, hatt⟩
    have hb : 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 := by
      have hx := hadj.2.1
      have hy := hadj.2.2
      simp only [abs_le] at hx hy
      simp only [OnBoard] at hboard
      omega
    have hy : y = 0 := by
      by_contra h
      have hy1 : y = 1 := by omega
      apply hna
      simp only [KAdj, ne_eq, Prod.mk.injEq, abs_le]
      omega
    have hx : x = 1 := by
      have hz := hadj.1
      simp only [ne_eq, Prod.mk.injEq] at hz
      omega
    subst x; subst y
    rcases hatt with hc | ha
    · norm_num at hc
    · exfalso
      apply ha
      refine ⟨(-1,0), by simp [dirs], 1, by decide, by norm_num, ?_⟩
      intro j hj hjk
      omega

lemma mate_one_least {n : ℕ} (hn : 3 ≤ n) :
    IsLeast {j | Win n j (1,2) (2,1) (0,0)} 1 := by
  refine ⟨mate_one_win hn, ?_⟩
  intro k hk
  cases k with
  | zero => exact False.elim hk
  | succ k => omega

lemma one_le_a {n : ℕ} (hn : 3 ≤ n) : 1 ≤ a n :=
  least_length_le_a (mate_one_start hn) (mate_one_least hn)

lemma a_attained_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ∃ wk q bk, Start n wk q bk ∧ IsLeast {j | Win n j wk q bk} (a n) := by
  apply a_attained
  exact ⟨1, (1,2), (2,1), (0,0), mate_one_start hn, mate_one_least hn⟩


lemma kAdj_symm {u v : ℤ × ℤ} (h : KAdj u v) : KAdj v u := by
  exact ⟨Ne.symm h.1, by simpa only [abs_sub_comm] using h.2.1,
    by simpa only [abs_sub_comm] using h.2.2⟩

lemma start_after_moves {n : ℕ} {wk q bk wk' q' b : ℤ × ℤ}
    (hs : Start n wk q bk) (hw : WMove n wk q bk wk' q')
    (hb : BMove n wk' q' bk b) (hc : b ≠ q') : Start n wk' q' b := by
  have hwk : OnBoard n wk' := by
    rcases hw with hk | hr
    · exact hk.2.1
    · simpa only [hr.1] using hs.1
  have hq : OnBoard n q' := by
    rcases hw with hk | hr
    · simpa only [hk.1] using hs.2.1
    · exact hr.2.1
  have hd : wk' ≠ q' := by
    rcases hw with hk | hr
    · simpa only [hk.1] using hk.2.2.2.1
    · simpa only [hr.1] using Ne.symm hr.2.2.1
  refine ⟨hwk, hq, hb.1, hd, Ne.symm hc, Ne.symm hb.2.2.1,
    fun h => hb.2.2.2.1 (kAdj_symm h), ?_⟩
  exact hb.2.2.2.2.resolve_left hc

lemma win_succ {n k : ℕ} {wk q bk : ℤ × ℤ}
    (h : Win n k wk q bk) : Win n (k+1) wk q bk := by
  induction k generalizing wk q bk with
  | zero => exact False.elim h
  | succ k ih =>
    obtain ⟨w, r, hw, hm, hb⟩ := h
    refine ⟨w, r, hw, hm, ?_⟩
    intro b hmove
    exact ⟨(hb b hmove).1, ih (hb b hmove).2⟩

lemma win_of_le {n i j : ℕ} {wk q bk : ℤ × ℤ}
    (hij : i ≤ j) (h : Win n i wk q bk) : Win n j wk q bk := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih => exact win_succ ih

lemma least_of_win_not_prev {n k : ℕ} {wk q bk : ℤ × ℤ}
    (h : Win n (k+1) wk q bk) (hprev : ¬ Win n k wk q bk) :
    IsLeast {j | Win n j wk q bk} (k+1) := by
  refine ⟨h, ?_⟩
  intro j hj
  by_contra hlt
  exact hprev (win_of_le (by omega) hj)

lemma previous_length {n k : ℕ} {wk q bk : ℤ × ℤ}
    (hs : Start n wk q bk)
    (hk : IsLeast {j | Win n j wk q bk} (k+2)) :
    ∃ w r b, Start n w r b ∧ IsLeast {j | Win n j w r b} (k+1) := by
  classical
  obtain ⟨w, r, hw, hm, hb⟩ := hk.1
  have hex : ∃ b, BMove n w r bk b ∧ ¬ Win n k w r b := by
    by_contra hn
    push Not at hn
    have hwshort : Win n (k+1) wk q bk := by
      refine ⟨w, r, hw, hm, ?_⟩
      intro b hmove
      exact ⟨(hb b hmove).1, hn b hmove⟩
    have := hk.2 (show k+1 ∈ {j | Win n j wk q bk} from hwshort)
    omega
  obtain ⟨b, hmove, hnot⟩ := hex
  refine ⟨w, r, b, start_after_moves hs hw hmove (hb b hmove).1, ?_⟩
  exact least_of_win_not_prev (hb b hmove).2 hnot

lemma lengths_no_gaps {n k j : ℕ} (hk : k ∈ lengths n)
    (hj : 1 ≤ j) (hjk : j ≤ k) : j ∈ lengths n := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases heq : j = k
    · simpa only [heq] using hk
    · have htwo : 2 ≤ k := by omega
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htwo
      obtain ⟨wk, q, bk, hs, hleast⟩ := hk
      have hprev := previous_length hs (by simpa only [Nat.add_comm] using hleast)
      exact ih (t+1) (by omega) hprev (by omega)


lemma lengths_eq_interval {n : ℕ} (hn : 3 ≤ n) :
    lengths n = Set.Icc 1 (a n) := by
  ext k
  constructor
  · rintro ⟨wk, q, bk, hs, hk⟩
    refine ⟨?_, least_length_le_a hs hk⟩
    cases k with
    | zero => exact False.elim hk.1
    | succ k => omega
  · intro hk
    exact lengths_no_gaps (a_attained_of_three_le hn) hk.1 hk.2

noncomputable def depth (n : ℕ) (p : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) : ℕ :=
  sInf {j | Win n j p.1 p.2.1 p.2.2}

def boardTriples (n : ℕ) : Set ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :=
  {s | OnBoard n s} ×ˢ {s | OnBoard n s} ×ˢ {s | OnBoard n s}

lemma boardTriples_finite (n : ℕ) : (boardTriples n).Finite :=
  (onBoard_finite n).prod ((onBoard_finite n).prod (onBoard_finite n))

lemma lengths_subset_depth_image (n : ℕ) :
    lengths n ⊆ depth n '' boardTriples n := by
  rintro k ⟨wk, q, bk, hs, hk⟩
  exact ⟨(wk,q,bk), ⟨hs.1,hs.2.1,hs.2.2.1⟩, hk.csInf_eq⟩

lemma board_ncard (n : ℕ) : {s | OnBoard n s}.ncard = n^2 := by
  have he : {s | OnBoard n s} =
      Set.Ico (0 : ℤ) n ×ˢ Set.Ico (0 : ℤ) n := by
    ext s
    simp only [OnBoard, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ico]
    tauto
  have hc : (Set.Ico (0 : ℤ) n).ncard = n := by
    rw [← Finset.coe_Ico, Set.ncard_coe_finset, Int.card_Ico]
    simp
  rw [he, Set.ncard_prod, hc]
  ring

lemma boardTriples_ncard (n : ℕ) : (boardTriples n).ncard = n^6 := by
  simp only [boardTriples, Set.ncard_prod, board_ncard]
  ring

lemma a_le_board_count {n : ℕ} (hn : 3 ≤ n) : a n ≤ n^6 := by
  have hcard : (lengths n).ncard = a n := by
    rw [lengths_eq_interval hn, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
    omega
  calc
    a n = (lengths n).ncard := hcard.symm
    _ ≤ (depth n '' boardTriples n).ncard :=
      Set.ncard_le_ncard (lengths_subset_depth_image n)
        ((boardTriples_finite n).image (depth n))
    _ ≤ (boardTriples n).ncard := Set.ncard_image_le (boardTriples_finite n)
    _ = n^6 := boardTriples_ncard n

end OMA.A225552Work
namespace OMA.A225552Work
open OMA.S_oeis_a225552

def targetValue (n : ℕ) : ℤ :=
  2*n-3+(((n+1)/2 : ℕ) : ℤ)-((n/6 : ℕ) : ℤ)

lemma targetValue_step (n : ℕ) : targetValue (n+6) = targetValue n + 14 := by
  unfold targetValue
  push_cast
  omega

lemma formula_of_six_step
    (hbase : ∀ n : ℕ, 25 ≤ n → n ≤ 30 → (a n : ℤ) = targetValue n)
    (hstep : ∀ n : ℕ, 25 ≤ n → a (n+6) = a n+14) :
    ∀ n : ℕ, 24 < n → (a n : ℤ) = targetValue n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsmall : n ≤ 30
    · exact hbase n (by omega) hsmall
    · have hm : 25 ≤ n-6 := by omega
      have hsum : n-6+6 = n := by omega
      have hi := ih (n-6) (by omega) (by omega)
      calc
        (a n : ℤ) = (a (n-6) : ℤ)+14 := by
          have he := hstep (n-6) hm
          rw [hsum] at he
          exact_mod_cast he
        _ = targetValue (n-6)+14 := by rw [hi]
        _ = targetValue n := by rw [← targetValue_step,hsum]

end OMA.A225552Work
namespace OMA.A225552Work
open OMA.S_oeis_a225552

lemma targetValue_twelve_step (n : ℕ) : targetValue (n+12) = targetValue n + 28 := by
  unfold targetValue
  push_cast
  omega

lemma formula_of_twelve_step
    (hbase : ∀ n : ℕ, 25 ≤ n → n ≤ 36 → (a n : ℤ) = targetValue n)
    (hstep : ∀ n : ℕ, 25 ≤ n → a (n+12) = a n+28) :
    ∀ n : ℕ, 24 < n → (a n : ℤ) = targetValue n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsmall : n ≤ 36
    · exact hbase n (by omega) hsmall
    · have hm : 25 ≤ n-12 := by omega
      have hsum : n-12+12 = n := by omega
      have hi := ih (n-12) (by omega) (by omega)
      calc
        (a n : ℤ) = (a (n-12) : ℤ)+28 := by
          have he := hstep (n-12) hm
          rw [hsum] at he
          exact_mod_cast he
        _ = targetValue (n-12)+28 := by rw [hi]
        _ = targetValue n := by rw [← targetValue_twelve_step,hsum]

lemma a_le_of_depth_compression {n m c : ℕ} (hn : 3 ≤ n)
    (hc : ∀ wk q bk k, Start n wk q bk → IsLeast {j | Win n j wk q bk} k →
      ∃ w r b j, Start m w r b ∧ IsLeast {i | Win m i w r b} j ∧ k ≤ j+c) :
    a n ≤ a m+c := by
  obtain ⟨wk,q,bk,hs,hk⟩ := a_attained_of_three_le hn
  obtain ⟨w,r,b,j,hs',hj,hbound⟩ := hc wk q bk (a n) hs hk
  have hle := least_length_le_a hs' hj
  omega

end OMA.A225552Work

#print axioms OMA.A225552Work.formula_of_twelve_step
#print axioms OMA.A225552Work.a_le_of_depth_compression
