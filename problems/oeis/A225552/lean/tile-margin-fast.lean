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

lemma ray_right_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    (∃ k : ℕ, 1 ≤ k ∧ s = (q.1 + k, q.2) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1+j,q.2)) ↔
    q.1 < s.1 ∧ q.2 = s.2 ∧
      ∀ x : ℤ, q.1 < x → x < s.1 → ¬ blk (x,q.2) := by
  constructor
  · rintro ⟨k, hk, rfl, hclear⟩
    refine ⟨by dsimp; omega, rfl, ?_⟩
    intro x hxl hxu
    have hj1 : 1 ≤ (x-q.1).toNat := by omega
    have hj2 : (x-q.1).toNat < k := by dsimp at hxu; omega
    have he : q.1 + ((x-q.1).toNat : ℤ) = x := by omega
    simpa only [he] using hclear _ hj1 hj2
  · rintro ⟨hx, hy, hclear⟩
    refine ⟨(s.1-q.1).toNat, by omega, ?_, ?_⟩
    · apply Prod.ext
      · dsimp; omega
      · exact hy.symm
    · intro j hj1 hj2
      exact hclear _ (by omega) (by omega)

lemma ray_left_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    (∃ k : ℕ, 1 ≤ k ∧ s = (q.1 - k, q.2) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1-j,q.2)) ↔
    s.1 < q.1 ∧ q.2 = s.2 ∧
      ∀ x : ℤ, s.1 < x → x < q.1 → ¬ blk (x,q.2) := by
  constructor
  · rintro ⟨k, hk, rfl, hclear⟩
    refine ⟨by dsimp; omega, rfl, ?_⟩
    intro x hxl hxu
    have hj1 : 1 ≤ (q.1-x).toNat := by omega
    have hj2 : (q.1-x).toNat < k := by dsimp at hxl; omega
    have he : q.1 - ((q.1-x).toNat : ℤ) = x := by omega
    simpa only [he] using hclear _ hj1 hj2
  · rintro ⟨hx, hy, hclear⟩
    refine ⟨(q.1-s.1).toNat, by omega, ?_, ?_⟩
    · apply Prod.ext
      · dsimp; omega
      · exact hy.symm
    · intro j hj1 hj2
      exact hclear _ (by omega) (by omega)

lemma ray_up_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    (∃ k : ℕ, 1 ≤ k ∧ s = (q.1, q.2 + k) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1,q.2+j)) ↔
    q.2 < s.2 ∧ q.1 = s.1 ∧
      ∀ y : ℤ, q.2 < y → y < s.2 → ¬ blk (q.1,y) := by
  constructor
  · rintro ⟨k, hk, rfl, hclear⟩
    refine ⟨by dsimp; omega, rfl, ?_⟩
    intro y hyl hyu
    have hj1 : 1 ≤ (y-q.2).toNat := by omega
    have hj2 : (y-q.2).toNat < k := by dsimp at hyu; omega
    have he : q.2 + ((y-q.2).toNat : ℤ) = y := by omega
    simpa only [he] using hclear _ hj1 hj2
  · rintro ⟨hy, hx, hclear⟩
    refine ⟨(s.2-q.2).toNat, by omega, ?_, ?_⟩
    · apply Prod.ext
      · exact hx.symm
      · dsimp; omega
    · intro j hj1 hj2
      exact hclear _ (by omega) (by omega)

lemma ray_down_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    (∃ k : ℕ, 1 ≤ k ∧ s = (q.1, q.2 - k) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1,q.2-j)) ↔
    s.2 < q.2 ∧ q.1 = s.1 ∧
      ∀ y : ℤ, s.2 < y → y < q.2 → ¬ blk (q.1,y) := by
  constructor
  · rintro ⟨k, hk, rfl, hclear⟩
    refine ⟨by dsimp; omega, rfl, ?_⟩
    intro y hyl hyu
    have hj1 : 1 ≤ (q.2-y).toNat := by omega
    have hj2 : (q.2-y).toNat < k := by dsimp at hyl; omega
    have he : q.2 - ((q.2-y).toNat : ℤ) = y := by omega
    simpa only [he] using hclear _ hj1 hj2
  · rintro ⟨hy, hx, hclear⟩
    refine ⟨(q.2-s.2).toNat, by omega, ?_, ?_⟩
    · apply Prod.ext
      · exact hx.symm
      · dsimp; omega
    · intro j hj1 hj2
      exact hclear _ (by omega) (by omega)

lemma reach_coordinates (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    Reach blk q s ↔
    (q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ x : ℤ, q.1 < x → x < s.1 → ¬ blk (x,q.2)) ∨
    (s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ x : ℤ, s.1 < x → x < q.1 → ¬ blk (x,q.2)) ∨
    (q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ y : ℤ, q.2 < y → y < s.2 → ¬ blk (q.1,y)) ∨
    (s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ y : ℤ, s.2 < y → y < q.2 → ¬ blk (q.1,y)) := by
  simp only [Reach, Slide, dirs, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, mul_one, mul_zero, add_zero, mul_neg,
    ← sub_eq_add_neg, ray_right_iff, ray_left_iff, ray_up_iff, ray_down_iff]


lemma clear_horizontal_iff (lo hi y : ℤ) (w : ℤ × ℤ) :
    (∀ x : ℤ, lo < x → x < hi → (x,y) ≠ w) ↔
      ¬ (lo < w.1 ∧ w.1 < hi ∧ y = w.2) := by
  constructor
  · intro h ⟨hl, hh, hy⟩
    exact h w.1 hl hh (Prod.ext rfl hy)
  · intro h x hl hh he
    subst w
    exact h ⟨hl, hh, rfl⟩

lemma clear_vertical_iff (lo hi x : ℤ) (w : ℤ × ℤ) :
    (∀ y : ℤ, lo < y → y < hi → (x,y) ≠ w) ↔
      ¬ (lo < w.2 ∧ w.2 < hi ∧ x = w.1) := by
  constructor
  · intro h ⟨hl, hh, hx⟩
    exact h w.2 hl hh (Prod.ext hx rfl)
  · intro h y hl hh he
    subst w
    exact h ⟨hl, hh, rfl⟩

lemma attacked_coordinates (w q b : ℤ × ℤ) :
    Attacked w q b ↔
    (q.1 < b.1 ∧ q.2 = b.2 ∧ ¬ (q.1 < w.1 ∧ w.1 < b.1 ∧ q.2 = w.2)) ∨
    (b.1 < q.1 ∧ q.2 = b.2 ∧ ¬ (b.1 < w.1 ∧ w.1 < q.1 ∧ q.2 = w.2)) ∨
    (q.2 < b.2 ∧ q.1 = b.1 ∧ ¬ (q.2 < w.2 ∧ w.2 < b.2 ∧ q.1 = w.1)) ∨
    (b.2 < q.2 ∧ q.1 = b.1 ∧ ¬ (b.2 < w.2 ∧ w.2 < q.2 ∧ q.1 = w.1)) := by
  simp only [Attacked, reach_coordinates, clear_horizontal_iff, clear_vertical_iff]

instance (w q b : ℤ × ℤ) : Decidable (Attacked w q b) := by
  exact decidable_of_iff _ (attacked_coordinates w q b).symm

instance (n : ℕ) (s : ℤ × ℤ) : Decidable (OnBoard n s) := by
  unfold OnBoard
  infer_instance

instance (a b : ℤ × ℤ) : Decidable (KAdj a b) := by
  unfold KAdj
  infer_instance

instance (n : ℕ) (w q bk b : ℤ × ℤ) : Decidable (BMove n w q bk b) := by
  unfold BMove
  infer_instance

instance (n : ℕ) (w q b : ℤ × ℤ) : Decidable (Start n w q b) := by
  unfold Start
  infer_instance


lemma reach_or_iff (p₁ p₂ : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    Reach (fun t => p₁ t ∨ p₂ t) q s ↔ Reach p₁ q s ∧ Reach p₂ q s := by
  simp only [reach_coordinates, not_or, forall_and]
  constructor
  · tauto
  · rintro ⟨h₁, h₂⟩
    rcases h₁ with h₁ | h₁ | h₁ | h₁ <;>
      rcases h₂ with h₂ | h₂ | h₂ | h₂
    all_goals first
      | omega
      | exact Or.inl ⟨h₁.1, h₁.2.1, h₁.2.2, h₂.2.2⟩
      | exact Or.inr (Or.inl ⟨h₁.1, h₁.2.1, h₁.2.2, h₂.2.2⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨h₁.1, h₁.2.1, h₁.2.2, h₂.2.2⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨h₁.1, h₁.2.1, h₁.2.2, h₂.2.2⟩))

lemma wmove_decomposed (n : ℕ) (w q b w' q' : ℤ × ℤ) :
    WMove n w q b w' q' ↔
    ((q' = q ∧ OnBoard n w' ∧ KAdj w w' ∧ w' ≠ q ∧ w' ≠ b ∧ ¬ KAdj w' b) ∨
      (w' = w ∧ OnBoard n q' ∧ q' ≠ w ∧ q' ≠ b ∧
        Attacked w q q' ∧ Attacked b q q')) := by
  unfold WMove
  rw [reach_or_iff]
  rfl

instance (n : ℕ) (w q b w' q' : ℤ × ℤ) : Decidable (WMove n w q b w' q') :=
  decidable_of_iff _ (wmove_decomposed n w q b w' q').symm

end OMA.A225552Work
namespace OMA.A225552Work
open OMA.S_oeis_a225552

lemma mate_requires_close {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hboard : OnBoard n bk) (ha : Attacked w q bk)
    (hno : ¬ ∃ b, BMove n w q bk b) :
    |w.1-bk.1| ≤ 2 ∧ |w.2-bk.2| ≤ 2 := by
  by_contra hfar
  have safe : ∀ b : ℤ × ℤ, OnBoard n b → KAdj bk b →
      q.1 ≠ b.1 → q.2 ≠ b.2 → False := by
    intro b hboard' hadj hx hy
    apply hno
    refine ⟨b,hboard',hadj,?_,?_,Or.inr ?_⟩
    · intro he
      subst b
      simp only [KAdj, abs_le] at hadj
      simp only [abs_le] at hfar
      omega
    · intro hclose
      simp only [KAdj, abs_le] at hadj hclose
      simp only [abs_le] at hfar
      omega
    · intro hattack
      exact (reach_aligned hattack).elim hx hy
  have halign : (q.1 ≠ bk.1 ∧ q.2 = bk.2) ∨
      (q.1 = bk.1 ∧ q.2 ≠ bk.2) := by
    rw [attacked_coordinates] at ha
    omega
  obtain ⟨hxl,hxu,hyl,hyu⟩ := hboard
  rcases halign with hh | hv
  · by_cases hz : bk.2 = 0
    · apply safe (bk.1, bk.2+1)
      · unfold OnBoard; dsimp; omega
      · simp only [KAdj, ne_eq, Prod.ext_iff, abs_le]; omega
      · exact hh.1
      · dsimp; omega
    · apply safe (bk.1, bk.2-1)
      · unfold OnBoard; dsimp; omega
      · simp only [KAdj, ne_eq, Prod.ext_iff, abs_le]; omega
      · exact hh.1
      · dsimp; omega
  · by_cases hz : bk.1 = 0
    · apply safe (bk.1+1, bk.2)
      · unfold OnBoard; dsimp; omega
      · simp only [KAdj, ne_eq, Prod.ext_iff, abs_le]; omega
      · dsimp; omega
      · exact hv.2
    · apply safe (bk.1-1, bk.2)
      · unfold OnBoard; dsimp; omega
      · simp only [KAdj, ne_eq, Prod.ext_iff, abs_le]; omega
      · dsimp; omega
      · exact hv.2

lemma wmove_king_distance {n : ℕ} {wk q bk w r : ℤ × ℤ}
    (h : WMove n wk q bk w r) : |wk.1-w.1| ≤ 1 ∧ |wk.2-w.2| ≤ 1 := by
  rcases h with hk | hr
  · exact hk.2.2.1.2
  · simp only [hr.1, sub_self, abs_zero]
    omega

lemma win_requires_king_distance {n k : ℕ} {wk q bk : ℤ × ℤ}
    (hn : 2 ≤ n) (hboard : OnBoard n bk) (h : Win n k wk q bk) :
    |wk.1-bk.1| ≤ 2*(k : ℤ)+1 ∧ |wk.2-bk.2| ≤ 2*(k : ℤ)+1 := by
  induction k generalizing wk q bk with
  | zero => exact False.elim h
  | succ k ih =>
    obtain ⟨w,r,hw,hm,hb⟩ := h
    have hdist := wmove_king_distance hw
    by_cases hex : ∃ b, BMove n w r bk b
    · obtain ⟨b,hmove⟩ := hex
      have hnext := ih hmove.1 (hb b hmove).2
      have hbdis := hmove.2.1.2
      simp only [abs_le] at hdist hnext hbdis ⊢
      push_cast
      omega
    · have hmate := mate_requires_close hn hboard (hm.resolve_right hex) hex
      simp only [abs_le] at hdist hmate ⊢
      push_cast
      omega

end OMA.A225552Work
namespace OMA.A225552Work
open OMA.S_oeis_a225552

structure SquareInvolution (n : ℕ) (f : (ℤ × ℤ) → (ℤ × ℤ)) : Prop where
  inv : Function.Involutive f
  board : ∀ s, OnBoard n (f s) ↔ OnBoard n s
  adj : ∀ s t, KAdj (f s) (f t) ↔ KAdj s t
  attack : ∀ w q b, Attacked (f w) (f q) (f b) ↔ Attacked w q b

namespace SquareInvolution

variable {n : ℕ} {f : (ℤ × ℤ) → (ℤ × ℤ)} (h : SquareInvolution n f)
include h

lemma apply_twice (s : ℤ × ℤ) : f (f s) = s := h.inv s

lemma wmove (wk q bk w r : ℤ × ℤ) :
    WMove n (f wk) (f q) (f bk) (f w) (f r) ↔ WMove n wk q bk w r := by
  simp only [wmove_decomposed, ne_eq, h.inv.injective.eq_iff, h.board, h.adj, h.attack]

lemma bmove (w q bk b : ℤ × ℤ) :
    BMove n (f w) (f q) (f bk) (f b) ↔ BMove n w q bk b := by
  simp only [BMove, ne_eq, h.inv.injective.eq_iff, h.board, h.adj, h.attack]

lemma start (w q b : ℤ × ℤ) :
    Start n (f w) (f q) (f b) ↔ Start n w q b := by
  simp only [Start, ne_eq, h.inv.injective.eq_iff, h.board, h.adj, h.attack]

lemma win_forward {k : ℕ} {wk q bk : ℤ × ℤ}
    (hw : Win n k wk q bk) : Win n k (f wk) (f q) (f bk) := by
  induction k generalizing wk q bk with
  | zero => exact False.elim hw
  | succ k ih =>
    obtain ⟨w,r,hm,hnstal,hb⟩ := hw
    refine ⟨f w,f r,(h.wmove _ _ _ _ _).mpr hm,?_,?_⟩
    · rcases hnstal with ha | ⟨b,hb⟩
      · exact Or.inl ((h.attack _ _ _).mpr ha)
      · exact Or.inr ⟨f b,(h.bmove _ _ _ _).mpr hb⟩
    · intro b hb'
      have hb0 : BMove n w r bk (f b) := by
        apply (h.bmove _ _ _ _).mp
        simpa only [h.apply_twice] using hb'
      obtain ⟨hc,hwin⟩ := hb (f b) hb0
      refine ⟨?_,?_⟩
      · intro he
        apply hc
        simp only [he,h.apply_twice]
      · simpa only [h.apply_twice] using ih hwin

lemma win (k : ℕ) (wk q bk : ℤ × ℤ) :
    Win n k (f wk) (f q) (f bk) ↔ Win n k wk q bk := by
  constructor
  · intro hw
    simpa only [h.apply_twice] using h.win_forward hw
  · exact h.win_forward

end SquareInvolution

theorem swapInvolution (n : ℕ) : SquareInvolution n Prod.swap where
  inv s := by cases s; rfl
  board s := by simp only [OnBoard, Prod.fst_swap, Prod.snd_swap]; tauto
  adj s t := by
    simp only [KAdj, ne_eq, Prod.swap_inj, Prod.fst_swap, Prod.snd_swap]
    tauto
  attack w q b := by
    simp only [attacked_coordinates, Prod.fst_swap, Prod.snd_swap]
    tauto

def reflectX (n : ℕ) (s : ℤ × ℤ) : ℤ × ℤ := ((n : ℤ)-1-s.1,s.2)

theorem reflectXInvolution (n : ℕ) : SquareInvolution n (reflectX n) where
  inv s := by
    apply Prod.ext
    · simp only [reflectX]; omega
    · rfl
  board s := by
    simp only [reflectX, OnBoard]
    omega
  adj s t := by
    simp only [reflectX, KAdj, ne_eq, Prod.ext_iff, abs_le]
    omega
  attack w q b := by
    simp only [attacked_coordinates,reflectX]
    omega

lemma win_swap (n k : ℕ) (wk q bk : ℤ × ℤ) :
    Win n k wk.swap q.swap bk.swap ↔ Win n k wk q bk :=
  (swapInvolution n).win k wk q bk

lemma win_reflectX (n k : ℕ) (wk q bk : ℤ × ℤ) :
    Win n k (reflectX n wk) (reflectX n q) (reflectX n bk) ↔ Win n k wk q bk :=
  (reflectXInvolution n).win k wk q bk

end OMA.A225552Work
namespace OMA.A225552Work
open OMA.S_oeis_a225552

lemma mate_requires_edge {n : ℕ} {w q bk : ℤ × ℤ}
    (hboard : OnBoard n bk) (hsep : ¬ (|w.1-bk.1| ≤ 1 ∧ |w.2-bk.2| ≤ 1))
    (ha : Attacked w q bk) (hno : ¬ ∃ b, BMove n w q bk b) :
    bk.1 = 0 ∨ bk.1 = n-1 ∨ bk.2 = 0 ∨ bk.2 = n-1 := by
  have cover : ∀ b : ℤ × ℤ, OnBoard n b → KAdj bk b →
      q.1 ≠ b.1 → q.2 ≠ b.2 →
      |b.1-w.1| ≤ 1 ∧ |b.2-w.2| ≤ 1 := by
    intro b hb hadj hx hy
    by_contra hfar
    apply hno
    refine ⟨b,hb,hadj,?_,?_,Or.inr ?_⟩
    · intro he
      subst b
      simp at hfar
    · exact fun h => hfar h.2
    · intro hattack
      exact (reach_aligned hattack).elim hx hy
  by_contra hedge
  obtain ⟨hxl,hxu,hyl,hyu⟩ := hboard
  have halign : (q.1 ≠ bk.1 ∧ q.2 = bk.2) ∨
      (q.1 = bk.1 ∧ q.2 ≠ bk.2) := by
    rw [attacked_coordinates] at ha
    omega
  rcases halign with hh | hv
  · have hp := cover (bk.1,bk.2+1) (by unfold OnBoard; dsimp; omega)
      (by simp only [KAdj, ne_eq, Prod.ext_iff, abs_le]; omega)
      hh.1 (by dsimp; omega)
    have hm := cover (bk.1,bk.2-1) (by unfold OnBoard; dsimp; omega)
      (by simp only [KAdj, ne_eq, Prod.ext_iff, abs_le]; omega)
      hh.1 (by dsimp; omega)
    simp only [abs_le] at hp hm hsep
    omega
  · have hp := cover (bk.1+1,bk.2) (by unfold OnBoard; dsimp; omega)
      (by simp only [KAdj, ne_eq, Prod.ext_iff, abs_le]; omega)
      (by dsimp; omega) hv.2
    have hm := cover (bk.1-1,bk.2) (by unfold OnBoard; dsimp; omega)
      (by simp only [KAdj, ne_eq, Prod.ext_iff, abs_le]; omega)
      (by dsimp; omega) hv.2
    simp only [abs_le] at hp hm hsep
    omega

lemma wmove_kings_separated {n : ℕ} {wk q bk w r : ℤ × ℤ}
    (hs : Start n wk q bk) (hw : WMove n wk q bk w r) :
    ¬ (|w.1-bk.1| ≤ 1 ∧ |w.2-bk.2| ≤ 1) := by
  rcases hw with hk | hr
  · exact fun h => hk.2.2.2.2.2 ⟨hk.2.2.2.2.1,h⟩
  · rw [hr.1]
    exact fun h => hs.2.2.2.2.2.2.1 ⟨hs.2.2.2.2.2.1,h⟩

lemma interior_not_win {n k : ℕ} {wk q bk : ℤ × ℤ}
    (hs : Start n wk q bk)
    (hinterior : (k : ℤ) ≤ bk.1 ∧ bk.1 < n-k ∧
      (k : ℤ) ≤ bk.2 ∧ bk.2 < n-k) : ¬ Win n k wk q bk := by
  intro hw
  induction k generalizing wk q bk with
  | zero => exact hw
  | succ k ih =>
    obtain ⟨w,r,hmove,hm,hb⟩ := hw
    by_cases hex : ∃ b, BMove n w r bk b
    · obtain ⟨b,hmove'⟩ := hex
      have hs' := start_after_moves hs hmove hmove' (hb b hmove').1
      apply ih hs' ?_ (hb b hmove').2
      have hadj := hmove'.2.1.2
      simp only [abs_le] at hadj
      push_cast at hinterior
      omega
    · have he := mate_requires_edge hs.2.2.1 (wmove_kings_separated hs hmove)
        (hm.resolve_right hex) hex
      push_cast at hinterior
      omega

end OMA.A225552Work

namespace OMA.A225552Work
open OMA.S_oeis_a225552
def reflectY (n : ℕ) (s : ℤ × ℤ) : ℤ × ℤ := (s.1,(n:ℤ)-1-s.2)

lemma reflectYInvolution (n : ℕ) : SquareInvolution n (reflectY n) where
  inv s := by apply Prod.ext; rfl; simp only [reflectY]; omega
  board s := by simp only [reflectY,OnBoard]; omega
  adj s t := by simp only [reflectY,KAdj,ne_eq,Prod.ext_iff,abs_le]; omega
  attack w q b := by simp only [attacked_coordinates,reflectY]; omega


end OMA.A225552Work
namespace OMA.A225552Work
open OMA.S_oeis_a225552

set_option maxHeartbeats 2000000 in
lemma tile_reply {n : ℕ} {w q bk : ℤ × ℤ} {x y : ℤ}
    (htile : 0 ≤ x ∧ x+1 < n ∧ 0 ≤ y ∧ y+1 < n)
    (hb : (bk.1 = x ∨ bk.1 = x+1) ∧ (bk.2 = y ∨ bk.2 = y+1))
    (hw : y+3 ≤ w.2) :
    ∃ b, BMove n w q bk b ∧
      (b.1 = x ∨ b.1 = x+1) ∧ (b.2 = y ∨ b.2 = y+1) := by
  let c := 2*x+1-bk.1
  let d := 2*y+1-bk.2
  by_cases h₁ : BMove n w q bk (c,bk.2)
  · exact ⟨(c,bk.2),h₁,by dsimp [c]; omega,hb.2⟩
  by_cases h₂ : BMove n w q bk (bk.1,d)
  · exact ⟨(bk.1,d),h₂,hb.1,by dsimp [d]; omega⟩
  refine ⟨(c,d),?_,by dsimp [c]; omega,by dsimp [d]; omega⟩
  by_contra h₃
  have cover : ∀ b : ℤ × ℤ, OnBoard n b → KAdj bk b → b.2 ≤ y+1 →
      ¬ BMove n w q bk b → q ≠ b ∧ (q.1 = b.1 ∨ q.2 = b.2) := by
    intro b hboard hadj hy hno
    have hne : b ≠ w := by intro he; subst b; omega
    have hka : ¬ KAdj b w := by
      intro hk
      have hd := hk.2.2
      simp only [abs_le] at hd
      omega
    have hcap : q ≠ b := by
      intro he
      apply hno
      exact ⟨hboard,hadj,hne,hka,Or.inl he.symm⟩
    have ha : Attacked w q b := by
      by_contra h
      exact hno ⟨hboard,hadj,hne,hka,Or.inr h⟩
    exact ⟨hcap,reach_aligned ha⟩
  have hc₁ := cover (c,bk.2) (by dsimp [OnBoard,c]; omega)
    (by simp only [KAdj,ne_eq,Prod.ext_iff,abs_le,c]; omega) (by omega) h₁
  have hc₂ := cover (bk.1,d) (by dsimp [OnBoard,d]; omega)
    (by simp only [KAdj,ne_eq,Prod.ext_iff,abs_le,d]; omega) (by dsimp [d]; omega) h₂
  have hc₃ := cover (c,d) (by dsimp [OnBoard,c,d]; omega)
    (by simp only [KAdj,ne_eq,Prod.ext_iff,abs_le,c,d]; omega) (by dsimp [d]; omega) h₃
  simp only [ne_eq,Prod.ext_iff,c,d] at hc₁ hc₂ hc₃
  omega


lemma tile_not_win {n k m : ℕ} {wk q bk : ℤ × ℤ} {x y : ℤ}
    (htile : (m:ℤ) ≤ x ∧ x+1 < n-m ∧ (m:ℤ) ≤ y ∧ y+1 < n-m)
    (hs : Start n wk q bk)
    (hb : (bk.1 = x ∨ bk.1 = x+1) ∧ (bk.2 = y ∨ bk.2 = y+1))
    (hfar : y+(k:ℤ)-m+3 ≤ wk.2) : ¬ Win n k wk q bk := by
  intro hw
  induction k generalizing wk q bk with
  | zero => exact hw
  | succ k ih =>
    by_cases hkm : k+1 ≤ m
    · exact interior_not_win hs (by push_cast; omega) hw
    obtain ⟨w,r,hm,hcheck,hnext⟩ := hw
    have hd := (wmove_king_distance hm).2
    simp only [abs_le] at hd
    obtain ⟨b,hbm,hb'⟩ := tile_reply (n:=n) (w:=w) (q:=r) (by omega) hb (by
      push_cast at hfar
      omega)
    exact ih (start_after_moves hs hm hbm (hnext b hbm).1) hb' (by
      push_cast at hfar
      omega) (hnext b hbm).2

lemma win_king_y_margin {n k m : ℕ} {wk q bk : ℤ × ℤ}
    (hs : Start n wk q bk) (hw : Win n k wk q bk)
    (hmargin : (m:ℤ)+1 ≤ bk.1 ∧ bk.1 < n-m ∧
      (m:ℤ)+1 ≤ bk.2 ∧ bk.2 < n-m) :
    wk.2-bk.2+m ≤ (k:ℤ)+1 := by
  by_contra h
  exact tile_not_win (m:=m) (x:=bk.1-1) (y:=bk.2-1)
    (by omega) hs (by omega) (by omega) hw

lemma win_requires_king_distance_margin {n k m : ℕ} {wk q bk : ℤ × ℤ}
    (hs : Start n wk q bk) (hw : Win n k wk q bk)
    (hmargin : (m:ℤ)+1 ≤ bk.1 ∧ bk.1 < n-m-1 ∧
      (m:ℤ)+1 ≤ bk.2 ∧ bk.2 < n-m-1) :
    |wk.1-bk.1|+m ≤ (k:ℤ)+1 ∧ |wk.2-bk.2|+m ≤ (k:ℤ)+1 := by
  have hy := win_king_y_margin (m:=m) hs hw (by omega)
  have hy' := win_king_y_margin (m:=m)
    (((reflectYInvolution n).start wk q bk).mpr hs)
    ((reflectYInvolution n).win_forward hw) (by dsimp [reflectY]; omega)
  have hswap := ((swapInvolution n).start wk q bk).mpr hs
  have wswap := (swapInvolution n).win_forward hw
  have hx := win_king_y_margin (m:=m) hswap wswap (by dsimp; omega)
  have hx' := win_king_y_margin (m:=m)
    (((reflectYInvolution n).start wk.swap q.swap bk.swap).mpr hswap)
    ((reflectYInvolution n).win_forward wswap) (by dsimp [reflectY]; omega)
  simp only [reflectY,Prod.fst_swap,Prod.snd_swap] at hx hx' hy'
  constructor
  · have ha : |wk.1-bk.1| ≤ (k:ℤ)+1-m := by rw [abs_le]; constructor <;> omega
    omega
  · have ha : |wk.2-bk.2| ≤ (k:ℤ)+1-m := by rw [abs_le]; constructor <;> omega
    omega

end OMA.A225552Work

#print axioms OMA.A225552Work.win_requires_king_distance_margin
