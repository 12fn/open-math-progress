import Mathlib

/-!
# OEIS A225551: Longest checkmate in king and queen versus king endgame on an n X n chessboard

Source: https://oeis.org/A225551
Credit: Sudharsan Rajendiran

A225551(n) (offset 3) is the length (number of White moves) of the longest forced checkmate in the
endgame king and queen versus king on an `n × n` chessboard, White to move. The entry conjectures that `a(n) = 2n - 3 - floor(n/2)` for `n > 8`.

Conventions (standard chess rules restricted to this material): squares are integer pairs
`(x, y)` with `0 ≤ x, y < n`. A position is given by the white king `wk`, the white queen `q` and the
black king `bk`, with White to move. A starting position is legal when the three squares are on the
board and distinct, the kings are not adjacent, and Black is not in check. White moves either the king
(one step, not onto an occupied square, not adjacent to the black king) or the queen (any distance along a rank, file or diagonal without jumping over a king; it may not
capture a king). Black then moves the king one step onto a square not adjacent to the white king and
not attacked by the queen (with the black king removed from the board, so the queen attacks through
its old square); Black may capture the queen if it is not adjacent to the white king, which ends the game
as a draw. Black is checkmated when in check with no legal move; Black having no legal move while not in
check is stalemate (a draw). `Win n k wk q bk` says White can force checkmate within `k` White moves;
the length of a won position is the least such `k`, and `a n` is the supremum of these lengths over
all legal starting positions (a bounded set, since there are finitely many positions; it is `0` when
no position is won, as in the OEIS value for the smallest boards). We checked by retrograde analysis
that this definition reproduces the OEIS terms for `3 ≤ n ≤ 8`.
-/

namespace OMA.S_oeis_a225551

/-- The square `s` lies on the `n × n` board. -/
def OnBoard (n : ℕ) (s : ℤ × ℤ) : Prop :=
  0 ≤ s.1 ∧ s.1 < n ∧ 0 ≤ s.2 ∧ s.2 < n

/-- King adjacency: distinct squares at Chebyshev distance at most `1`. -/
def KAdj (a b : ℤ × ℤ) : Prop :=
  a ≠ b ∧ |a.1 - b.1| ≤ 1 ∧ |a.2 - b.2| ≤ 1

/-- The line directions of the queen. -/
def dirs : List (ℤ × ℤ) :=
  [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)]

/-- A sliding move (or attack) along a line from `q` to `s`, where no square strictly between them
satisfies the blocking predicate `blk`. -/
def Slide (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) : Prop :=
  ∃ d ∈ dirs, ∃ k : ℕ, 1 ≤ k ∧ s = (q.1 + k * d.1, q.2 + k * d.2) ∧
    ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1 + j * d.1, q.2 + j * d.2)

/-- The queen on `q` reaches (moves to or attacks) `s`, with squares satisfying `blk` blocking lines. -/
def Reach (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) : Prop :=
  Slide blk q s

/-- The queen on `q` attacks the square `b` when the only other piece on the board is the white king
on `wk` (the black king is ignored, so it does not shield squares behind itself). -/
def Attacked (wk q b : ℤ × ℤ) : Prop :=
  Reach (fun s => s = wk) q b

/-- A legal Black king move from `bk` to `b` in the position `(wk, q, bk)`, Black to move;
`b = q` is a capture of the queen. -/
def BMove (n : ℕ) (wk q bk b : ℤ × ℤ) : Prop :=
  OnBoard n b ∧ KAdj bk b ∧ b ≠ wk ∧ ¬ KAdj b wk ∧ (b = q ∨ ¬ Attacked wk q b)

/-- A legal White move from `(wk, q, bk)` to `(wk', q', bk)`: a king move or a queen move. -/
def WMove (n : ℕ) (wk q bk wk' q' : ℤ × ℤ) : Prop :=
  (q' = q ∧ OnBoard n wk' ∧ KAdj wk wk' ∧ wk' ≠ q ∧ wk' ≠ bk ∧ ¬ KAdj wk' bk) ∨
  (wk' = wk ∧ OnBoard n q' ∧ q' ≠ wk ∧ q' ≠ bk ∧ Reach (fun s => s = wk ∨ s = bk) q q')

/-- `Win n k wk q bk`: with White to move in `(wk, q, bk)`, White can force checkmate within `k`
moves. After the White move Black is not stalemated (in check or has a move); every Black reply
must avoid capturing the queen and lead to a forced win in `k - 1`; checkmate is the case of no reply. -/
def Win (n : ℕ) : ℕ → ℤ × ℤ → ℤ × ℤ → ℤ × ℤ → Prop
  | 0, _, _, _ => False
  | k + 1, wk, q, bk => ∃ wk' q', WMove n wk q bk wk' q' ∧
      (Attacked wk' q' bk ∨ ∃ b, BMove n wk' q' bk b) ∧
      ∀ b, BMove n wk' q' bk b → b ≠ q' ∧ Win n k wk' q' b

/-- A legal starting position with White to move. -/
def Start (n : ℕ) (wk q bk : ℤ × ℤ) : Prop :=
  OnBoard n wk ∧ OnBoard n q ∧ OnBoard n bk ∧ wk ≠ q ∧ q ≠ bk ∧ wk ≠ bk ∧
    ¬ KAdj wk bk ∧ ¬ Attacked wk q bk

/-- A225551(n): the longest forced checkmate (in White moves) over all legal starting positions. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {k | ∃ wk q bk, Start n wk q bk ∧ IsLeast {j | Win n j wk q bk} k}


/-- Geometric queen alignment, without blockers. -/
def Aligned (q b : ℤ × ℤ) : Prop :=
  q.1 = b.1 ∨ q.2 = b.2 ∨ q.1 + q.2 = b.1 + b.2 ∨ q.1 - q.2 = b.1 - b.2

lemma attacked_aligned {w q b : ℤ × ℤ} (h : Attacked w q b) : Aligned q b := by
  rcases h with ⟨d, hd, k, hk, rfl, hblk⟩
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with hd | hd | hd | hd | hd | hd | hd | hd <;>
    subst d <;> simp [Aligned] <;> omega


lemma escape_left (qx qy : ℤ) (hq : (qx, qy) ≠ (0, 0)) :
    ∃ b : ℤ × ℤ, (b = (-1,-1) ∨ b = (-1,0) ∨ b = (-1,1) ∨
      b = (0,-1) ∨ b = (0,1)) ∧ ((qx,qy) = b ∨ ¬ Aligned (qx,qy) b) := by
  by_contra h
  push Not at h
  have h1 := h (-1,-1) (by simp)
  have h2 := h (-1,0) (by simp)
  have h3 := h (-1,1) (by simp)
  have h4 := h (0,-1) (by simp)
  have h5 := h (0,1) (by simp)
  simp only [Aligned, ne_eq, Prod.mk.injEq] at hq h1 h2 h3 h4 h5
  dsimp at hq h1 h2 h3 h4 h5
  omega

lemma escape_local (wx wy qx qy : ℤ)
    (hw : wx ≤ -2 ∨ 2 ≤ wx ∨ wy ≤ -2 ∨ 2 ≤ wy)
    (hq : qx ≠ 0 ∨ qy ≠ 0) :
    ∃ x y : ℤ, (-1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1) ∧
      (x ≠ 0 ∨ y ≠ 0) ∧
      (wx - x ≤ -2 ∨ 2 ≤ wx - x ∨ wy - y ≤ -2 ∨ 2 ≤ wy - y) ∧
      ((qx = x ∧ qy = y) ∨ ¬ Aligned (qx,qy) (x,y)) := by
  rcases hw with hw | hw | hw | hw
  · obtain ⟨b, hb, hsafe⟩ := escape_left (-qx) qy (by simp only [ne_eq, Prod.mk.injEq, neg_eq_zero]; omega)
    refine ⟨-b.1, b.2, ?_⟩
    rcases hb with hb | hb | hb | hb | hb <;> subst b <;>
      simp_all [Aligned, Prod.ext_iff] <;> omega
  · obtain ⟨b, hb, hsafe⟩ := escape_left qx qy (by simp only [ne_eq, Prod.mk.injEq]; omega)
    refine ⟨b.1, b.2, ?_⟩
    rcases hb with hb | hb | hb | hb | hb <;> subst b <;>
      simp_all [Aligned, Prod.ext_iff] <;> omega
  · obtain ⟨b, hb, hsafe⟩ := escape_left (-qy) qx (by simp only [ne_eq, Prod.mk.injEq, neg_eq_zero]; omega)
    refine ⟨b.2, -b.1, ?_⟩
    rcases hb with hb | hb | hb | hb | hb <;> subst b <;>
      simp_all [Aligned, Prod.ext_iff] <;> omega
  · obtain ⟨b, hb, hsafe⟩ := escape_left qy qx (by simp only [ne_eq, Prod.mk.injEq]; omega)
    refine ⟨b.2, b.1, ?_⟩
    rcases hb with hb | hb | hb | hb | hb <;> subst b <;>
      simp_all [Aligned, Prod.ext_iff] <;> omega

lemma interior_has_reply {n : ℕ} {w q b : ℤ × ℤ}
    (hxb : 0 < b.1) (hxn : b.1 + 1 < n)
    (hyb : 0 < b.2) (hyn : b.2 + 1 < n)
    (hwb : w ≠ b) (hkb : ¬ KAdj w b) (hqb : q ≠ b) :
    ∃ c, BMove n w q b c := by
  have hfar : w.1 - b.1 ≤ -2 ∨ 2 ≤ w.1 - b.1 ∨
      w.2 - b.2 ≤ -2 ∨ 2 ≤ w.2 - b.2 := by
    simp only [KAdj, not_and] at hkb
    have hh := hkb hwb
    simp only [abs_le] at hh
    omega
  have hq : q.1 - b.1 ≠ 0 ∨ q.2 - b.2 ≠ 0 := by
    simp only [ne_eq, Prod.ext_iff] at hqb
    omega
  obtain ⟨x, y, hbounds, hnonzero, hfar', hsafe⟩ :=
    escape_local (w.1-b.1) (w.2-b.2) (q.1-b.1) (q.2-b.2) hfar hq
  refine ⟨(b.1+x,b.2+y), ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [OnBoard]; omega
  · dsimp [KAdj]
    constructor
    · simp only [Prod.ext_iff]; omega
    · simp only [abs_le]; omega
  · simp only [ne_eq, Prod.ext_iff]; omega
  · simp only [KAdj, abs_le]; omega
  · rcases hsafe with hsafe | hsafe
    · left; simp only [Prod.ext_iff] at *; dsimp at *; omega
    · right
      intro hatt
      have hal := attacked_aligned hatt
      simp only [Aligned] at hsafe hal
      try dsimp at hsafe hal
      omega

lemma no_reply_on_edge {n : ℕ} {w q b : ℤ × ℤ}
    (hb : OnBoard n b) (hwb : w ≠ b) (hkb : ¬ KAdj w b) (hqb : q ≠ b)
    (hnomove : ¬ ∃ c, BMove n w q b c) :
    b.1 = 0 ∨ b.1 = (n : ℤ)-1 ∨ b.2 = 0 ∨ b.2 = (n : ℤ)-1 := by
  by_contra h
  apply hnomove
  apply interior_has_reply <;> try assumption
  all_goals dsimp [OnBoard] at hb; omega

lemma kadj_comm {a b : ℤ × ℤ} : KAdj a b ↔ KAdj b a := by
  simp only [KAdj, ne_comm, abs_sub_comm]

lemma white_preserves_separation {n : ℕ} {w q b w' q' : ℤ × ℤ}
    (hwb : w ≠ b) (hkb : ¬ KAdj w b) (hqb : q ≠ b)
    (hm : WMove n w q b w' q') : w' ≠ b ∧ ¬ KAdj w' b ∧ q' ≠ b := by
  rcases hm with ⟨rfl, _, _, _, h1, h2⟩ | ⟨rfl, _, _, h1, _⟩
  · exact ⟨h1, h2, hqb⟩
  · exact ⟨hwb, hkb, h1⟩

lemma not_win_of_margin {n k : ℕ} {w q b : ℤ × ℤ}
    (hwb : w ≠ b) (hkb : ¬ KAdj w b) (hqb : q ≠ b)
    (hxlo : (k : ℤ) ≤ b.1) (hxhi : b.1 + (k : ℤ) < n)
    (hylo : (k : ℤ) ≤ b.2) (hyhi : b.2 + (k : ℤ) < n) :
    ¬ Win n k w q b := by
  induction k generalizing w q b with
  | zero => exact id
  | succ k ih =>
    rintro ⟨w', q', hm, _, hreply⟩
    obtain ⟨hwb', hkb', hqb'⟩ := white_preserves_separation hwb hkb hqb hm
    obtain ⟨c, hc⟩ := interior_has_reply (n := n) (by omega) (by omega) (by omega)
      (by omega) hwb' hkb' hqb'
    obtain ⟨hcq, hwin⟩ := hreply c hc
    rcases hc with ⟨hboard, ⟨hne, hx, hy⟩, hcw, hck, _⟩
    simp only [abs_le] at hx hy
    exact ih hcw.symm (fun h => hck (kadj_comm.mp h)) hcq.symm
      (by omega) (by omega) (by omega) (by omega) hwin

lemma margin_lt_of_win {n k e : ℕ} {w q b : ℤ × ℤ}
    (hstart : Start n w q b) (hwin : Win n k w q b)
    (hxlo : (e : ℤ) ≤ b.1) (hxhi : b.1 + (e : ℤ) < n)
    (hylo : (e : ℤ) ≤ b.2) (hyhi : b.2 + (e : ℤ) < n) : e < k := by
  by_contra h
  rcases hstart with ⟨_, _, _, _, hqb, hwb, hkb, _⟩
  exact not_win_of_margin hwb hkb hqb (by omega) (by omega)
    (by omega) (by omega) hwin

lemma checked_quadrant_escape (qx qy : ℤ) (hq : (qx,qy) ≠ (0,0))
    (hal : Aligned (qx,qy) (0,0)) :
    ∃ b : ℤ × ℤ, (b = (1,0) ∨ b = (0,1) ∨ b = (1,1)) ∧
      ((qx,qy) = b ∨ ¬ Aligned (qx,qy) b) := by
  by_contra h
  push Not at h
  have h1 := h (1,0) (by simp)
  have h2 := h (0,1) (by simp)
  have h3 := h (1,1) (by simp)
  simp only [Aligned, ne_eq, Prod.mk.injEq] at hq hal h1 h2 h3
  dsimp at hq hal h1 h2 h3
  omega

lemma checked_local_escape (qx qy : ℤ) (hq : (qx,qy) ≠ (0,0))
    (hal : Aligned (qx,qy) (0,0)) (sx sy : ℤ)
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) :
    ∃ x y : ℤ, (x = sx ∧ y = 0 ∨ x = 0 ∧ y = sy ∨ x = sx ∧ y = sy) ∧
      ((qx = x ∧ qy = y) ∨ ¬ Aligned (qx,qy) (x,y)) := by
  obtain ⟨b, hb, he⟩ := checked_quadrant_escape (sx*qx) (sy*qy)
    (by rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;>
        simp_all [Prod.ext_iff])
    (by rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;>
        simp_all [Aligned] <;> omega)
  refine ⟨sx*b.1, sy*b.2, ?_⟩
  rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;>
    rcases hb with rfl | rfl | rfl <;> simp_all [Aligned, Prod.ext_iff] <;> omega

lemma checked_far_has_reply {n : ℕ} {w q b : ℤ × ℤ} (hn : 2 ≤ n)
    (hb : OnBoard n b) (hqb : q ≠ b) (hcheck : Attacked w q b)
    (hfar : 3 ≤ |w.1-b.1| ∨ 3 ≤ |w.2-b.2|) : ∃ c, BMove n w q b c := by
  have hx : ∃ sx : ℤ, (sx = 1 ∨ sx = -1) ∧ 0 ≤ b.1+sx ∧ b.1+sx < n := by
    by_cases h : b.1+1 < n
    · exact ⟨1, Or.inl rfl, by dsimp [OnBoard] at hb; omega, h⟩
    · exact ⟨-1, Or.inr rfl, by dsimp [OnBoard] at hb; omega, by dsimp [OnBoard] at hb; omega⟩
  have hy : ∃ sy : ℤ, (sy = 1 ∨ sy = -1) ∧ 0 ≤ b.2+sy ∧ b.2+sy < n := by
    by_cases h : b.2+1 < n
    · exact ⟨1, Or.inl rfl, by dsimp [OnBoard] at hb; omega, h⟩
    · exact ⟨-1, Or.inr rfl, by dsimp [OnBoard] at hb; omega, by dsimp [OnBoard] at hb; omega⟩
  obtain ⟨sx, hsx, hxlo, hxhi⟩ := hx
  obtain ⟨sy, hsy, hylo, hyhi⟩ := hy
  have hal := attacked_aligned hcheck
  obtain ⟨x,y,hxy,hsafe⟩ := checked_local_escape (q.1-b.1) (q.2-b.2)
    (by simp only [ne_eq, Prod.ext_iff] at hqb ⊢; omega)
    (by simp only [Aligned] at hal ⊢; omega) sx sy hsx hsy
  have hbounds : -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 := by
    rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;> omega
  have hnonzero : x ≠ 0 ∨ y ≠ 0 := by
    rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;> omega
  have hwfar : w.1-b.1 ≤ -3 ∨ 3 ≤ w.1-b.1 ∨ w.2-b.2 ≤ -3 ∨ 3 ≤ w.2-b.2 := by
    rcases hfar with h | h <;> rw [le_abs] at h <;> omega
  refine ⟨(b.1+x,b.2+y), ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [OnBoard] at hb ⊢; omega
  · simp only [KAdj, ne_eq, Prod.ext_iff, abs_le]; omega
  · simp only [ne_eq, Prod.ext_iff]; omega
  · simp only [KAdj, abs_le]; omega
  · rcases hsafe with hs | hs
    · left; exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    · right; intro ha
      have := attacked_aligned ha
      simp only [Aligned] at this hs
      omega

lemma mate_requires_near_king {n : ℕ} {w q b : ℤ × ℤ} (hn : 2 ≤ n)
    (hb : OnBoard n b) (hqb : q ≠ b) (hcheck : Attacked w q b)
    (hnomove : ¬ ∃ c, BMove n w q b c) : |w.1-b.1| ≤ 2 ∧ |w.2-b.2| ≤ 2 := by
  by_contra h
  apply hnomove
  apply checked_far_has_reply hn hb hqb hcheck
  omega

lemma finite_least_budgets {ι : Type} [Finite ι] (P : ι → ℕ → Prop) :
    Set.Finite {k | ∃ i, IsLeast {j | P i j} k} := by
  have hf (i : ι) : Set.Finite {k | IsLeast {j | P i j} k} :=
    Set.Subsingleton.finite (fun _ hx _ hy => hx.unique hy)
  simpa only [Set.iUnion_ofPred] using Set.finite_iUnion hf

lemma onboard_finite (n : ℕ) : Set.Finite {s | OnBoard n s} := by
  exact ((Set.finite_Ico (0 : ℤ) n).prod (Set.finite_Ico (0 : ℤ) n)).subset
    (fun s hs => ⟨⟨hs.1, hs.2.1⟩, hs.2.2⟩)

lemma finite_lengths (n : ℕ) :
    Set.Finite {k | ∃ w q b, Start n w q b ∧ IsLeast {j | Win n j w q b} k} := by
  let Sq := {s : ℤ × ℤ // OnBoard n s}
  let : Fintype Sq := (onboard_finite n).fintype
  have hf := finite_least_budgets (ι := Sq × Sq × Sq)
    (fun p j => Win n j p.1.val p.2.1.val p.2.2.val)
  apply hf.subset
  rintro k ⟨w, q, b, hs, hleast⟩
  exact ⟨(⟨w,hs.1⟩, ⟨q,hs.2.1⟩, ⟨b,hs.2.2.1⟩), hleast⟩

lemma lengths_bddAbove (n : ℕ) :
    BddAbove {k | ∃ w q b, Start n w q b ∧ IsLeast {j | Win n j w q b} k} :=
  (finite_lengths n).bddAbove

lemma longest_attained {n : ℕ}
    (hex : ∃ w q b k, Start n w q b ∧ IsLeast {j | Win n j w q b} k) :
    ∃ w q b, Start n w q b ∧ IsLeast {j | Win n j w q b} (a n) := by
  apply Nat.sSup_mem _ (lengths_bddAbove n)
  obtain ⟨w,q,b,k,hs,hk⟩ := hex
  exact ⟨k,w,q,b,hs,hk⟩

lemma mate_one_example {n : ℕ} (hn : 3 ≤ n) :
    Start n (0,2) (2,1) (0,0) ∧ IsLeast {j | Win n j (0,2) (2,1) (0,0)} 1 := by
  have hstart : Start n (0,2) (2,1) (0,0) := by
    refine ⟨?_, ?_, ?_, by decide, by decide, by decide, ?_, ?_⟩
    · dsimp [OnBoard]; omega
    · dsimp [OnBoard]; omega
    · dsimp [OnBoard]; omega
    · norm_num [KAdj]
    · intro ha
      have h := attacked_aligned ha
      norm_num [Aligned] at h
  have hat (dx dy : ℤ) (hd : (dx,dy) ∈ dirs) :
      Attacked (0,2) (1,1) (1+dx,1+dy) := by
    refine ⟨(dx,dy), hd, 1, le_rfl, ?_, ?_⟩
    · simp
    · intro j hj hj'; omega
  have hwin : Win n 1 (0,2) (2,1) (0,0) := by
    refine ⟨(0,2), (1,1), Or.inr ?_, Or.inl ?_, ?_⟩
    · refine ⟨rfl, ?_, by decide, by decide, ?_⟩
      · dsimp [OnBoard]; omega
      · refine ⟨(-1,0), by simp [dirs], 1, le_rfl, by norm_num, ?_⟩
        intro j hj hj'; omega
    · convert hat (-1) (-1) (by simp [dirs]) using 1; norm_num
    · intro c hc
      exfalso
      rcases hc with ⟨hb, hadj, hcw, hnotadj, hqa⟩
      have heq : c = (1,0) := by
        simp only [OnBoard, KAdj, abs_le, ne_eq, Prod.ext_iff] at hb hadj hnotadj
        apply Prod.ext <;> dsimp <;> omega
      rw [heq] at hqa
      rcases hqa with hcap | hsafe
      · norm_num at hcap
      · apply hsafe
        convert hat 0 (-1) (by simp [dirs]) using 1; norm_num
  refine ⟨hstart, hwin, ?_⟩
  intro j hj
  cases j with
  | zero => exact False.elim hj
  | succ j => omega

lemma one_le_a {n : ℕ} (hn : 3 ≤ n) : 1 ≤ a n := by
  apply le_csSup (lengths_bddAbove n)
  exact ⟨(0,2),(2,1),(0,0),mate_one_example hn⟩

lemma a_attained {n : ℕ} (hn : 3 ≤ n) :
    ∃ w q b, Start n w q b ∧ IsLeast {j | Win n j w q b} (a n) := by
  exact longest_attained ⟨(0,2),(2,1),(0,0),1,mate_one_example hn⟩

lemma win_transport {n : ℕ} (f : (ℤ × ℤ) ≃ (ℤ × ℤ))
    (ha : ∀ w q b, Attacked w q b ↔ Attacked (f w) (f q) (f b))
    (hb : ∀ w q b c, BMove n w q b c ↔ BMove n (f w) (f q) (f b) (f c))
    (hw : ∀ w q b w' q', WMove n w q b w' q' ↔
      WMove n (f w) (f q) (f b) (f w') (f q'))
    (k : ℕ) : ∀ w q b, Win n k w q b → Win n k (f w) (f q) (f b) := by
  induction k with
  | zero => exact fun _ _ _ h => h.elim
  | succ k ih =>
    rintro w q b ⟨w',q',hm,hl,hr⟩
    refine ⟨f w',f q',(hw _ _ _ _ _).mp hm, ?_, ?_⟩
    · rcases hl with h | ⟨c,hc⟩
      · exact Or.inl ((ha _ _ _).mp h)
      · exact Or.inr ⟨f c,(hb _ _ _ _).mp hc⟩
    · intro c hc
      have hc' : BMove n w' q' b (f.symm c) :=
        (hb _ _ _ _).mpr (by simpa using hc)
      obtain ⟨hne,hwin⟩ := hr _ hc'
      constructor
      · intro heq
        apply hne
        apply f.injective
        simpa using heq
      · simpa using ih w' q' (f.symm c) hwin

lemma dirs_swap {d : ℤ × ℤ} (hd : d ∈ dirs) : d.swap ∈ dirs := by
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma slide_swap {blk : ℤ × ℤ → Prop} {q b : ℤ × ℤ}
    (h : Slide blk q b) : Slide (fun s => blk s.swap) q.swap b.swap := by
  obtain ⟨d,hd,k,hk,he,hclear⟩ := h
  refine ⟨d.swap,dirs_swap hd,k,hk,?_,?_⟩
  · rw [he]; rfl
  · intro j hj hj'
    exact hclear j hj hj'

lemma attacked_swap {w q b : ℤ × ℤ} :
    Attacked w q b ↔ Attacked w.swap q.swap b.swap := by
  have forward {w q b : ℤ × ℤ} (h : Attacked w q b) :
      Attacked w.swap q.swap b.swap := by
    change Slide (fun s => s = w) q b at h
    have h' := slide_swap h
    have he : (fun s : ℤ × ℤ => s.swap = w) = (fun s => s = w.swap) := by
      funext s; apply propext
      constructor
      · intro hs; have := congrArg Prod.swap hs; simpa using this
      · intro hs; rw [hs]; simp
    rw [he] at h'
    exact h'
  exact ⟨forward,fun h => by simpa using forward h⟩

lemma onboard_swap {n : ℕ} {s : ℤ × ℤ} : OnBoard n s ↔ OnBoard n s.swap := by
  simp only [OnBoard, Prod.fst_swap, Prod.snd_swap]; tauto

lemma kadj_swap {a b : ℤ × ℤ} : KAdj a b ↔ KAdj a.swap b.swap := by
  simp only [KAdj, ne_eq, Prod.swap_inj, Prod.fst_swap, Prod.snd_swap]
  tauto

lemma bmove_swap {n : ℕ} {w q b c : ℤ × ℤ} :
    BMove n w q b c ↔ BMove n w.swap q.swap b.swap c.swap := by
  simp only [BMove, ne_eq, ← onboard_swap, ← kadj_swap, Prod.swap_inj, ← attacked_swap]

lemma wmove_swap {n : ℕ} {w q b w' q' : ℤ × ℤ} :
    WMove n w q b w' q' ↔ WMove n w.swap q.swap b.swap w'.swap q'.swap := by
  have hs {w q b q' : ℤ × ℤ} (h : Reach (fun s => s = w ∨ s = b) q q') :
      Reach (fun s => s = w.swap ∨ s = b.swap) q.swap q'.swap := by
    change Slide (fun s => s = w ∨ s = b) q q' at h
    have h' := slide_swap h
    have heq : (fun s : ℤ × ℤ => s = w.swap ∨ s = b.swap) =
        (fun s => s.swap = w ∨ s.swap = b) := by
      funext s
      apply propext
      constructor
      · rintro (he | he) <;> [left; right] <;> rw [he] <;> simp
      · rintro (he | he)
        · left; have := congrArg Prod.swap he; simpa using this
        · right; have := congrArg Prod.swap he; simpa using this
    change Slide _ _ _
    rw [heq]
    exact h'
  have hf {w q b w' q' : ℤ × ℤ} (h : WMove n w q b w' q') :
      WMove n w.swap q.swap b.swap w'.swap q'.swap := by
    rcases h with ⟨hqq,hw,hk,h1,h2,h3⟩ | ⟨hww,hq,h1,h2,hr⟩
    · left
      exact ⟨congrArg Prod.swap hqq,onboard_swap.mp hw,kadj_swap.mp hk,
        (fun he => h1 (Prod.swap_inj.mp he)),(fun he => h2 (Prod.swap_inj.mp he)),
        (fun he => h3 (kadj_swap.mpr he))⟩
    · right
      exact ⟨congrArg Prod.swap hww,onboard_swap.mp hq,
        (fun he => h1 (Prod.swap_inj.mp he)),(fun he => h2 (Prod.swap_inj.mp he)),hs hr⟩
  exact ⟨hf,fun h => by simpa using hf h⟩

lemma win_swap {n k : ℕ} {w q b : ℤ × ℤ} :
    Win n k w q b ↔ Win n k w.swap q.swap b.swap := by
  have hf := win_transport (n := n) (Equiv.prodComm ℤ ℤ)
    (fun _ _ _ => attacked_swap) (fun _ _ _ _ => bmove_swap)
    (fun _ _ _ _ _ => wmove_swap) k
  exact ⟨hf w q b,fun h => by simpa using hf w.swap q.swap b.swap h⟩

def flipX (n : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := ((n : ℤ)-1-p.1,p.2)

lemma flipX_involutive (n : ℕ) : Function.Involutive (flipX n) := by
  intro p; ext <;> simp [flipX]

lemma flipX_flipX (n : ℕ) (p : ℤ × ℤ) : flipX n (flipX n p) = p :=
  flipX_involutive n p

lemma flipX_inj {n : ℕ} {p q : ℤ × ℤ} : flipX n p = flipX n q ↔ p = q :=
  (flipX_involutive n).injective.eq_iff

lemma flipX_eq_iff {n : ℕ} {p q : ℤ × ℤ} : flipX n p = q ↔ p = flipX n q := by
  constructor
  · intro h; have := congrArg (flipX n) h; simpa only [flipX_flipX] using this
  · intro h; rw [h,flipX_flipX]

def flipXEquiv (n : ℕ) : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun := flipX n
  invFun := flipX n
  left_inv := flipX_involutive n
  right_inv := flipX_involutive n

lemma dirs_flipX {d : ℤ × ℤ} (hd : d ∈ dirs) : (-d.1,d.2) ∈ dirs := by
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma slide_flipX (n : ℕ) {blk : ℤ × ℤ → Prop} {q b : ℤ × ℤ}
    (h : Slide blk q b) : Slide (fun s => blk (flipX n s)) (flipX n q) (flipX n b) := by
  obtain ⟨d,hd,k,hk,he,hclear⟩ := h
  refine ⟨(-d.1,d.2),dirs_flipX hd,k,hk,?_,?_⟩
  · rw [he]; ext <;> dsimp [flipX] <;> ring
  · intro j hj hj'
    have heq : flipX n ((flipX n q).1 + (j : ℤ)*(-d.1),
        (flipX n q).2 + (j : ℤ)*d.2) =
        (q.1+(j : ℤ)*d.1,q.2+(j : ℤ)*d.2) := by
      ext <;> dsimp [flipX] <;> ring
    simpa only [heq] using hclear j hj hj'

lemma attacked_flipX {n : ℕ} {w q b : ℤ × ℤ} :
    Attacked w q b ↔ Attacked (flipX n w) (flipX n q) (flipX n b) := by
  have hf {w q b : ℤ × ℤ} (h : Attacked w q b) :
      Attacked (flipX n w) (flipX n q) (flipX n b) := by
    change Slide (fun s => s = w) q b at h
    change Slide (fun s => s = flipX n w) (flipX n q) (flipX n b)
    simpa only [flipX_eq_iff] using slide_flipX n h
  exact ⟨hf,fun h => by simpa only [flipX_flipX] using hf h⟩

lemma onboard_flipX {n : ℕ} {p : ℤ × ℤ} : OnBoard n p ↔ OnBoard n (flipX n p) := by
  dsimp [OnBoard,flipX]; omega

lemma kadj_flipX {n : ℕ} {p q : ℤ × ℤ} : KAdj p q ↔ KAdj (flipX n p) (flipX n q) := by
  simp only [KAdj, ne_eq, flipX_inj]
  apply and_congr_right
  intro _
  simp only [flipX, abs_le]
  omega

lemma bmove_flipX {n : ℕ} {w q b c : ℤ × ℤ} :
    BMove n w q b c ↔ BMove n (flipX n w) (flipX n q) (flipX n b) (flipX n c) := by
  simp only [BMove, ne_eq, ← onboard_flipX, ← kadj_flipX, flipX_inj, ← attacked_flipX]

lemma wmove_flipX {n : ℕ} {w q b w' q' : ℤ × ℤ} :
    WMove n w q b w' q' ↔
    WMove n (flipX n w) (flipX n q) (flipX n b) (flipX n w') (flipX n q') := by
  have hs {w q b q' : ℤ × ℤ} (h : Reach (fun s => s = w ∨ s = b) q q') :
      Reach (fun s => s = flipX n w ∨ s = flipX n b) (flipX n q) (flipX n q') := by
    change Slide (fun s => s = w ∨ s = b) q q' at h
    change Slide (fun s => s = flipX n w ∨ s = flipX n b) (flipX n q) (flipX n q')
    simpa only [flipX_eq_iff] using slide_flipX n h
  have hf {w q b w' q' : ℤ × ℤ} (h : WMove n w q b w' q') :
      WMove n (flipX n w) (flipX n q) (flipX n b) (flipX n w') (flipX n q') := by
    rcases h with ⟨hqq,hw,hk,h1,h2,h3⟩ | ⟨hww,hq,h1,h2,hr⟩
    · left
      exact ⟨congrArg (flipX n) hqq,onboard_flipX.mp hw,kadj_flipX.mp hk,
        (fun he => h1 (flipX_inj.mp he)),(fun he => h2 (flipX_inj.mp he)),
        (fun he => h3 (kadj_flipX.mpr he))⟩
    · right
      exact ⟨congrArg (flipX n) hww,onboard_flipX.mp hq,
        (fun he => h1 (flipX_inj.mp he)),(fun he => h2 (flipX_inj.mp he)),hs hr⟩
  exact ⟨hf,fun h => by simpa only [flipX_flipX] using hf h⟩

lemma win_flipX {n k : ℕ} {w q b : ℤ × ℤ} :
    Win n k w q b ↔ Win n k (flipX n w) (flipX n q) (flipX n b) := by
  have hf := win_transport (n := n) (flipXEquiv n)
    (fun _ _ _ => attacked_flipX) (fun _ _ _ _ => bmove_flipX)
    (fun _ _ _ _ _ => wmove_flipX) k
  constructor
  · exact hf w q b
  · intro h
    have hh := hf (flipX n w) (flipX n q) (flipX n b) h
    change Win n k (flipX n (flipX n w)) (flipX n (flipX n q)) (flipX n (flipX n b)) at hh
    simpa only [flipX_flipX] using hh

def axisRadius (n : ℕ) (x : ℤ) : ℤ :=
  max 0 (max (((n-1)/2 : ℕ) - x) (x - (n/2 : ℕ)))

def axisStep (n : ℕ) (x : ℤ) : ℤ :=
  if x < ((n-1)/2 : ℕ) then x+1 else if (n/2 : ℕ) < x then x-1 else x

def centralRadius (n : ℕ) (w : ℤ × ℤ) : ℤ := max (axisRadius n w.1) (axisRadius n w.2)

def centralStep (n : ℕ) (w : ℤ × ℤ) : ℤ × ℤ := (axisStep n w.1,axisStep n w.2)

lemma axisStep_distance (n : ℕ) (x : ℤ) : |axisStep n x-x| ≤ 1 := by
  unfold axisStep
  split_ifs <;> simp

lemma axisStep_onboard {n : ℕ} {x : ℤ} (hx0 : 0 ≤ x) (hxn : x < n) :
    0 ≤ axisStep n x ∧ axisStep n x < n := by
  unfold axisStep
  split_ifs <;> omega

lemma axisRadius_step {n : ℕ} {x : ℤ} (hn : 0 < n) :
    axisRadius n (axisStep n x) = max 0 (axisRadius n x - 1) := by
  unfold axisRadius axisStep
  split_ifs <;> omega

lemma centralRadius_nonneg (n : ℕ) (w : ℤ × ℤ) : 0 ≤ centralRadius n w := by
  unfold centralRadius axisRadius; omega

lemma centralStep_radius {n : ℕ} {w : ℤ × ℤ} (hn : 0 < n)
    (hr : 0 < centralRadius n w) : centralRadius n (centralStep n w) = centralRadius n w - 1 := by
  simp only [centralRadius, centralStep, axisRadius_step hn] at *
  have h1 : 0 ≤ axisRadius n w.1 := by unfold axisRadius; omega
  have h2 : 0 ≤ axisRadius n w.2 := by unfold axisRadius; omega
  omega

lemma centralStep_legal {n : ℕ} {w q b : ℤ × ℤ} (hn : 0 < n)
    (hw : OnBoard n w) (hr : 0 < centralRadius n w)
    (hfar : 3 ≤ |w.1-b.1| ∨ 3 ≤ |w.2-b.2|)
    (hq : centralStep n w ≠ q) : WMove n w q b (centralStep n w) q := by
  have hstep := centralStep_radius hn hr
  have hne : w ≠ centralStep n w := by
    intro he
    rw [← he] at hstep
    omega
  have hx := axisStep_distance n w.1
  have hy := axisStep_distance n w.2
  simp only [abs_le] at hx hy
  have hf : w.1-b.1 ≤ -3 ∨ 3 ≤ w.1-b.1 ∨ w.2-b.2 ≤ -3 ∨ 3 ≤ w.2-b.2 := by
    rcases hfar with h | h <;> rw [le_abs] at h <;> omega
  refine Or.inl ⟨rfl, ?_, ?_, hq, ?_, ?_⟩
  · exact ⟨(axisStep_onboard hw.1 hw.2.1).1, (axisStep_onboard hw.1 hw.2.1).2,
      axisStep_onboard hw.2.2.1 hw.2.2.2⟩
  · refine ⟨hne, ?_, ?_⟩ <;> simp only [centralStep, abs_le] <;> omega
  · simp only [centralStep, ne_eq, Prod.ext_iff]; omega
  · simp only [KAdj, centralStep, abs_le]; omega

lemma centralRadius_le {n : ℕ} {w : ℤ × ℤ} (hw : OnBoard n w) :
    centralRadius n w ≤ ((n-1)/2 : ℕ) := by
  dsimp [centralRadius, axisRadius, OnBoard] at *
  omega

lemma extremal_start {n : ℕ} (hn : 8 < n) :
    Start n (0,0) (1,0) (((n+1)/2 : ℕ), ((n+1)/2 : ℕ)) := by
  have hc : 4 < (n+1)/2 := by omega
  have hc' : (n+1)/2 < n := by omega
  refine ⟨?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_⟩
  · dsimp [OnBoard]; omega
  · dsimp [OnBoard]; omega
  · dsimp [OnBoard]; omega
  · simp only [ne_eq, Prod.mk.injEq]; omega
  · simp only [ne_eq, Prod.mk.injEq]; omega
  · simp only [KAdj, abs_le]; omega
  · intro ha
    have h := attacked_aligned ha
    simp only [Aligned] at h
    omega

lemma formula_of_central_bound
    (upper : ∀ n : ℕ, 8 < n → ∀ w q b, Start n w q b →
      Win n (n-2 + (centralRadius n w).toNat) w q b)
    (lower : ∀ n : ℕ, 8 < n → ∀ k : ℕ, k < n-2+(n-1)/2 →
      ¬ Win n k (0,0) (1,0) (((n+1)/2 : ℕ), ((n+1)/2 : ℕ))) :
    ∀ n : ℕ, 8 < n → (a n : ℤ) = 2*n-3-((n/2 : ℕ) : ℤ) := by
  classical
  intro n hn
  have upper_a : a n ≤ n-2+(n-1)/2 := by
    obtain ⟨w,q,b,hs,hmin⟩ := a_attained (by omega : 3 ≤ n)
    have hrad := centralRadius_le hs.1
    have hrad0 := centralRadius_nonneg n w
    have hbudget := hmin.2 (upper n hn w q b hs)
    omega
  let c : ℤ × ℤ := (((n+1)/2 : ℕ), ((n+1)/2 : ℕ))
  have hs : Start n (0,0) (1,0) c := extremal_start hn
  have hex : ∃ k, Win n k (0,0) (1,0) c := ⟨_,upper n hn _ _ _ hs⟩
  have hleast : IsLeast {j | Win n j (0,0) (1,0) c} (Nat.find hex) :=
    ⟨Nat.find_spec hex,fun _ h => Nat.find_min' hex h⟩
  have hle : Nat.find hex ≤ a n := le_csSup (lengths_bddAbove n) ⟨_,_,_,hs,hleast⟩
  have hlo : n-2+(n-1)/2 ≤ Nat.find hex := by
    by_contra h
    exact lower n hn _ (by omega) (Nat.find_spec hex)
  omega

lemma adjacent_queen_attacks {w q b : ℤ × ℤ} (h : KAdj q b) : Attacked w q b := by
  obtain ⟨hne,hx,hy⟩ := h
  simp only [abs_le] at hx hy
  have hcoord : q.1 ≠ b.1 ∨ q.2 ≠ b.2 := by
    simp only [ne_eq, Prod.ext_iff] at hne
    tauto
  refine ⟨(b.1-q.1,b.2-q.2),?_,1,le_rfl,?_,?_⟩
  · simp only [dirs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    omega
  · ext <;> dsimp <;> ring
  · intro j hj hj'; omega

lemma quiet_no_queen_capture {n : ℕ} {w w' q b : ℤ × ℤ}
    (hq : ¬ Attacked w q b) : ¬ BMove n w' q b q := by
  intro hm
  exact hq (adjacent_queen_attacks (kadj_comm.mp hm.2.1))

lemma centering_stalemate_example :
    Start 9 (0,3) (1,8) (0,6) ∧
    centralStep 9 (0,3) = (1,4) ∧
    WMove 9 (0,3) (1,8) (0,6) (1,4) (1,8) ∧
    ¬ Attacked (1,4) (1,8) (0,6) ∧
    ¬ ∃ c, BMove 9 (1,4) (1,8) (0,6) c := by
  have hq (w : ℤ × ℤ) : ¬ Attacked w (1,8) (0,6) := by
    intro h
    have h' := attacked_aligned h
    norm_num [Aligned] at h'
  refine ⟨?_, ?_, ?_, hq _, ?_⟩
  · refine ⟨by norm_num [OnBoard],by norm_num [OnBoard],by norm_num [OnBoard],
      by decide,by decide,by decide,?_,hq _⟩
    norm_num [KAdj]
  · norm_num [centralStep,axisStep]
  · left; norm_num [OnBoard,KAdj]
  · rintro ⟨c,hc⟩
    rcases hc with ⟨hb,ha,hne,hnadj,hqa⟩
    have hc : c = (1,6) ∨ c = (0,7) ∨ c = (1,7) := by
      simp only [OnBoard,KAdj,abs_le,ne_eq,Prod.ext_iff] at hb ha hnadj
      simp only [Prod.ext_iff]
      omega
    rcases hc with rfl | rfl | rfl
    · rcases hqa with h | h
      · norm_num at h
      · apply h
        refine ⟨(0,-1),by simp [dirs],2,by omega,by norm_num,?_⟩
        intro j hj hj'
        have : j = 1 := by omega
        subst j
        norm_num
    · rcases hqa with h | h
      · norm_num at h
      · apply h
        refine ⟨(-1,-1),by simp [dirs],1,le_rfl,by norm_num,?_⟩
        intro j hj hj'; omega
    · rcases hqa with h | h
      · norm_num at h
      · apply h
        refine ⟨(0,-1),by simp [dirs],1,le_rfl,by norm_num,?_⟩
        intro j hj hj'; omega

lemma slide_free_row {blk : ℤ × ℤ → Prop} {qx qy bx : ℤ}
    (hne : bx ≠ qx) (hfree : ∀ t : ℤ, ¬ blk (t,qy)) : Slide blk (qx,qy) (bx,qy) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨(-1,0),by simp [dirs],(qx-bx).toNat,by omega,?_,?_⟩
    · apply Prod.ext <;> dsimp <;> omega
    · intro j hj hj'
      simpa [sub_eq_add_neg] using hfree (qx-(j : ℤ))
  · refine ⟨(1,0),by simp [dirs],(bx-qx).toNat,by omega,?_,?_⟩
    · apply Prod.ext <;> dsimp <;> omega
    · intro j hj hj'
      simpa using hfree (qx+(j : ℤ))

lemma slide_free_col {blk : ℤ × ℤ → Prop} {qx qy by' : ℤ}
    (hne : by' ≠ qy) (hfree : ∀ t : ℤ, ¬ blk (qx,t)) : Slide blk (qx,qy) (qx,by') := by
  have h : Slide (fun s : ℤ × ℤ => blk s.swap) (qy,qx) (by',qx) :=
    slide_free_row hne (fun t => hfree t)
  exact slide_swap h

lemma quiet_clear_axis {n : ℕ} {w q b : ℤ × ℤ} (hs : Start n w q b) :
    (w.2 ≠ q.2 ∧ b.2 ≠ q.2) ∨ (w.1 ≠ q.1 ∧ b.1 ≠ q.1) := by
  by_cases hwy : w.2 = q.2
  · have hwx : w.1 ≠ q.1 := by
      intro hx
      exact hs.2.2.2.1 (Prod.ext hx hwy)
    refine Or.inr ⟨hwx,?_⟩
    intro hbx
    apply hs.2.2.2.2.2.2.2
    have hby : b.2 ≠ q.2 := by
      intro hy
      exact hs.2.2.2.2.1 (Prod.ext hbx hy).symm
    have h := slide_free_col (blk := fun s => s = w) (qx := q.1) hby
      (fun t ht => hwx (congrArg Prod.fst ht).symm)
    change Slide (fun s => s = w) q b
    have he : b = (q.1,b.2) := Prod.ext hbx rfl
    rw [he]
    exact h
  · refine Or.inl ⟨hwy,?_⟩
    intro hby
    apply hs.2.2.2.2.2.2.2
    have hbx : b.1 ≠ q.1 := by
      intro hx
      exact hs.2.2.2.2.1 (Prod.ext hx hby).symm
    have h := slide_free_row (blk := fun s => s = w) (qy := q.2) hbx
      (fun t ht => hwy (congrArg Prod.snd ht).symm)
    change Slide (fun s => s = w) q b
    have he : b = (b.1,q.2) := Prod.ext rfl hby
    rw [he]
    exact h

lemma park_queen_on_edge {n : ℕ} {w q b : ℤ × ℤ}
    (hn : 4 ≤ n) (hs : Start n w q b)
    (hqx : 0 < q.1) (hqxn : q.1+1 < n)
    (hqy : 0 < q.2) (hqyn : q.2+1 < n) :
    ∃ q', WMove n w q b w q' ∧
      (q'.1 = 0 ∨ q'.1 = (n : ℤ)-1 ∨ q'.2 = 0 ∨ q'.2 = (n : ℤ)-1) ∧
      ¬ KAdj q' b := by
  have hb := hs.2.2.1
  have hq := hs.2.1
  rcases quiet_clear_axis hs with ⟨hwy,hby⟩ | ⟨hwx,hbx⟩
  · let z : ℤ := if b.1 < (n/2 : ℕ) then (n : ℤ)-1 else 0
    have hz : z = 0 ∨ z = (n : ℤ)-1 := by unfold z; split_ifs <;> tauto
    have hzfar : 2 ≤ |z-b.1| := by
      unfold z; split_ifs <;> simp only [le_abs] <;> omega
    simp only [le_abs] at hzfar
    have hzne : z ≠ q.1 := by omega
    refine ⟨(z,q.2),Or.inr ?_,?_,?_⟩
    · refine ⟨rfl,?_,?_,?_,?_⟩
      · dsimp [OnBoard] at hq ⊢; omega
      · simp only [ne_eq,Prod.ext_iff]; omega
      · simp only [ne_eq,Prod.ext_iff]; omega
      · have h := slide_free_row (blk := fun s => s = w ∨ s = b) (qy := q.2) hzne (by
          intro t ht
          rcases ht with ht | ht
          · exact hwy (congrArg Prod.snd ht).symm
          · exact hby (congrArg Prod.snd ht).symm)
        exact h
    · dsimp; tauto
    · simp only [KAdj,abs_le]; omega
  · let z : ℤ := if b.2 < (n/2 : ℕ) then (n : ℤ)-1 else 0
    have hz : z = 0 ∨ z = (n : ℤ)-1 := by unfold z; split_ifs <;> tauto
    have hzfar : 2 ≤ |z-b.2| := by
      unfold z; split_ifs <;> simp only [le_abs] <;> omega
    simp only [le_abs] at hzfar
    have hzne : z ≠ q.2 := by omega
    refine ⟨(q.1,z),Or.inr ?_,?_,?_⟩
    · refine ⟨rfl,?_,?_,?_,?_⟩
      · dsimp [OnBoard] at hq ⊢; omega
      · simp only [ne_eq,Prod.ext_iff]; omega
      · simp only [ne_eq,Prod.ext_iff]; omega
      · have h := slide_free_col (blk := fun s => s = w ∨ s = b) (qx := q.1) hzne (by
          intro t ht
          rcases ht with ht | ht
          · exact hwx (congrArg Prod.fst ht).symm
          · exact hbx (congrArg Prod.fst ht).symm)
        exact h
    · dsimp; tauto
    · simp only [KAdj,abs_le]; omega


lemma win_succ {n k : ℕ} {w q b : ℤ × ℤ} (h : Win n k w q b) :
    Win n (k+1) w q b := by
  induction k generalizing w q b with
  | zero => exact h.elim
  | succ k ih =>
    obtain ⟨w',q',hm,hl,hr⟩ := h
    exact ⟨w',q',hm,hl,fun c hc => ⟨(hr c hc).1, ih (hr c hc).2⟩⟩

lemma win_mono {n k l : ℕ} {w q b : ℤ × ℤ} (hkl : k ≤ l)
    (h : Win n k w q b) : Win n l w q b := by
  induction hkl with
  | refl => exact h
  | step hkl ih => exact win_succ ih

lemma reply_start {n : ℕ} {w q b w' q' c : ℤ × ℤ}
    (hs : Start n w q b) (hm : WMove n w q b w' q')
    (hc : BMove n w' q' b c) (hne : c ≠ q') : Start n w' q' c := by
  have hquiet : ¬ Attacked w' q' c := hc.2.2.2.2.resolve_left hne
  have hsep : ¬ KAdj w' c := fun h => hc.2.2.2.1 (kadj_comm.mp h)
  rcases hm with ⟨rfl,hw',_,hwq,_,_⟩ | ⟨rfl,hq',hqw,_,_⟩
  · exact ⟨hw',hs.2.1,hc.1,hwq,Ne.symm hne,Ne.symm hc.2.2.1,hsep,hquiet⟩
  · exact ⟨hs.1,hq',hc.1,Ne.symm hqw,Ne.symm hne,Ne.symm hc.2.2.1,hsep,hquiet⟩

lemma least_budget_reply {n k : ℕ} {w q b : ℤ × ℤ}
    (hs : Start n w q b) (hk : IsLeast {j | Win n j w q b} (k+2)) :
    ∃ w' q' c, Start n w' q' c ∧ IsLeast {j | Win n j w' q' c} (k+1) := by
  classical
  obtain ⟨w',q',hm,hl,hr⟩ := hk.1
  have hex : ∃ c, BMove n w' q' b c ∧ ¬ Win n k w' q' c := by
    by_contra h
    push Not at h
    have hw : Win n (k+1) w q b :=
      ⟨w',q',hm,hl,fun c hc => ⟨(hr c hc).1,h c hc⟩⟩
    have : k+2 ≤ k+1 := hk.2 (show k+1 ∈ {j | Win n j w q b} from hw)
    omega
  obtain ⟨c,hc,hnot⟩ := hex
  refine ⟨w',q',c,reply_start hs hm hc (hr c hc).1,(hr c hc).2,?_⟩
  intro j hj
  by_contra hjk
  apply hnot
  exact win_mono (by omega) hj

lemma shorter_least_budget {n k j : ℕ} {w q b : ℤ × ℤ}
    (hs : Start n w q b) (hk : IsLeast {l | Win n l w q b} k)
    (hj : 1 ≤ j) (hjk : j ≤ k) :
    ∃ w' q' b', Start n w' q' b' ∧ IsLeast {l | Win n l w' q' b'} j := by
  induction k using Nat.twoStepInduction generalizing w q b with
  | zero => omega
  | one =>
    have : j = 1 := by omega
    subst j
    exact ⟨w,q,b,hs,hk⟩
  | more k ih1 ih2 =>
    by_cases heq : j = k+2
    · subst j; exact ⟨w,q,b,hs,hk⟩
    · obtain ⟨w',q',b',hs',hk'⟩ := least_budget_reply hs hk
      exact ih2 hs' hk' (by omega)


def boardCode {n : ℕ} (s : {s : ℤ × ℤ // OnBoard n s}) : Fin n × Fin n :=
  (⟨s.val.1.toNat,by have h := s.property; dsimp [OnBoard] at h; omega⟩,
   ⟨s.val.2.toNat,by have h := s.property; dsimp [OnBoard] at h; omega⟩)

lemma boardCode_injective (n : ℕ) : Function.Injective (@boardCode n) := by
  intro s t h
  have hx := congrArg (fun p : Fin n × Fin n => p.1.val) h
  have hy := congrArg (fun p : Fin n × Fin n => p.2.val) h
  have hs := s.property
  have ht := t.property
  dsimp [boardCode,OnBoard] at hx hy hs ht
  apply Subtype.ext
  apply Prod.ext <;> omega

lemma least_budget_le_positions {n k : ℕ} {w q b : ℤ × ℤ}
    (hs : Start n w q b) (hk : IsLeast {j | Win n j w q b} k) : k ≤ n^6 := by
  classical
  have hex (j : Fin k) : ∃ w' q' b', Start n w' q' b' ∧
      IsLeast {l | Win n l w' q' b'} (j.val+1) :=
    shorter_least_budget hs hk (by omega) (by omega)
  choose W Q B Hs Hk using hex
  let f (j : Fin k) : (Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n) :=
    (boardCode ⟨W j,(Hs j).1⟩,boardCode ⟨Q j,(Hs j).2.1⟩,
      boardCode ⟨B j,(Hs j).2.2.1⟩)
  have hf : Function.Injective f := by
    intro i j hij
    have hw := congrArg Subtype.val
      (boardCode_injective n (congrArg Prod.fst hij))
    have hq := congrArg Subtype.val
      (boardCode_injective n (congrArg (fun p => p.2.1) hij))
    have hb := congrArg Subtype.val
      (boardCode_injective n (congrArg (fun p => p.2.2) hij))
    dsimp at hw hq hb
    have hh := Hk i
    rw [hw,hq,hb] at hh
    have heq := hh.unique (Hk j)
    apply Fin.ext
    omega
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin,Fintype.card_prod] at hc
  convert hc using 1 <;> ring

lemma a_le_positions {n : ℕ} (hn : 3 ≤ n) : a n ≤ n^6 := by
  obtain ⟨w,q,b,hs,hk⟩ := a_attained hn
  exact least_budget_le_positions hs hk


lemma no_reply_covers_neighbor {n : ℕ} {w q b c : ℤ × ℤ}
    (hnomove : ¬ ∃ c, BMove n w q b c) (hc : OnBoard n c) (hadj : KAdj b c) :
    c = w ∨ KAdj c w ∨ (c ≠ q ∧ Attacked w q c) := by
  by_cases hcw : c = w
  · exact Or.inl hcw
  by_cases hkw : KAdj c w
  · exact Or.inr (Or.inl hkw)
  right; right
  constructor
  · intro hq
    exact hnomove ⟨c,hc,hadj,hcw,hkw,Or.inl hq⟩
  · by_contra hq
    exact hnomove ⟨c,hc,hadj,hcw,hkw,Or.inr hq⟩

set_option maxHeartbeats 1000000 in
lemma left_edge_mate_shape {n : ℕ} {w q : ℤ × ℤ} {t : ℤ}
    (ht : 1 ≤ t) (htn : t+1 < n) (hw : OnBoard n w) (hq : OnBoard n q)
    (hsep : ¬ KAdj w (0,t)) (hwb : w ≠ (0,t))
    (hqb : q ≠ (0,t)) (hcheck : Attacked w q (0,t))
    (hnomove : ¬ ∃ c, BMove n w q (0,t) c) :
    w.1 = 2 ∧
    ((q = (1,t) ∧ |w.2-t| ≤ 1) ∨
     (q.1 = 0 ∧ 2 ≤ |q.2-t| ∧
       (w.2 = t ∨ (w.2 = t-1 ∧ q.2 = t+2) ∨ (w.2 = t+1 ∧ q.2 = t-2)))) := by
  have hn : 2 ≤ n := by omega
  have hb : OnBoard n (0,t) := by dsimp [OnBoard]; omega
  have hnear := mate_requires_near_king hn hb hqb hcheck hnomove
  have halign := attacked_aligned hcheck
  have covers (c : ℤ × ℤ) (hc : OnBoard n c) (ha : KAdj (0,t) c) :
      c = w ∨ KAdj c w ∨ (c ≠ q ∧ Aligned q c) := by
    rcases no_reply_covers_neighbor hnomove hc ha with h | h | ⟨h1,h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h1,attacked_aligned h2⟩)
  have h1 := covers (0,t-1) (by dsimp [OnBoard]; omega) (by simp [KAdj] <;> omega)
  have h2 := covers (0,t+1) (by dsimp [OnBoard]; omega) (by simp [KAdj] <;> omega)
  have h3 := covers (1,t-1) (by dsimp [OnBoard]; omega) (by simp [KAdj] <;> omega)
  have h4 := covers (1,t) (by dsimp [OnBoard]; omega) (by simp [KAdj] <;> omega)
  have h5 := covers (1,t+1) (by dsimp [OnBoard]; omega) (by simp [KAdj] <;> omega)
  simp only [OnBoard,KAdj,Aligned,abs_le,ne_eq,Prod.ext_iff] at hw hq hsep hwb hqb hnear halign h1 h2 h3 h4 h5
  simp only [Prod.ext_iff,abs_le,le_abs]
  dsimp at *
  rcases w with ⟨wx,wy⟩
  rcases q with ⟨qx,qy⟩
  dsimp at *
  have hx : wx = 0 ∨ wx = 1 ∨ wx = 2 := by omega
  have hy : wy = t-2 ∨ wy = t-1 ∨ wy = t ∨ wy = t+1 ∨ wy = t+2 := by omega
  rcases hx with hx | hx | hx <;> subst wx <;>
    rcases hy with hy | hy | hy | hy | hy <;> subst wy <;>
    norm_num at * <;>
    rcases halign with halign | halign | halign | halign <;> omega


lemma kadj_cases {b c : ℤ × ℤ} (h : KAdj b c) :
    c = (b.1+1,b.2) ∨ c = (b.1-1,b.2) ∨ c = (b.1,b.2+1) ∨ c = (b.1,b.2-1) ∨
    c = (b.1+1,b.2+1) ∨ c = (b.1+1,b.2-1) ∨
    c = (b.1-1,b.2+1) ∨ c = (b.1-1,b.2-1) := by
  simp only [KAdj,abs_le,ne_eq,Prod.ext_iff] at h
  simp only [Prod.ext_iff]
  omega


def CentralException (n : ℕ) (w q b : ℤ × ℤ) : Prop :=
  centralRadius n w = 0 ∨ (|w.1-b.1| ≤ 2 ∧ |w.2-b.2| ≤ 2) ∨
  (b.1 = 0 ∨ b.1 = (n : ℤ)-1 ∨ b.2 = 0 ∨ b.2 = (n : ℤ)-1) ∨
  q = centralStep n w

lemma upper_of_central_exceptions {n : ℕ} (hn : 8 < n)
    (base : ∀ w q b, Start n w q b → CentralException n w q b →
      Win n (n-2+(centralRadius n w).toNat) w q b) :
    ∀ w q b, Start n w q b → Win n (n-2+(centralRadius n w).toNat) w q b := by
  have H (r : ℕ) : ∀ w q b, (centralRadius n w).toNat = r → Start n w q b →
      Win n (n-2+r) w q b := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro w q b hr hs
      by_cases he : CentralException n w q b
      · simpa only [hr] using base w q b hs he
      have hrad := centralRadius_nonneg n w
      have hpos : 0 < centralRadius n w := by
        have hne : centralRadius n w ≠ 0 := fun h => he (Or.inl h)
        omega
      have hfar : 3 ≤ |w.1-b.1| ∨ 3 ≤ |w.2-b.2| := by
        by_contra h
        apply he
        exact Or.inr (Or.inl (by omega))
      have hqne : centralStep n w ≠ q := fun h =>
        he (Or.inr (Or.inr (Or.inr h.symm)))
      have hedge : ¬ (b.1 = 0 ∨ b.1 = (n : ℤ)-1 ∨ b.2 = 0 ∨ b.2 = (n : ℤ)-1) :=
        fun h => he (Or.inr (Or.inr (Or.inl h)))
      have hs0 := hs
      rcases hs0 with ⟨hw,hq,hb,hwq,hqb,hwb,hkb,hquiet⟩
      have hm := centralStep_legal (by omega : 0 < n) hw hpos hfar hqne
      obtain ⟨hwb',hkb',hqb'⟩ := white_preserves_separation hwb hkb hqb hm
      have hl : ∃ c, BMove n (centralStep n w) q b c := by
        apply interior_has_reply (hwb := hwb') (hkb := hkb') (hqb := hqb') <;>
          dsimp [OnBoard] at hb <;> omega
      have hstep := centralStep_radius (by omega : 0 < n) hpos
      have hstep0 := centralRadius_nonneg n (centralStep n w)
      have hbgt : n-2+r = (n-2+(centralRadius n (centralStep n w)).toNat)+1 := by omega
      rw [hbgt]
      refine ⟨centralStep n w,q,hm,Or.inr hl,?_⟩
      intro c hc
      have hcq : c ≠ q := by
        intro h
        subst c
        exact quiet_no_queen_capture hquiet hc
      refine ⟨hcq,?_⟩
      exact ih _ (by omega) _ _ _ rfl (reply_start hs hm hc hcq)
  intro w q b hs
  exact H _ w q b rfl hs


lemma left_edge_mate_of_shape {n : ℕ} {w q : ℤ × ℤ} {t : ℤ}
    (shape : w.1 = 2 ∧
    ((q = (1,t) ∧ |w.2-t| ≤ 1) ∨
     (q.1 = 0 ∧ 2 ≤ |q.2-t| ∧
       (w.2 = t ∨ (w.2 = t-1 ∧ q.2 = t+2) ∨ (w.2 = t+1 ∧ q.2 = t-2))))) :
    Attacked w q (0,t) ∧ ¬ ∃ c, BMove n w q (0,t) c := by
  obtain ⟨hwx,hshape⟩ := shape
  have coords {c : ℤ × ℤ} (hc : BMove n w q (0,t) c) :
      0 ≤ c.1 ∧ c.1 ≤ 1 ∧ t-1 ≤ c.2 ∧ c.2 ≤ t+1 := by
    have hb := hc.1
    have ha := hc.2.1
    simp only [OnBoard,KAdj,abs_le] at hb ha
    dsimp at ha
    omega
  rcases hshape with ⟨rfl,hwy⟩ | ⟨hqx,hqy,hwy⟩
  · have hguard : KAdj (1,t) w := by
      simp only [KAdj,ne_eq,Prod.ext_iff,abs_le] at *
      omega
    refine ⟨adjacent_queen_attacks (by simp [KAdj]),?_⟩
    rintro ⟨c,hc⟩
    have hcoord := coords hc
    have hcq : c ≠ (1,t) := by
      intro he
      subst c
      exact hc.2.2.2.1 hguard
    apply (hc.2.2.2.2.resolve_left hcq)
    apply adjacent_queen_attacks
    refine ⟨Ne.symm hcq,?_,?_⟩ <;> simp only [abs_le] <;> omega
  · have column (y : ℤ) (hy : y ≠ q.2) : Attacked w q (0,y) := by
      have h := slide_free_col (blk := fun s => s = w) (qx := 0) hy (by
        intro v he
        have hx := congrArg Prod.fst he
        dsimp at hx
        omega)
      have hq : q = (0,q.2) := Prod.ext hqx rfl
      rw [hq]
      exact h
    have hty : t ≠ q.2 := by
      intro he
      rw [← he] at hqy
      norm_num at hqy
    refine ⟨column t hty,?_⟩
    rintro ⟨c,hc⟩
    have hcoord := coords hc
    have hcq : c ≠ q := by
      intro he
      subst c
      rcases (le_abs.mp hqy) with h | h <;> omega
    apply (hc.2.2.2.2.resolve_left hcq)
    by_cases hx : c.1 = 0
    · have hcy : c.2 ≠ q.2 := by
        rcases (le_abs.mp hqy) with h | h <;> omega
      have he : c = (0,c.2) := Prod.ext hx rfl
      rw [he]
      exact column c.2 hcy
    · have hnadj := hc.2.2.2.1
      apply adjacent_queen_attacks
      simp only [KAdj,abs_le,ne_eq,Prod.ext_iff] at hnadj ⊢
      rcases hwy with hwy | ⟨hwy,hqy'⟩ | ⟨hwy,hqy'⟩ <;> omega


def kingDistance (w b : ℤ × ℤ) : ℤ := max |w.1-b.1| |w.2-b.2|

def edgeMargin (n : ℕ) (b : ℤ × ℤ) : ℤ :=
  min (min b.1 b.2) (min ((n : ℤ)-1-b.1) ((n : ℤ)-1-b.2))

lemma edgeMargin_nonneg {n : ℕ} {b : ℤ × ℤ} (hb : OnBoard n b) :
    0 ≤ edgeMargin n b := by
  dsimp [OnBoard,edgeMargin] at *
  omega

lemma edgeMargin_le_half {n : ℕ} {b : ℤ × ℤ} (hb : OnBoard n b) :
    edgeMargin n b ≤ ((n-1)/2 : ℕ) := by
  dsimp [OnBoard,edgeMargin] at *
  omega

lemma kingDistance_add_edgeMargin_le {n : ℕ} {w b : ℤ × ℤ}
    (hw : OnBoard n w) (hb : OnBoard n b) :
    kingDistance w b + edgeMargin n b ≤ (n : ℤ)-1 := by
  have hx : |w.1-b.1| ≤ (n : ℤ)-1-edgeMargin n b := by
    rw [abs_le]
    dsimp [OnBoard,edgeMargin] at *
    omega
  have hy : |w.2-b.2| ≤ (n : ℤ)-1-edgeMargin n b := by
    rw [abs_le]
    dsimp [OnBoard,edgeMargin] at *
    omega
  dsimp [kingDistance]
  omega

lemma distance_margin_cap {n : ℕ} {w b : ℤ × ℤ}
    (hw : OnBoard n w) (hb : OnBoard n b) :
    kingDistance w b + 2*edgeMargin n b ≤ (n : ℤ)-1+((n-1)/2 : ℕ) := by
  have hc := kingDistance_add_edgeMargin_le hw hb
  have he := edgeMargin_le_half hb
  omega


set_option maxHeartbeats 1000000 in
lemma corner_mate_shape {n : ℕ} {w q : ℤ × ℤ} (hn : 2 ≤ n)
    (hw : OnBoard n w) (hq : OnBoard n q)
    (hsep : ¬ KAdj w (0,0)) (hwb : w ≠ (0,0)) (hqb : q ≠ (0,0))
    (hcheck : Attacked w q (0,0)) (hnomove : ¬ ∃ c, BMove n w q (0,0) c) :
    q = (1,1) ∨
    (q = (0,1) ∧ w.2 = 2 ∧ w.1 ≤ 1) ∨
    (q.1 = 0 ∧ 2 ≤ q.2 ∧ w.1 = 2 ∧ w.2 ≤ 1) ∨
    (q = (1,0) ∧ w.1 = 2 ∧ w.2 ≤ 1) ∨
    (q.2 = 0 ∧ 2 ≤ q.1 ∧ w.2 = 2 ∧ w.1 ≤ 1) := by
  have hb : OnBoard n (0,0) := by dsimp [OnBoard]; omega
  have hnear := mate_requires_near_king hn hb hqb hcheck hnomove
  have halign := attacked_aligned hcheck
  have covers (c : ℤ × ℤ) (hc : OnBoard n c) (ha : KAdj (0,0) c) :
      c = w ∨ KAdj c w ∨ (c ≠ q ∧ Aligned q c) := by
    rcases no_reply_covers_neighbor hnomove hc ha with h | h | ⟨h1,h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h1,attacked_aligned h2⟩)
  have h1 := covers (0,1) (by dsimp [OnBoard]; omega) (by norm_num [KAdj])
  have h2 := covers (1,0) (by dsimp [OnBoard]; omega) (by norm_num [KAdj])
  have h3 := covers (1,1) (by dsimp [OnBoard]; omega) (by norm_num [KAdj])
  simp only [OnBoard,KAdj,Aligned,abs_le,ne_eq,Prod.ext_iff] at hw hq hsep hwb hqb hnear halign h1 h2 h3
  simp only [Prod.ext_iff]
  rcases w with ⟨wx,wy⟩
  rcases q with ⟨qx,qy⟩
  dsimp at *
  have hx : wx = 0 ∨ wx = 1 ∨ wx = 2 := by omega
  have hy : wy = 0 ∨ wy = 1 ∨ wy = 2 := by omega
  rcases hx with hx | hx | hx <;> subst wx <;>
    rcases hy with hy | hy | hy <;> subst wy <;>
    norm_num at * <;>
    rcases halign with halign | halign | halign | halign <;> omega


lemma king_corner_cannot_mate {n : ℕ} {q b : ℤ × ℤ} (hn : 4 ≤ n)
    (hq : OnBoard n q) (hb : OnBoard n b) (hwb : (0,0) ≠ b)
    (hsep : ¬ KAdj (0,0) b) (hqb : q ≠ b) (hcheck : Attacked (0,0) q b) :
    ∃ c, BMove n (0,0) q b c := by
  by_contra hno
  have hnear := mate_requires_near_king (by omega : 2 ≤ n) hb hqb hcheck hno
  have hedge := no_reply_on_edge hb hwb hsep hqb hno
  have hw : OnBoard n (0,0) := by dsimp [OnBoard]; omega
  rcases b with ⟨bx,by'⟩
  have hb0 : bx = 0 ∨ by' = 0 := by
    simp only [OnBoard] at hb
    simp only [abs_le] at hnear
    dsimp at hb hnear hedge
    omega
  rcases hb0 with hx | hy
  · subst bx
    have ht : 1 ≤ by' := by
      have hne : by' ≠ 0 := by
        intro he
        subst by'
        exact hwb rfl
      dsimp [OnBoard] at hb
      omega
    have htn : by'+1 < n := by
      simp only [abs_le] at hnear
      dsimp at hnear
      omega
    have h := left_edge_mate_shape ht htn hw hq hsep hwb hqb hcheck hno
    norm_num at h
  · subst by'
    have ht : 1 ≤ bx := by
      have hne : bx ≠ 0 := by
        intro he
        subst bx
        exact hwb rfl
      dsimp [OnBoard] at hb
      omega
    have htn : bx+1 < n := by
      simp only [abs_le] at hnear
      dsimp at hnear
      omega
    have hq' : OnBoard n q.swap := onboard_swap.mp hq
    have hsep' : ¬ KAdj (0,0) (0,bx) := fun h => hsep (kadj_swap.mpr h)
    have hwb' : ((0,0) : ℤ × ℤ) ≠ (0,bx) := by simp only [ne_eq,Prod.mk.injEq]; omega
    have hqb' : q.swap ≠ (0,bx) := by
      intro h
      apply hqb
      have hh := congrArg Prod.swap h
      simpa using hh
    have hcheck' : Attacked (0,0) q.swap (0,bx) := attacked_swap.mp hcheck
    have hno' : ¬ ∃ c, BMove n (0,0) q.swap (0,bx) c := by
      rintro ⟨c,hc⟩
      apply hno
      refine ⟨c.swap,?_⟩
      have hh := bmove_swap.mp hc
      simpa using hh
    have h := left_edge_mate_shape ht htn hw hq' hsep' hwb' hqb' hcheck' hno'
    norm_num at h


-- Finite strategy certificate refuting the auxiliary d+2e-4 lower bound.
local instance (n : ℕ) (s : ℤ × ℤ) : Decidable (OnBoard n s) :=
  inferInstanceAs (Decidable (0 ≤ s.1 ∧ s.1 < n ∧ 0 ≤ s.2 ∧ s.2 < n))
local instance (a b : ℤ × ℤ) : Decidable (KAdj a b) :=
  inferInstanceAs (Decidable (a ≠ b ∧ |a.1-b.1| ≤ 1 ∧ |a.2-b.2| ≤ 1))

lemma cert_0 : Win 11 1 (2,1) (3,1) (0,1) := by
  refine ⟨(2,1),(0,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_1 : Win 11 2 (3,0) (3,1) (0,0) := by
  refine ⟨(2,1),(3,1),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    rintro ⟨d,hd,k,hk,hpos,hclear⟩
    simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [Prod.mk.injEq] at hpos
    all_goals try omega
    have hjk : 1 < k := by omega
    have hbad := hclear 1 (by decide) hjk
    norm_num at hbad
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_0⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_2 : Win 11 3 (4,0) (3,1) (1,0) := by
  refine ⟨(3,0),(3,1),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_1⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_3 : Win 11 4 (4,0) (3,2) (0,0) := by
  refine ⟨(4,0),(3,1),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(1,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_2⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_4 : Win 11 4 (4,0) (3,2) (2,0) := by
  refine ⟨(4,0),(3,1),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_2⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_5 : Win 11 1 (2,1) (3,2) (0,1) := by
  refine ⟨(2,1),(0,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,5,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_6 : Win 11 2 (3,0) (3,2) (0,0) := by
  refine ⟨(2,1),(3,2),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_5⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_7 : Win 11 2 (3,1) (3,2) (0,0) := by
  refine ⟨(2,1),(3,2),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_5⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_8 : Win 11 1 (2,0) (3,2) (0,0) := by
  refine ⟨(2,0),(1,0),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_9 : Win 11 2 (3,1) (3,2) (0,1) := by
  refine ⟨(2,0),(3,2),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_8⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_10 : Win 11 3 (3,0) (3,2) (1,1) := by
  refine ⟨(3,1),(3,2),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_9⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_7⟩

lemma cert_11 : Win 11 4 (4,0) (3,2) (0,1) := by
  refine ⟨(3,0),(3,2),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_10⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_6⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_12 : Win 11 5 (4,0) (4,3) (1,1) := by
  refine ⟨(4,0),(3,2),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(0,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_11⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_4⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_3⟩

lemma cert_13 : Win 11 1 (2,0) (1,3) (0,1) := by
  refine ⟨(2,0),(1,1),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_14 : Win 11 2 (3,1) (1,3) (0,0) := by
  refine ⟨(2,0),(1,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_13⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_15 : Win 11 3 (3,1) (4,3) (0,1) := by
  refine ⟨(3,1),(1,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(0,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_14⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_16 : Win 11 1 (2,2) (0,3) (2,0) := by
  refine ⟨(2,2),(0,0),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_17 : Win 11 2 (3,1) (0,3) (1,0) := by
  refine ⟨(2,2),(0,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(2,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_16⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_18 : Win 11 3 (3,1) (4,3) (1,1) := by
  refine ⟨(3,1),(0,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(1,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_17⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_19 : Win 11 1 (2,1) (4,3) (0,1) := by
  refine ⟨(2,1),(0,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_20 : Win 11 2 (3,1) (4,3) (0,2) := by
  refine ⟨(2,1),(4,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_19⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_21 : Win 11 4 (4,0) (4,3) (1,2) := by
  refine ⟨(3,1),(4,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_20⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_18⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_15⟩

lemma cert_22 : Win 11 6 (4,0) (5,4) (2,2) := by
  refine ⟨(4,0),(4,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(1,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_21⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_12⟩

lemma cert_23 : Win 11 1 (4,2) (6,3) (4,0) := by
  refine ⟨(4,2),(6,0),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_24 : Win 11 2 (3,1) (6,3) (5,0) := by
  refine ⟨(4,2),(6,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(4,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_23⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_25 : Win 11 3 (2,1) (6,3) (5,1) := by
  refine ⟨(3,1),(6,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(5,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_24⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_26 : Win 11 4 (2,1) (5,4) (4,2) := by
  refine ⟨(2,1),(6,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(5,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_25⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_27 : Win 11 1 (2,1) (3,4) (0,2) := by
  refine ⟨(2,1),(1,2),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_28 : Win 11 1 (2,2) (3,4) (0,2) := by
  refine ⟨(2,2),(1,2),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_29 : Win 11 2 (2,1) (3,4) (0,3) := by
  refine ⟨(2,2),(3,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_28⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_30 : Win 11 3 (2,1) (4,4) (1,3) := by
  refine ⟨(2,1),(3,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(0,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_29⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_27⟩

lemma cert_31 : Win 11 4 (2,1) (5,4) (2,3) := by
  refine ⟨(2,1),(4,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(1,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_30⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_32 : Win 11 5 (3,0) (5,4) (3,3) := by
  refine ⟨(2,1),(5,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(4,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_31⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_26⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_33 : Win 11 6 (4,0) (5,4) (4,2) := by
  refine ⟨(3,0),(5,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(3,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_32⟩
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_34 : Win 11 1 (2,1) (1,4) (0,0) := by
  refine ⟨(2,1),(1,0),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_35 : Win 11 1 (2,1) (1,4) (0,2) := by
  refine ⟨(2,1),(1,2),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_36 : Win 11 2 (3,1) (1,4) (0,1) := by
  refine ⟨(2,1),(1,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_35⟩
    · exact ⟨by decide,win_mono (by decide) cert_34⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_37 : Win 11 1 (2,0) (1,4) (0,1) := by
  refine ⟨(2,0),(1,1),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_38 : Win 11 2 (3,1) (1,4) (0,2) := by
  refine ⟨(2,0),(1,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_37⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_39 : Win 11 3 (3,1) (5,4) (1,2) := by
  refine ⟨(3,1),(1,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_38⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_36⟩

lemma cert_40 : Win 11 3 (3,1) (3,4) (0,2) := by
  refine ⟨(3,1),(1,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(0,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_36⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_41 : Win 11 2 (3,1) (3,4) (0,3) := by
  refine ⟨(2,2),(3,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_28⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_42 : Win 11 4 (3,1) (5,4) (1,3) := by
  refine ⟨(3,1),(3,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(0,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_41⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_40⟩

lemma cert_43 : Win 11 1 (2,2) (3,5) (0,3) := by
  refine ⟨(2,2),(1,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_44 : Win 11 1 (2,3) (3,5) (0,3) := by
  refine ⟨(2,3),(1,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_45 : Win 11 2 (2,2) (3,5) (0,4) := by
  refine ⟨(2,3),(3,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_44⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_46 : Win 11 3 (2,2) (4,5) (1,4) := by
  refine ⟨(2,2),(3,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(0,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_45⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_43⟩

lemma cert_47 : Win 11 4 (3,1) (4,5) (2,4) := by
  refine ⟨(2,2),(4,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(1,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_46⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_48 : Win 11 5 (3,1) (5,4) (3,3) := by
  refine ⟨(3,1),(4,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(2,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_47⟩
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_49 : Win 11 6 (4,0) (5,4) (2,3) := by
  refine ⟨(3,1),(5,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(1,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_48⟩
    · exact ⟨by decide,win_mono (by decide) cert_42⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_39⟩

lemma cert_50 : Win 11 7 (4,0) (5,6) (3,3) := by
  refine ⟨(4,0),(5,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(2,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_49⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_33⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_22⟩

lemma cert_51 : Win 11 5 (3,1) (5,6) (3,3) := by
  refine ⟨(3,1),(4,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(2,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_47⟩
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_52 : Win 11 1 (2,3) (1,6) (0,2) := by
  refine ⟨(2,3),(1,2),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_53 : Win 11 1 (2,3) (1,6) (0,4) := by
  refine ⟨(2,3),(1,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_54 : Win 11 2 (3,3) (1,6) (0,3) := by
  refine ⟨(2,3),(1,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_53⟩
    · exact ⟨by decide,win_mono (by decide) cert_52⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_55 : Win 11 1 (2,2) (1,6) (0,3) := by
  refine ⟨(2,2),(1,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_56 : Win 11 2 (3,3) (1,6) (0,4) := by
  refine ⟨(2,2),(1,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_55⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_57 : Win 11 3 (3,3) (4,6) (1,4) := by
  refine ⟨(3,3),(1,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_56⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_54⟩

lemma cert_58 : Win 11 3 (3,3) (3,6) (0,4) := by
  refine ⟨(3,3),(1,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(0,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_54⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_59 : Win 11 1 (2,4) (3,6) (0,4) := by
  refine ⟨(2,4),(1,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_60 : Win 11 2 (3,3) (3,6) (0,5) := by
  refine ⟨(2,4),(3,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_59⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_61 : Win 11 4 (3,3) (4,6) (1,5) := by
  refine ⟨(3,3),(3,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(0,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_60⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_58⟩

lemma cert_62 : Win 11 5 (3,3) (5,6) (2,5) := by
  refine ⟨(3,3),(4,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(1,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_61⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_57⟩

lemma cert_63 : Win 11 6 (3,2) (5,6) (3,5) := by
  refine ⟨(3,3),(5,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(2,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_62⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_64 : Win 11 7 (3,1) (5,6) (4,4) := by
  refine ⟨(3,2),(5,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(3,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_63⟩
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_65 : Win 11 8 (4,0) (5,6) (4,3) := by
  refine ⟨(3,1),(5,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(3,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_51⟩
    · exact ⟨by decide,win_mono (by decide) cert_64⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_66 : Win 11 4 (3,1) (4,5) (1,3) := by
  refine ⟨(3,1),(3,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(0,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_41⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_40⟩

lemma cert_67 : Win 11 4 (2,1) (4,5) (2,4) := by
  refine ⟨(2,2),(4,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(1,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_46⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_68 : Win 11 5 (3,1) (4,5) (3,3) := by
  refine ⟨(2,1),(4,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(2,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_67⟩
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_69 : Win 11 1 (2,2) (4,5) (0,3) := by
  refine ⟨(2,2),(0,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_70 : Win 11 1 (2,3) (4,5) (0,3) := by
  refine ⟨(2,3),(0,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_71 : Win 11 2 (2,2) (4,5) (0,4) := by
  refine ⟨(2,3),(4,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_70⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_72 : Win 11 2 (1,3) (3,6) (0,5) := by
  refine ⟨(2,4),(3,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_59⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_73 : Win 11 3 (2,2) (3,6) (1,5) := by
  refine ⟨(1,3),(3,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_72⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_74 : Win 11 4 (2,2) (4,5) (2,4) := by
  refine ⟨(2,2),(3,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(1,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_73⟩
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_75 : Win 11 5 (3,1) (4,5) (1,4) := by
  refine ⟨(2,2),(4,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_74⟩
    · exact ⟨by decide,win_mono (by decide) cert_71⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_69⟩

lemma cert_76 : Win 11 6 (3,1) (5,6) (2,4) := by
  refine ⟨(3,1),(4,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(1,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_75⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_68⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_66⟩

lemma cert_77 : Win 11 1 (2,2) (1,5) (0,1) := by
  refine ⟨(2,2),(1,1),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_78 : Win 11 1 (2,2) (1,5) (0,3) := by
  refine ⟨(2,2),(1,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_79 : Win 11 2 (3,1) (1,5) (0,2) := by
  refine ⟨(2,2),(1,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_78⟩
    · exact ⟨by decide,win_mono (by decide) cert_77⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_80 : Win 11 3 (3,1) (3,5) (0,3) := by
  refine ⟨(3,1),(1,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(0,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_79⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_81 : Win 11 2 (1,2) (3,5) (0,4) := by
  refine ⟨(2,3),(3,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_44⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_82 : Win 11 3 (2,1) (3,5) (1,4) := by
  refine ⟨(1,2),(3,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_81⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_83 : Win 11 4 (3,1) (3,5) (2,3) := by
  refine ⟨(2,1),(3,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(1,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_82⟩
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_84 : Win 11 3 (2,2) (3,5) (1,4) := by
  refine ⟨(1,2),(3,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_81⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_85 : Win 11 4 (3,1) (3,5) (0,4) := by
  refine ⟨(2,2),(3,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_84⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_43⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_86 : Win 11 5 (3,1) (4,6) (1,4) := by
  refine ⟨(3,1),(3,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(0,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_85⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_83⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_80⟩

lemma cert_87 : Win 11 1 (2,3) (3,6) (0,4) := by
  refine ⟨(2,3),(1,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_88 : Win 11 2 (2,3) (3,6) (0,5) := by
  refine ⟨(2,4),(3,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_59⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_89 : Win 11 3 (2,3) (4,6) (1,5) := by
  refine ⟨(2,3),(3,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(0,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_88⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_87⟩

lemma cert_90 : Win 11 4 (2,2) (4,6) (2,5) := by
  refine ⟨(2,3),(4,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(1,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_89⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_91 : Win 11 5 (3,1) (4,6) (3,4) := by
  refine ⟨(2,2),(4,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(2,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_90⟩
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_92 : Win 11 3 (3,1) (1,6) (0,3) := by
  refine ⟨(3,1),(1,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(0,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_79⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_93 : Win 11 4 (3,1) (3,6) (0,4) := by
  refine ⟨(3,1),(1,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(0,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_92⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_94 : Win 11 4 (3,1) (3,6) (2,4) := by
  refine ⟨(2,2),(3,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(1,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_73⟩
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_95 : Win 11 2 (2,2) (3,6) (0,4) := by
  refine ⟨(2,2),(1,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(0,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_55⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_96 : Win 11 4 (3,1) (3,6) (0,5) := by
  refine ⟨(2,2),(3,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_73⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_95⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_97 : Win 11 5 (3,1) (4,6) (1,5) := by
  refine ⟨(3,1),(3,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(0,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_96⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_94⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_93⟩

lemma cert_98 : Win 11 6 (3,1) (5,6) (2,5) := by
  refine ⟨(3,1),(4,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(1,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_97⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_91⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_86⟩

lemma cert_99 : Win 11 8 (4,0) (5,6) (3,5) := by
  refine ⟨(3,1),(5,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(2,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_98⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_64⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_76⟩

lemma cert_100 : Win 11 9 (4,0) (5,7) (4,4) := by
  refine ⟨(4,0),(5,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(3,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_65⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_99⟩
    · exact ⟨by decide,win_mono (by decide) cert_50⟩

lemma cert_101 : Win 11 1 (5,2) (8,3) (6,0) := by
  refine ⟨(5,2),(8,0),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_102 : Win 11 1 (6,2) (8,3) (6,0) := by
  refine ⟨(6,2),(8,0),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_103 : Win 11 2 (5,2) (8,3) (7,0) := by
  refine ⟨(6,2),(8,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(6,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_102⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_104 : Win 11 3 (5,1) (8,3) (7,1) := by
  refine ⟨(5,2),(8,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(6,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_103⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_101⟩

lemma cert_105 : Win 11 4 (5,1) (9,3) (7,0) := by
  refine ⟨(5,1),(8,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(7,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_104⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_106 : Win 11 1 (7,2) (9,3) (7,0) := by
  refine ⟨(7,2),(9,0),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_107 : Win 11 2 (6,1) (9,3) (8,0) := by
  refine ⟨(7,2),(9,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(7,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_106⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_108 : Win 11 3 (6,0) (9,3) (8,1) := by
  refine ⟨(6,1),(9,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(8,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_107⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_109 : Win 11 4 (5,1) (9,3) (8,0) := by
  refine ⟨(6,0),(9,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(8,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_108⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_110 : Win 11 3 (5,2) (9,3) (8,1) := by
  refine ⟨(6,1),(9,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(8,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_107⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_111 : Win 11 4 (5,1) (9,3) (7,2) := by
  refine ⟨(5,2),(9,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(8,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_110⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_112 : Win 11 5 (5,1) (5,3) (8,1) := by
  refine ⟨(5,1),(9,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(7,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_109⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_111⟩
    · exact ⟨by decide,win_mono (by decide) cert_105⟩

lemma cert_113 : Win 11 3 (6,1) (5,3) (8,1) := by
  refine ⟨(6,1),(9,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(8,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_107⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_114 : Win 11 1 (8,0) (9,3) (10,0) := by
  refine ⟨(8,0),(9,0),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_115 : Win 11 2 (7,0) (9,3) (10,1) := by
  refine ⟨(8,0),(9,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_114⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_116 : Win 11 3 (6,1) (9,3) (10,0) := by
  refine ⟨(7,0),(9,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_115⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_117 : Win 11 1 (6,2) (9,3) (7,0) := by
  refine ⟨(6,2),(9,0),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_118 : Win 11 2 (6,2) (9,3) (8,0) := by
  refine ⟨(7,2),(9,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(7,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_106⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_119 : Win 11 3 (6,1) (9,3) (8,1) := by
  refine ⟨(6,2),(9,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(7,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_118⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_117⟩

lemma cert_120 : Win 11 1 (8,0) (9,3) (10,1) := by
  refine ⟨(8,0),(9,1),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_121 : Win 11 2 (7,0) (9,3) (10,0) := by
  refine ⟨(8,0),(9,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_120⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_122 : Win 11 3 (6,1) (9,3) (10,1) := by
  refine ⟨(7,0),(9,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_121⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_123 : Win 11 4 (6,1) (5,3) (9,1) := by
  refine ⟨(6,1),(9,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_122⟩
    · exact ⟨by decide,win_mono (by decide) cert_119⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_116⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_107⟩

lemma cert_124 : Win 11 1 (8,2) (10,3) (8,0) := by
  refine ⟨(8,2),(10,0),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_125 : Win 11 2 (7,1) (10,3) (9,0) := by
  refine ⟨(8,2),(10,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(8,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_124⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_126 : Win 11 3 (7,1) (5,3) (9,1) := by
  refine ⟨(7,1),(10,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,5,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(9,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_125⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_127 : Win 11 2 (7,1) (9,3) (10,0) := by
  refine ⟨(8,0),(9,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_120⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_128 : Win 11 3 (7,1) (5,3) (10,1) := by
  refine ⟨(7,1),(9,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_127⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_129 : Win 11 1 (8,1) (5,3) (10,1) := by
  refine ⟨(8,1),(10,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,5,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_130 : Win 11 2 (7,1) (5,3) (10,2) := by
  refine ⟨(8,1),(5,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,5,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_129⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_131 : Win 11 4 (6,1) (5,3) (9,2) := by
  refine ⟨(7,1),(5,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_130⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_126⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,5,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_128⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_132 : Win 11 5 (5,1) (5,3) (8,2) := by
  refine ⟨(6,1),(5,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(8,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_131⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_113⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_123⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_133 : Win 11 6 (5,1) (5,6) (7,2) := by
  refine ⟨(5,1),(5,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(8,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_132⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_112⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_134 : Win 11 2 (5,1) (8,3) (7,0) := by
  refine ⟨(6,2),(8,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(6,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_102⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_135 : Win 11 3 (5,1) (6,3) (7,1) := by
  refine ⟨(5,1),(8,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(7,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_134⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_136 : Win 11 1 (5,2) (10,1) (6,0) := by
  refine ⟨(5,2),(6,1),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_137 : Win 11 1 (6,2) (10,1) (7,0) := by
  refine ⟨(6,2),(9,0),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_138 : Win 11 2 (5,2) (10,1) (8,0) := by
  refine ⟨(6,2),(10,1),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(7,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_137⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_139 : Win 11 3 (5,1) (10,1) (7,0) := by
  refine ⟨(5,2),(10,1),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(6,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_138⟩
    · exact ⟨by decide,win_mono (by decide) cert_136⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_140 : Win 11 4 (5,1) (10,3) (8,0) := by
  refine ⟨(5,1),(10,1),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(7,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_139⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_141 : Win 11 2 (6,2) (10,3) (8,0) := by
  refine ⟨(6,2),(10,1),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(7,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_137⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_142 : Win 11 3 (6,2) (10,3) (9,1) := by
  refine ⟨(7,1),(10,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_125⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_143 : Win 11 4 (5,1) (10,3) (9,0) := by
  refine ⟨(6,2),(10,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(8,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_141⟩
    · exact ⟨by decide,win_mono (by decide) cert_142⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_144 : Win 11 3 (6,1) (10,3) (9,1) := by
  refine ⟨(7,1),(10,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_125⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_145 : Win 11 4 (5,1) (10,3) (8,2) := by
  refine ⟨(6,1),(10,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_144⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_146 : Win 11 5 (5,1) (6,3) (9,1) := by
  refine ⟨(5,1),(10,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(8,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_143⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_145⟩
    · exact ⟨by decide,win_mono (by decide) cert_140⟩

lemma cert_147 : Win 11 4 (6,1) (6,3) (9,1) := by
  refine ⟨(6,1),(9,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_122⟩
    · exact ⟨by decide,win_mono (by decide) cert_119⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_116⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_107⟩

lemma cert_148 : Win 11 4 (6,1) (6,3) (10,1) := by
  refine ⟨(6,1),(9,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_116⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_149 : Win 11 4 (6,1) (6,3) (8,2) := by
  refine ⟨(6,1),(10,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(9,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_144⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_150 : Win 11 1 (8,0) (9,6) (10,1) := by
  refine ⟨(8,0),(9,1),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,5,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_151 : Win 11 2 (7,1) (9,6) (10,0) := by
  refine ⟨(8,0),(9,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_150⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_152 : Win 11 1 (8,2) (9,6) (10,1) := by
  refine ⟨(8,2),(9,1),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,5,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_153 : Win 11 1 (8,2) (9,6) (10,3) := by
  refine ⟨(8,2),(9,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_154 : Win 11 2 (7,1) (9,6) (10,2) := by
  refine ⟨(8,2),(9,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_153⟩
    · exact ⟨by decide,win_mono (by decide) cert_152⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_155 : Win 11 3 (6,1) (9,6) (10,1) := by
  refine ⟨(7,1),(9,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,5,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_154⟩
    · exact ⟨by decide,win_mono (by decide) cert_151⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,6,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_156 : Win 11 2 (7,1) (9,6) (10,4) := by
  refine ⟨(8,2),(9,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_153⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_157 : Win 11 3 (6,1) (9,6) (10,3) := by
  refine ⟨(7,1),(9,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_156⟩
    · exact ⟨by decide,win_mono (by decide) cert_154⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_158 : Win 11 4 (6,1) (6,3) (10,2) := by
  refine ⟨(6,1),(9,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_157⟩
    · exact ⟨by decide,win_mono (by decide) cert_155⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,5,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_159 : Win 11 5 (5,1) (6,3) (9,2) := by
  refine ⟨(6,1),(6,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_158⟩
    · exact ⟨by decide,win_mono (by decide) cert_149⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_147⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_148⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_160 : Win 11 6 (5,1) (5,4) (8,2) := by
  refine ⟨(5,1),(6,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(7,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_159⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_146⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_135⟩

lemma cert_161 : Win 11 3 (6,2) (9,4) (8,1) := by
  refine ⟨(6,2),(9,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(7,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_118⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_117⟩

lemma cert_162 : Win 11 4 (6,2) (5,4) (8,2) := by
  refine ⟨(6,2),(9,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(8,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_161⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_163 : Win 11 1 (8,1) (6,4) (10,2) := by
  refine ⟨(8,1),(10,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_164 : Win 11 2 (7,1) (6,4) (10,1) := by
  refine ⟨(8,1),(6,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_163⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_165 : Win 11 3 (7,1) (8,4) (9,0) := by
  refine ⟨(7,1),(6,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_164⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_166 : Win 11 1 (8,1) (8,4) (10,1) := by
  refine ⟨(8,1),(10,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_167 : Win 11 2 (7,1) (8,4) (10,0) := by
  refine ⟨(8,1),(8,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_166⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_168 : Win 11 1 (8,1) (8,4) (10,0) := by
  refine ⟨(8,1),(10,2),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_169 : Win 11 2 (7,1) (8,4) (10,1) := by
  refine ⟨(8,1),(8,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_168⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_170 : Win 11 1 (8,1) (9,4) (10,0) := by
  refine ⟨(8,1),(9,0),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_171 : Win 11 1 (8,1) (9,4) (10,2) := by
  refine ⟨(8,1),(9,2),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_172 : Win 11 2 (7,1) (9,4) (10,1) := by
  refine ⟨(8,1),(9,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_171⟩
    · exact ⟨by decide,win_mono (by decide) cert_170⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_173 : Win 11 1 (8,0) (9,4) (10,1) := by
  refine ⟨(8,0),(9,1),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_174 : Win 11 2 (7,1) (9,4) (10,2) := by
  refine ⟨(8,0),(9,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_173⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_175 : Win 11 3 (7,1) (8,4) (9,2) := by
  refine ⟨(7,1),(9,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_174⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_172⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_176 : Win 11 4 (6,2) (8,4) (9,1) := by
  refine ⟨(7,1),(8,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_169⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_175⟩
    · exact ⟨by decide,win_mono (by decide) cert_165⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_167⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_177 : Win 11 2 (7,1) (9,3) (10,1) := by
  refine ⟨(8,0),(9,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_114⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_178 : Win 11 3 (6,2) (9,3) (10,0) := by
  refine ⟨(7,1),(9,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_177⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_179 : Win 11 4 (6,2) (8,4) (10,1) := by
  refine ⟨(6,2),(9,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_178⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_180 : Win 11 4 (6,2) (8,4) (10,3) := by
  refine ⟨(7,1),(8,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_175⟩

lemma cert_181 : Win 11 5 (6,2) (5,4) (9,2) := by
  refine ⟨(6,2),(8,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(9,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_176⟩
    · exact ⟨by decide,win_mono (by decide) cert_180⟩
    · exact ⟨by decide,win_mono (by decide) cert_179⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_182 : Win 11 2 (7,2) (9,4) (10,1) := by
  refine ⟨(8,1),(9,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_171⟩
    · exact ⟨by decide,win_mono (by decide) cert_170⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_183 : Win 11 1 (8,1) (9,4) (10,1) := by
  refine ⟨(8,1),(9,1),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_184 : Win 11 2 (7,2) (9,4) (10,2) := by
  refine ⟨(8,1),(9,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_183⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_185 : Win 11 3 (7,2) (5,4) (9,2) := by
  refine ⟨(7,2),(9,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_184⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_182⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_186 : Win 11 3 (7,2) (5,4) (10,2) := by
  refine ⟨(7,2),(9,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_182⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_187 : Win 11 1 (8,2) (5,4) (10,2) := by
  refine ⟨(8,2),(10,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,5,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_188 : Win 11 2 (7,2) (5,4) (10,3) := by
  refine ⟨(8,2),(5,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,5,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_187⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_189 : Win 11 4 (6,2) (5,4) (9,3) := by
  refine ⟨(7,2),(5,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_188⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_185⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,5,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_186⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_190 : Win 11 6 (5,1) (5,4) (8,3) := by
  refine ⟨(6,2),(5,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(8,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_189⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_162⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_181⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_191 : Win 11 7 (5,1) (5,6) (7,3) := by
  refine ⟨(5,1),(5,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(8,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_190⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_160⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_192 : Win 11 1 (8,3) (9,6) (10,2) := by
  refine ⟨(8,3),(9,2),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_193 : Win 11 1 (8,3) (9,6) (10,4) := by
  refine ⟨(8,3),(9,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_194 : Win 11 2 (7,3) (9,6) (10,3) := by
  refine ⟨(8,3),(9,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_193⟩
    · exact ⟨by decide,win_mono (by decide) cert_192⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_195 : Win 11 2 (7,3) (9,6) (10,4) := by
  refine ⟨(8,2),(9,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_153⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_196 : Win 11 3 (7,3) (6,6) (9,4) := by
  refine ⟨(7,3),(9,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_195⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_194⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_197 : Win 11 3 (7,3) (7,6) (10,4) := by
  refine ⟨(7,3),(9,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_194⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_198 : Win 11 1 (8,4) (7,6) (10,4) := by
  refine ⟨(8,4),(9,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_199 : Win 11 2 (7,3) (7,6) (10,5) := by
  refine ⟨(8,4),(7,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_198⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_200 : Win 11 4 (7,3) (6,6) (9,5) := by
  refine ⟨(7,3),(7,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_199⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_197⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_201 : Win 11 5 (7,3) (5,6) (8,5) := by
  refine ⟨(7,3),(6,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(9,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_200⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_196⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_202 : Win 11 6 (6,2) (5,6) (7,5) := by
  refine ⟨(7,3),(5,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(8,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_201⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_203 : Win 11 7 (5,1) (5,6) (6,4) := by
  refine ⟨(6,2),(5,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(7,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_202⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_204 : Win 11 8 (4,0) (5,6) (6,3) := by
  refine ⟨(5,1),(5,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(7,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_191⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_203⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_133⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_205 : Win 11 3 (5,1) (6,5) (7,1) := by
  refine ⟨(5,1),(8,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(7,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_134⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_206 : Win 11 1 (8,1) (6,1) (10,1) := by
  refine ⟨(8,1),(10,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,1),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,5,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_207 : Win 11 2 (7,0) (6,1) (10,0) := by
  refine ⟨(8,1),(6,1),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    rintro ⟨d,hd,k,hk,hpos,hclear⟩
    simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [Prod.mk.injEq] at hpos
    all_goals try omega
    have hjk : 2 < k := by omega
    have hbad := hclear 2 (by decide) hjk
    norm_num at hbad
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_206⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_208 : Win 11 3 (6,0) (6,1) (9,0) := by
  refine ⟨(7,0),(6,1),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_207⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_209 : Win 11 4 (6,0) (8,3) (10,0) := by
  refine ⟨(6,0),(6,1),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(9,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_208⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_210 : Win 11 3 (7,0) (8,3) (9,0) := by
  refine ⟨(7,0),(6,1),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_207⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_211 : Win 11 3 (7,0) (8,3) (10,0) := by
  refine ⟨(7,0),(9,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_115⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_212 : Win 11 2 (7,0) (9,4) (10,1) := by
  refine ⟨(8,1),(9,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_171⟩
    · exact ⟨by decide,win_mono (by decide) cert_170⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_213 : Win 11 3 (7,0) (8,3) (10,2) := by
  refine ⟨(7,0),(9,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_212⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_214 : Win 11 4 (6,0) (8,3) (9,1) := by
  refine ⟨(7,0),(8,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_210⟩
    · exact ⟨by decide,win_mono (by decide) cert_213⟩
    · exact ⟨by decide,win_mono (by decide) cert_211⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_215 : Win 11 5 (5,1) (8,3) (9,0) := by
  refine ⟨(6,0),(8,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_209⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_214⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_216 : Win 11 1 (8,1) (7,2) (10,1) := by
  refine ⟨(8,1),(10,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,5,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_217 : Win 11 2 (7,0) (7,2) (10,0) := by
  refine ⟨(8,1),(7,2),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_216⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_218 : Win 11 1 (8,0) (7,2) (10,0) := by
  refine ⟨(8,0),(9,0),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_219 : Win 11 2 (7,0) (7,2) (10,1) := by
  refine ⟨(8,0),(7,2),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_218⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_220 : Win 11 3 (7,0) (8,3) (9,1) := by
  refine ⟨(7,0),(7,2),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_219⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_217⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_221 : Win 11 4 (6,0) (8,3) (9,0) := by
  refine ⟨(7,0),(8,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_211⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_220⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_222 : Win 11 2 (7,0) (9,4) (10,0) := by
  refine ⟨(8,0),(9,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_173⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_223 : Win 11 2 (7,0) (9,4) (10,2) := by
  refine ⟨(8,0),(9,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_173⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_224 : Win 11 3 (6,0) (9,4) (10,1) := by
  refine ⟨(7,0),(9,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_223⟩
    · exact ⟨by decide,win_mono (by decide) cert_222⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_225 : Win 11 4 (6,0) (8,3) (10,2) := by
  refine ⟨(6,0),(9,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_224⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_226 : Win 11 5 (5,1) (8,3) (9,1) := by
  refine ⟨(6,0),(8,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_221⟩
    · exact ⟨by decide,win_mono (by decide) cert_225⟩
    · exact ⟨by decide,win_mono (by decide) cert_209⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_227 : Win 11 6 (5,1) (6,5) (8,1) := by
  refine ⟨(5,1),(8,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_226⟩
    · exact ⟨by decide,win_mono (by decide) cert_104⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_215⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_134⟩

lemma cert_228 : Win 11 6 (5,1) (6,5) (8,2) := by
  refine ⟨(5,1),(6,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(7,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_159⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_146⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_135⟩

lemma cert_229 : Win 11 3 (7,1) (6,3) (9,1) := by
  refine ⟨(7,1),(10,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(9,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_125⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_230 : Win 11 3 (7,1) (6,3) (10,1) := by
  refine ⟨(7,1),(9,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_127⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_231 : Win 11 1 (8,1) (6,3) (10,1) := by
  refine ⟨(8,1),(10,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_232 : Win 11 2 (7,1) (6,3) (10,2) := by
  refine ⟨(8,1),(6,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_231⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_233 : Win 11 4 (6,1) (6,3) (9,2) := by
  refine ⟨(7,1),(6,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_232⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_229⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_230⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_234 : Win 11 5 (6,1) (6,5) (8,2) := by
  refine ⟨(6,1),(6,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(9,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_233⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_147⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_235 : Win 11 1 (8,2) (9,5) (10,1) := by
  refine ⟨(8,2),(9,1),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_236 : Win 11 1 (8,2) (9,5) (10,3) := by
  refine ⟨(8,2),(9,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_237 : Win 11 2 (7,2) (9,5) (10,2) := by
  refine ⟨(8,2),(9,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_236⟩
    · exact ⟨by decide,win_mono (by decide) cert_235⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_238 : Win 11 1 (8,1) (9,5) (10,2) := by
  refine ⟨(8,1),(9,2),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_239 : Win 11 2 (7,2) (9,5) (10,3) := by
  refine ⟨(8,1),(9,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_238⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_240 : Win 11 3 (7,2) (6,5) (9,3) := by
  refine ⟨(7,2),(9,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_239⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_237⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_241 : Win 11 3 (7,2) (7,5) (10,3) := by
  refine ⟨(7,2),(9,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_237⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_242 : Win 11 1 (8,3) (7,5) (10,3) := by
  refine ⟨(8,3),(9,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_243 : Win 11 2 (7,2) (7,5) (10,4) := by
  refine ⟨(8,3),(7,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_242⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_244 : Win 11 4 (7,2) (6,5) (9,4) := by
  refine ⟨(7,2),(7,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_243⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_241⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_245 : Win 11 5 (6,1) (6,5) (8,4) := by
  refine ⟨(7,2),(6,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_244⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_240⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_246 : Win 11 6 (5,1) (6,5) (7,3) := by
  refine ⟨(6,1),(6,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(8,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_245⟩
    · exact ⟨by decide,win_mono (by decide) cert_234⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_247 : Win 11 7 (4,0) (6,5) (7,2) := by
  refine ⟨(5,1),(6,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(7,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_228⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_246⟩
    · exact ⟨by decide,win_mono (by decide) cert_205⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_227⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_248 : Win 11 2 (5,1) (10,1) (8,0) := by
  refine ⟨(6,2),(10,1),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(7,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_137⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_249 : Win 11 3 (4,0) (10,1) (7,0) := by
  refine ⟨(5,1),(10,1),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(8,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_248⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_250 : Win 11 4 (4,0) (8,3) (6,0) := by
  refine ⟨(4,0),(10,1),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(7,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_249⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_251 : Win 11 3 (5,0) (8,3) (7,1) := by
  refine ⟨(5,1),(8,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(7,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_134⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_252 : Win 11 4 (4,0) (8,3) (7,0) := by
  refine ⟨(5,0),(8,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(7,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_251⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_253 : Win 11 3 (4,1) (8,3) (7,1) := by
  refine ⟨(5,1),(8,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(7,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_134⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_254 : Win 11 4 (4,0) (8,3) (6,2) := by
  refine ⟨(4,1),(8,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(7,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_253⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_255 : Win 11 5 (4,0) (6,3) (7,1) := by
  refine ⟨(4,0),(8,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(6,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_252⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_254⟩
    · exact ⟨by decide,win_mono (by decide) cert_250⟩

lemma cert_256 : Win 11 4 (5,0) (9,3) (7,0) := by
  refine ⟨(5,0),(8,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(7,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_251⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_257 : Win 11 3 (5,0) (9,3) (8,1) := by
  refine ⟨(6,1),(9,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(8,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_107⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_258 : Win 11 5 (4,0) (9,3) (8,0) := by
  refine ⟨(5,0),(9,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(7,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_256⟩
    · exact ⟨by decide,win_mono (by decide) cert_257⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_259 : Win 11 3 (6,0) (9,3) (10,0) := by
  refine ⟨(7,0),(9,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_115⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_260 : Win 11 4 (5,0) (9,3) (10,1) := by
  refine ⟨(6,0),(9,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_259⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_261 : Win 11 5 (4,0) (9,3) (10,0) := by
  refine ⟨(5,0),(9,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_260⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_262 : Win 11 4 (5,0) (9,3) (8,0) := by
  refine ⟨(6,0),(9,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(8,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_108⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_263 : Win 11 3 (5,1) (9,3) (8,1) := by
  refine ⟨(6,1),(9,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(8,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_107⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_264 : Win 11 4 (5,0) (9,3) (7,2) := by
  refine ⟨(5,1),(9,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(8,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_263⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_265 : Win 11 5 (4,0) (9,3) (8,1) := by
  refine ⟨(5,0),(9,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(7,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_262⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_264⟩
    · exact ⟨by decide,win_mono (by decide) cert_256⟩

lemma cert_266 : Win 11 3 (6,0) (9,3) (10,1) := by
  refine ⟨(7,0),(9,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_121⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_267 : Win 11 4 (5,0) (9,3) (10,0) := by
  refine ⟨(6,0),(9,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_266⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_268 : Win 11 5 (4,0) (9,3) (10,1) := by
  refine ⟨(5,0),(9,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_267⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_269 : Win 11 6 (4,0) (6,3) (9,1) := by
  refine ⟨(4,0),(9,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_268⟩
    · exact ⟨by decide,win_mono (by decide) cert_265⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_261⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_258⟩

lemma cert_270 : Win 11 5 (5,0) (6,3) (9,1) := by
  refine ⟨(5,0),(9,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_260⟩
    · exact ⟨by decide,win_mono (by decide) cert_257⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_267⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_262⟩

lemma cert_271 : Win 11 5 (5,0) (6,3) (10,1) := by
  refine ⟨(5,0),(9,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_267⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_272 : Win 11 5 (5,0) (6,3) (8,2) := by
  refine ⟨(6,1),(6,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_233⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_147⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_273 : Win 11 1 (8,1) (9,6) (10,0) := by
  refine ⟨(8,1),(9,0),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,6,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_274 : Win 11 1 (8,1) (9,6) (10,2) := by
  refine ⟨(8,1),(9,2),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_275 : Win 11 2 (7,0) (9,6) (10,1) := by
  refine ⟨(8,1),(9,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_274⟩
    · exact ⟨by decide,win_mono (by decide) cert_273⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_276 : Win 11 3 (6,1) (9,6) (10,0) := by
  refine ⟨(7,0),(9,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,6,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_275⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,5,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_277 : Win 11 2 (7,2) (9,6) (10,1) := by
  refine ⟨(8,1),(9,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_274⟩
    · exact ⟨by decide,win_mono (by decide) cert_273⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_278 : Win 11 2 (7,2) (9,6) (10,3) := by
  refine ⟨(8,3),(9,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_193⟩
    · exact ⟨by decide,win_mono (by decide) cert_192⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_279 : Win 11 3 (6,1) (9,6) (10,2) := by
  refine ⟨(7,2),(9,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_278⟩
    · exact ⟨by decide,win_mono (by decide) cert_277⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,5,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_280 : Win 11 4 (5,0) (9,6) (10,1) := by
  refine ⟨(6,1),(9,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,5,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_279⟩
    · exact ⟨by decide,win_mono (by decide) cert_276⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,6,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_281 : Win 11 3 (6,1) (9,6) (10,4) := by
  refine ⟨(7,2),(9,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_278⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_282 : Win 11 4 (5,0) (9,6) (10,3) := by
  refine ⟨(6,1),(9,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_281⟩
    · exact ⟨by decide,win_mono (by decide) cert_279⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_283 : Win 11 5 (5,0) (6,3) (10,2) := by
  refine ⟨(5,0),(9,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_282⟩
    · exact ⟨by decide,win_mono (by decide) cert_280⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,5,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_284 : Win 11 6 (4,0) (6,3) (9,2) := by
  refine ⟨(5,0),(6,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_283⟩
    · exact ⟨by decide,win_mono (by decide) cert_272⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_270⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_271⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_285 : Win 11 7 (4,0) (6,5) (8,2) := by
  refine ⟨(4,0),(6,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(7,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_284⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_269⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_255⟩

lemma cert_286 : Win 11 6 (5,0) (6,5) (7,3) := by
  refine ⟨(6,1),(6,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(8,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_245⟩
    · exact ⟨by decide,win_mono (by decide) cert_234⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_287 : Win 11 2 (7,1) (9,4) (10,0) := by
  refine ⟨(8,0),(9,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_173⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_288 : Win 11 3 (7,1) (8,5) (9,0) := by
  refine ⟨(7,1),(9,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_287⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_172⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_289 : Win 11 1 (8,0) (8,5) (10,1) := by
  refine ⟨(8,0),(10,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_290 : Win 11 2 (7,1) (8,5) (10,0) := by
  refine ⟨(8,0),(8,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_289⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_291 : Win 11 1 (8,1) (8,5) (10,0) := by
  refine ⟨(8,1),(10,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_292 : Win 11 2 (8,1) (8,5) (10,2) := by
  refine ⟨(8,1),(6,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_231⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_293 : Win 11 3 (7,1) (8,5) (10,1) := by
  refine ⟨(8,1),(8,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_292⟩
    · exact ⟨by decide,win_mono (by decide) cert_291⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_294 : Win 11 3 (7,1) (8,5) (9,2) := by
  refine ⟨(7,1),(9,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_174⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_172⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_295 : Win 11 3 (7,1) (8,5) (10,2) := by
  refine ⟨(7,1),(9,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_172⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_296 : Win 11 4 (6,1) (8,5) (9,1) := by
  refine ⟨(7,1),(8,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_293⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_294⟩
    · exact ⟨by decide,win_mono (by decide) cert_288⟩
    · exact ⟨by decide,win_mono (by decide) cert_295⟩
    · exact ⟨by decide,win_mono (by decide) cert_290⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_297 : Win 11 3 (6,1) (9,4) (10,0) := by
  refine ⟨(7,0),(9,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_212⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_298 : Win 11 3 (6,1) (9,4) (10,2) := by
  refine ⟨(7,0),(9,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_212⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_299 : Win 11 4 (6,1) (8,5) (10,1) := by
  refine ⟨(6,1),(9,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_298⟩
    · exact ⟨by decide,win_mono (by decide) cert_297⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_300 : Win 11 3 (6,1) (9,4) (10,1) := by
  refine ⟨(7,0),(9,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_223⟩
    · exact ⟨by decide,win_mono (by decide) cert_222⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_301 : Win 11 4 (6,1) (8,5) (10,2) := by
  refine ⟨(6,1),(9,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_300⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_302 : Win 11 3 (7,2) (8,5) (9,2) := by
  refine ⟨(7,2),(9,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_184⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_182⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_303 : Win 11 3 (7,2) (8,5) (10,2) := by
  refine ⟨(7,2),(9,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_182⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_304 : Win 11 3 (7,2) (8,5) (10,4) := by
  refine ⟨(7,2),(9,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_278⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_305 : Win 11 4 (6,1) (8,5) (9,3) := by
  refine ⟨(7,2),(8,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_302⟩
    · exact ⟨by decide,win_mono (by decide) cert_304⟩
    · exact ⟨by decide,win_mono (by decide) cert_303⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_306 : Win 11 5 (5,0) (8,5) (9,2) := by
  refine ⟨(6,1),(8,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_301⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_305⟩
    · exact ⟨by decide,win_mono (by decide) cert_296⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_299⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_307 : Win 11 3 (6,0) (9,4) (10,0) := by
  refine ⟨(7,0),(9,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_212⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_308 : Win 11 3 (6,0) (9,4) (10,2) := by
  refine ⟨(7,0),(9,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_212⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_309 : Win 11 4 (5,0) (9,4) (10,1) := by
  refine ⟨(6,0),(9,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_308⟩
    · exact ⟨by decide,win_mono (by decide) cert_307⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_310 : Win 11 5 (5,0) (8,5) (10,2) := by
  refine ⟨(5,0),(9,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_309⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_311 : Win 11 5 (5,0) (8,5) (10,4) := by
  refine ⟨(5,0),(9,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_282⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_312 : Win 11 6 (5,0) (6,5) (9,3) := by
  refine ⟨(5,0),(8,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(9,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_306⟩
    · exact ⟨by decide,win_mono (by decide) cert_311⟩
    · exact ⟨by decide,win_mono (by decide) cert_310⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_313 : Win 11 3 (7,0) (7,4) (9,1) := by
  refine ⟨(7,0),(7,2),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_219⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_217⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_314 : Win 11 1 (8,1) (7,4) (10,2) := by
  refine ⟨(8,1),(9,2),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_315 : Win 11 1 (8,2) (7,4) (10,2) := by
  refine ⟨(8,2),(9,2),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_316 : Win 11 2 (8,1) (7,4) (10,3) := by
  refine ⟨(8,2),(7,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_315⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_317 : Win 11 3 (7,0) (7,4) (9,3) := by
  refine ⟨(8,1),(7,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_316⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_314⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_318 : Win 11 4 (6,1) (7,4) (8,2) := by
  refine ⟨(7,0),(7,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_317⟩
    · exact ⟨by decide,win_mono (by decide) cert_313⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_319 : Win 11 4 (6,1) (7,4) (10,2) := by
  refine ⟨(6,1),(9,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_300⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_320 : Win 11 3 (7,0) (7,4) (10,2) := by
  refine ⟨(7,0),(9,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_212⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_321 : Win 11 4 (6,1) (7,4) (10,3) := by
  refine ⟨(7,0),(7,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_317⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_320⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_322 : Win 11 5 (6,1) (6,5) (9,3) := by
  refine ⟨(6,1),(7,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(8,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_321⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_319⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_318⟩

lemma cert_323 : Win 11 1 (8,1) (9,5) (10,0) := by
  refine ⟨(8,1),(9,0),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,5,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_324 : Win 11 2 (7,0) (9,5) (10,1) := by
  refine ⟨(8,1),(9,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_238⟩
    · exact ⟨by decide,win_mono (by decide) cert_323⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_325 : Win 11 2 (7,0) (9,5) (10,3) := by
  refine ⟨(8,1),(9,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_238⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_326 : Win 11 3 (6,1) (9,5) (10,2) := by
  refine ⟨(7,0),(9,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_325⟩
    · exact ⟨by decide,win_mono (by decide) cert_324⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_327 : Win 11 4 (6,1) (6,5) (10,3) := by
  refine ⟨(6,1),(9,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_326⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_328 : Win 11 1 (8,3) (9,7) (10,2) := by
  refine ⟨(8,3),(9,2),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,5,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_329 : Win 11 1 (8,3) (9,7) (10,4) := by
  refine ⟨(8,3),(9,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_330 : Win 11 2 (7,2) (9,7) (10,3) := by
  refine ⟨(8,3),(9,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_329⟩
    · exact ⟨by decide,win_mono (by decide) cert_328⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_331 : Win 11 2 (7,2) (9,7) (10,5) := by
  refine ⟨(8,3),(9,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_329⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_332 : Win 11 3 (6,1) (9,7) (10,4) := by
  refine ⟨(7,2),(9,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_331⟩
    · exact ⟨by decide,win_mono (by decide) cert_330⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_333 : Win 11 4 (6,1) (9,2) (10,5) := by
  refine ⟨(6,1),(9,7),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,1),by decide,5,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_332⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_334 : Win 11 5 (6,1) (6,5) (10,4) := by
  refine ⟨(6,1),(9,2),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_333⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_335 : Win 11 6 (5,0) (6,5) (9,4) := by
  refine ⟨(6,1),(6,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_334⟩
    · exact ⟨by decide,win_mono (by decide) cert_245⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_322⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_327⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_336 : Win 11 7 (4,0) (6,5) (8,4) := by
  refine ⟨(5,0),(6,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(7,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_335⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_312⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_286⟩

lemma cert_337 : Win 11 8 (4,0) (5,6) (7,3) := by
  refine ⟨(4,0),(6,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(7,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_247⟩
    · exact ⟨by decide,win_mono (by decide) cert_336⟩
    · exact ⟨by decide,win_mono (by decide) cert_285⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_338 : Win 11 5 (5,1) (8,5) (9,2) := by
  refine ⟨(6,1),(8,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_301⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_305⟩
    · exact ⟨by decide,win_mono (by decide) cert_296⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_299⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_339 : Win 11 4 (5,1) (9,4) (10,1) := by
  refine ⟨(6,0),(9,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_308⟩
    · exact ⟨by decide,win_mono (by decide) cert_307⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_340 : Win 11 5 (5,1) (8,5) (10,2) := by
  refine ⟨(5,1),(9,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_339⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_341 : Win 11 4 (5,1) (9,6) (10,3) := by
  refine ⟨(6,1),(9,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_281⟩
    · exact ⟨by decide,win_mono (by decide) cert_279⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_342 : Win 11 5 (5,1) (8,5) (10,4) := by
  refine ⟨(5,1),(9,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_341⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_343 : Win 11 6 (5,1) (6,5) (9,3) := by
  refine ⟨(5,1),(8,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(9,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_338⟩
    · exact ⟨by decide,win_mono (by decide) cert_342⟩
    · exact ⟨by decide,win_mono (by decide) cert_340⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_344 : Win 11 4 (6,2) (7,4) (8,2) := by
  refine ⟨(6,2),(9,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(8,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_161⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_345 : Win 11 3 (6,2) (9,4) (10,1) := by
  refine ⟨(7,1),(9,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_174⟩
    · exact ⟨by decide,win_mono (by decide) cert_287⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_346 : Win 11 4 (6,2) (7,4) (10,2) := by
  refine ⟨(6,2),(9,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_345⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_347 : Win 11 3 (7,1) (7,4) (10,2) := by
  refine ⟨(7,1),(9,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_172⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_348 : Win 11 3 (7,1) (7,4) (9,3) := by
  refine ⟨(8,1),(7,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_316⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_314⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_349 : Win 11 4 (6,2) (7,4) (10,3) := by
  refine ⟨(7,1),(7,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_348⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_347⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_350 : Win 11 5 (6,2) (6,5) (9,3) := by
  refine ⟨(6,2),(7,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(8,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_349⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_346⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_344⟩

lemma cert_351 : Win 11 2 (7,1) (9,5) (10,1) := by
  refine ⟨(8,1),(9,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_238⟩
    · exact ⟨by decide,win_mono (by decide) cert_323⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_352 : Win 11 2 (7,1) (9,5) (10,3) := by
  refine ⟨(8,1),(9,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_238⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_353 : Win 11 3 (6,2) (9,5) (10,2) := by
  refine ⟨(7,1),(9,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_352⟩
    · exact ⟨by decide,win_mono (by decide) cert_351⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_354 : Win 11 4 (6,2) (6,5) (10,3) := by
  refine ⟨(6,2),(9,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_353⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_355 : Win 11 5 (6,2) (6,5) (8,4) := by
  refine ⟨(7,2),(6,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_244⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_240⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_356 : Win 11 1 (8,2) (9,8) (10,1) := by
  refine ⟨(8,2),(9,1),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,7,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_357 : Win 11 1 (8,2) (9,8) (10,3) := by
  refine ⟨(8,2),(9,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,5,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_358 : Win 11 2 (7,3) (9,8) (10,2) := by
  refine ⟨(8,2),(9,8),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_357⟩
    · exact ⟨by decide,win_mono (by decide) cert_356⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_359 : Win 11 1 (8,4) (9,8) (10,3) := by
  refine ⟨(8,4),(9,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,5,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_360 : Win 11 1 (8,4) (9,8) (10,5) := by
  refine ⟨(8,4),(9,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_361 : Win 11 2 (7,3) (9,8) (10,4) := by
  refine ⟨(8,4),(9,8),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_360⟩
    · exact ⟨by decide,win_mono (by decide) cert_359⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_362 : Win 11 3 (6,2) (9,8) (10,3) := by
  refine ⟨(7,3),(9,8),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,5,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_361⟩
    · exact ⟨by decide,win_mono (by decide) cert_358⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,6,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_363 : Win 11 2 (7,3) (9,8) (10,6) := by
  refine ⟨(8,4),(9,8),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_360⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_364 : Win 11 3 (6,2) (9,8) (10,5) := by
  refine ⟨(7,3),(9,8),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_363⟩
    · exact ⟨by decide,win_mono (by decide) cert_361⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_365 : Win 11 4 (6,2) (6,5) (10,4) := by
  refine ⟨(6,2),(9,8),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_364⟩
    · exact ⟨by decide,win_mono (by decide) cert_362⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,5,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_366 : Win 11 6 (5,1) (6,5) (9,4) := by
  refine ⟨(6,2),(6,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_365⟩
    · exact ⟨by decide,win_mono (by decide) cert_355⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_350⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_354⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_367 : Win 11 7 (5,1) (5,6) (8,4) := by
  refine ⟨(5,1),(6,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(7,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_366⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_343⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_246⟩

lemma cert_368 : Win 11 2 (7,3) (9,5) (10,2) := by
  refine ⟨(8,2),(9,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_236⟩
    · exact ⟨by decide,win_mono (by decide) cert_235⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_369 : Win 11 1 (8,2) (9,5) (10,2) := by
  refine ⟨(8,2),(9,2),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_370 : Win 11 2 (7,3) (9,5) (10,3) := by
  refine ⟨(8,2),(9,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_369⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_371 : Win 11 3 (7,3) (6,5) (9,3) := by
  refine ⟨(7,3),(9,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_370⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_368⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_372 : Win 11 3 (7,3) (6,5) (10,3) := by
  refine ⟨(7,3),(9,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_368⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_373 : Win 11 1 (8,3) (6,5) (10,3) := by
  refine ⟨(8,3),(10,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_374 : Win 11 2 (7,3) (6,5) (10,4) := by
  refine ⟨(8,3),(6,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_373⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_375 : Win 11 4 (6,2) (6,5) (9,4) := by
  refine ⟨(7,3),(6,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_374⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_371⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_372⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_376 : Win 11 6 (6,2) (5,6) (8,4) := by
  refine ⟨(6,2),(6,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(9,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_375⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_350⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_377 : Win 11 1 (7,2) (10,3) (8,0) := by
  refine ⟨(7,2),(10,0),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_378 : Win 11 2 (7,2) (10,3) (9,0) := by
  refine ⟨(8,2),(10,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(8,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_124⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_379 : Win 11 3 (7,2) (8,5) (9,1) := by
  refine ⟨(7,2),(10,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(8,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_378⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_377⟩

lemma cert_380 : Win 11 3 (7,2) (8,5) (10,1) := by
  refine ⟨(8,1),(8,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_292⟩
    · exact ⟨by decide,win_mono (by decide) cert_291⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_381 : Win 11 3 (7,2) (8,5) (9,3) := by
  refine ⟨(7,2),(9,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_239⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_237⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_382 : Win 11 4 (6,2) (8,5) (9,2) := by
  refine ⟨(7,2),(8,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_303⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_381⟩
    · exact ⟨by decide,win_mono (by decide) cert_379⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_380⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_383 : Win 11 4 (6,2) (8,5) (10,2) := by
  refine ⟨(6,2),(9,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_345⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_384 : Win 11 3 (6,2) (9,6) (10,3) := by
  refine ⟨(7,1),(9,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_156⟩
    · exact ⟨by decide,win_mono (by decide) cert_154⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_385 : Win 11 4 (6,2) (8,5) (10,4) := by
  refine ⟨(6,2),(9,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_384⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_386 : Win 11 5 (6,2) (8,6) (9,3) := by
  refine ⟨(6,2),(8,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(9,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_382⟩
    · exact ⟨by decide,win_mono (by decide) cert_385⟩
    · exact ⟨by decide,win_mono (by decide) cert_383⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_387 : Win 11 4 (6,2) (8,6) (10,3) := by
  refine ⟨(6,2),(9,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_353⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_388 : Win 11 3 (6,2) (9,7) (10,4) := by
  refine ⟨(7,2),(9,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_331⟩
    · exact ⟨by decide,win_mono (by decide) cert_330⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_389 : Win 11 4 (6,2) (8,6) (10,5) := by
  refine ⟨(6,2),(9,7),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_388⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_390 : Win 11 6 (6,2) (5,6) (9,4) := by
  refine ⟨(6,2),(8,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(9,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_386⟩
    · exact ⟨by decide,win_mono (by decide) cert_389⟩
    · exact ⟨by decide,win_mono (by decide) cert_387⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_391 : Win 11 3 (7,2) (7,4) (10,2) := by
  refine ⟨(7,2),(9,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_182⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_392 : Win 11 2 (7,2) (7,4) (10,3) := by
  refine ⟨(8,2),(7,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_315⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_393 : Win 11 4 (7,2) (7,6) (9,3) := by
  refine ⟨(7,2),(7,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_392⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_391⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_394 : Win 11 1 (8,3) (7,6) (10,4) := by
  refine ⟨(8,3),(9,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_395 : Win 11 2 (8,3) (7,6) (10,5) := by
  refine ⟨(8,4),(7,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_198⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_396 : Win 11 3 (7,2) (7,6) (9,5) := by
  refine ⟨(8,3),(7,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_395⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_394⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_397 : Win 11 5 (6,2) (7,6) (8,4) := by
  refine ⟨(7,2),(7,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_396⟩
    · exact ⟨by decide,win_mono (by decide) cert_393⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_398 : Win 11 4 (6,2) (7,6) (10,4) := by
  refine ⟨(6,2),(9,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_384⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_399 : Win 11 3 (7,2) (7,6) (10,4) := by
  refine ⟨(7,2),(9,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_278⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_400 : Win 11 4 (6,2) (7,6) (10,5) := by
  refine ⟨(7,2),(7,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_396⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_399⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_401 : Win 11 6 (6,2) (5,6) (9,5) := by
  refine ⟨(6,2),(7,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(8,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_400⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_398⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_397⟩

lemma cert_402 : Win 11 7 (5,1) (5,6) (8,5) := by
  refine ⟨(6,2),(5,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(8,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_401⟩
    · exact ⟨by decide,win_mono (by decide) cert_202⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_376⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_390⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_403 : Win 11 8 (4,0) (5,6) (7,5) := by
  refine ⟨(5,1),(5,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(6,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_402⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_367⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_203⟩

lemma cert_404 : Win 11 9 (4,0) (5,7) (6,4) := by
  refine ⟨(4,0),(5,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(6,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_204⟩
    · exact ⟨by decide,win_mono (by decide) cert_403⟩
    · exact ⟨by decide,win_mono (by decide) cert_337⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_405 : Win 11 3 (3,1) (4,4) (1,2) := by
  refine ⟨(3,1),(1,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_38⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_36⟩

lemma cert_406 : Win 11 4 (3,1) (4,4) (1,3) := by
  refine ⟨(3,1),(3,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(0,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_41⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_40⟩

lemma cert_407 : Win 11 5 (3,1) (4,6) (2,3) := by
  refine ⟨(3,1),(4,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(1,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_406⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_405⟩

lemma cert_408 : Win 11 5 (3,1) (4,6) (3,3) := by
  refine ⟨(3,1),(4,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(2,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_47⟩
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_409 : Win 11 3 (2,2) (4,6) (1,4) := by
  refine ⟨(2,2),(3,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(0,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_45⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_43⟩

lemma cert_410 : Win 11 4 (3,2) (4,6) (2,5) := by
  refine ⟨(2,3),(4,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(1,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_89⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_411 : Win 11 5 (2,2) (4,6) (3,4) := by
  refine ⟨(3,2),(4,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(2,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_410⟩
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_412 : Win 11 1 (2,4) (4,6) (0,4) := by
  refine ⟨(2,4),(0,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_413 : Win 11 2 (1,3) (4,6) (0,5) := by
  refine ⟨(2,4),(4,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_412⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_414 : Win 11 1 (2,5) (3,7) (0,5) := by
  refine ⟨(2,5),(1,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_415 : Win 11 2 (1,4) (3,7) (0,6) := by
  refine ⟨(2,5),(3,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_414⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_416 : Win 11 3 (1,3) (3,7) (1,6) := by
  refine ⟨(1,4),(3,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,6),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_415⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_417 : Win 11 4 (1,3) (4,6) (2,5) := by
  refine ⟨(1,3),(3,7),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(1,6),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_416⟩
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_418 : Win 11 5 (2,2) (4,6) (1,5) := by
  refine ⟨(1,3),(4,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_417⟩
    · exact ⟨by decide,win_mono (by decide) cert_413⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_419 : Win 11 6 (3,1) (4,6) (2,5) := by
  refine ⟨(2,2),(4,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(1,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_418⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_411⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_409⟩

lemma cert_420 : Win 11 7 (3,1) (5,7) (3,4) := by
  refine ⟨(3,1),(4,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(2,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_408⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_419⟩
    · exact ⟨by decide,win_mono (by decide) cert_407⟩

lemma cert_421 : Win 11 5 (3,2) (5,7) (3,4) := by
  refine ⟨(3,2),(4,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(2,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_410⟩
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_422 : Win 11 1 (2,4) (1,7) (0,3) := by
  refine ⟨(2,4),(1,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_423 : Win 11 1 (2,4) (1,7) (0,5) := by
  refine ⟨(2,4),(1,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_424 : Win 11 2 (3,4) (1,7) (0,4) := by
  refine ⟨(2,4),(1,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_423⟩
    · exact ⟨by decide,win_mono (by decide) cert_422⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_425 : Win 11 1 (2,3) (1,7) (0,4) := by
  refine ⟨(2,3),(1,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_426 : Win 11 2 (3,4) (1,7) (0,5) := by
  refine ⟨(2,3),(1,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_425⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_427 : Win 11 3 (3,4) (4,7) (1,5) := by
  refine ⟨(3,4),(1,7),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_426⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_424⟩

lemma cert_428 : Win 11 3 (3,4) (3,7) (0,5) := by
  refine ⟨(3,4),(1,7),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(0,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_424⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_429 : Win 11 2 (3,4) (3,7) (0,6) := by
  refine ⟨(2,5),(3,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_414⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_430 : Win 11 4 (3,4) (4,7) (1,6) := by
  refine ⟨(3,4),(3,7),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(0,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_429⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_428⟩

lemma cert_431 : Win 11 5 (3,4) (5,7) (2,6) := by
  refine ⟨(3,4),(4,7),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(1,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_430⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_427⟩

lemma cert_432 : Win 11 6 (3,3) (5,7) (3,6) := by
  refine ⟨(3,4),(5,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(2,6),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_431⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_433 : Win 11 7 (3,2) (5,7) (4,5) := by
  refine ⟨(3,3),(5,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(3,6),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_432⟩
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_434 : Win 11 8 (3,1) (5,7) (4,4) := by
  refine ⟨(3,2),(5,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(3,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_421⟩
    · exact ⟨by decide,win_mono (by decide) cert_433⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_435 : Win 11 3 (2,2) (3,7) (1,4) := by
  refine ⟨(2,2),(3,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(0,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_45⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_43⟩

lemma cert_436 : Win 11 4 (2,2) (3,7) (2,4) := by
  refine ⟨(2,2),(3,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(1,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_73⟩
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_437 : Win 11 2 (2,3) (3,7) (0,5) := by
  refine ⟨(2,3),(1,7),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(0,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_425⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_438 : Win 11 4 (2,3) (3,7) (2,5) := by
  refine ⟨(1,3),(3,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(1,6),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_416⟩
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_439 : Win 11 3 (2,3) (2,7) (1,5) := by
  refine ⟨(2,3),(3,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(0,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_88⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_87⟩

lemma cert_440 : Win 11 4 (2,3) (3,7) (0,6) := by
  refine ⟨(2,3),(2,7),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(1,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_439⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_441 : Win 11 5 (2,2) (3,7) (1,6) := by
  refine ⟨(2,3),(3,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_440⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_438⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_437⟩

lemma cert_442 : Win 11 6 (2,2) (5,7) (2,5) := by
  refine ⟨(2,2),(3,7),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(1,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_436⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_441⟩
    · exact ⟨by decide,win_mono (by decide) cert_435⟩

lemma cert_443 : Win 11 7 (2,2) (5,7) (4,5) := by
  refine ⟨(3,3),(5,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(3,6),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_432⟩
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_444 : Win 11 3 (1,2) (3,6) (1,5) := by
  refine ⟨(1,3),(3,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_72⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_445 : Win 11 4 (2,2) (3,6) (2,4) := by
  refine ⟨(1,2),(3,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(1,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_444⟩
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_446 : Win 11 3 (2,2) (2,6) (1,4) := by
  refine ⟨(2,2),(3,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(0,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_45⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_43⟩

lemma cert_447 : Win 11 4 (2,2) (3,6) (0,5) := by
  refine ⟨(2,2),(2,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(1,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_446⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_448 : Win 11 5 (2,2) (4,7) (1,5) := by
  refine ⟨(2,2),(3,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(0,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_447⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_445⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_95⟩

lemma cert_449 : Win 11 1 (2,4) (3,7) (0,5) := by
  refine ⟨(2,4),(1,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_450 : Win 11 2 (2,4) (3,7) (0,6) := by
  refine ⟨(2,5),(3,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_414⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_451 : Win 11 3 (2,4) (4,7) (1,6) := by
  refine ⟨(2,4),(3,7),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(0,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_450⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_449⟩

lemma cert_452 : Win 11 4 (2,3) (4,7) (2,6) := by
  refine ⟨(2,4),(4,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(1,6),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_451⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_453 : Win 11 5 (2,2) (4,7) (3,5) := by
  refine ⟨(2,3),(4,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(2,6),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_452⟩
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_454 : Win 11 2 (2,2) (1,7) (0,4) := by
  refine ⟨(2,2),(1,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(0,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_55⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_455 : Win 11 3 (2,2) (3,7) (0,5) := by
  refine ⟨(2,2),(1,7),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(0,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_454⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_456 : Win 11 4 (2,2) (3,7) (2,5) := by
  refine ⟨(1,3),(3,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(1,6),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_416⟩
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_457 : Win 11 3 (2,3) (3,7) (1,6) := by
  refine ⟨(1,4),(3,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,6),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_415⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_458 : Win 11 4 (2,2) (3,7) (0,6) := by
  refine ⟨(2,3),(3,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(0,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_457⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_437⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_459 : Win 11 5 (2,2) (4,7) (1,6) := by
  refine ⟨(2,2),(3,7),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(0,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_458⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_456⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_455⟩

lemma cert_460 : Win 11 6 (2,2) (5,7) (2,6) := by
  refine ⟨(2,2),(4,7),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(1,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_459⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_453⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_448⟩

lemma cert_461 : Win 11 8 (3,1) (5,7) (3,6) := by
  refine ⟨(2,2),(5,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(2,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_460⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_443⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_442⟩

lemma cert_462 : Win 11 9 (4,0) (5,7) (4,5) := by
  refine ⟨(3,1),(5,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(3,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_434⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_461⟩
    · exact ⟨by decide,win_mono (by decide) cert_420⟩

lemma cert_463 : Win 11 4 (6,2) (8,5) (9,3) := by
  refine ⟨(7,2),(8,5),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_302⟩
    · exact ⟨by decide,win_mono (by decide) cert_304⟩
    · exact ⟨by decide,win_mono (by decide) cert_303⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_464 : Win 11 5 (6,2) (5,5) (8,3) := by
  refine ⟨(6,2),(8,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_463⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_382⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_465 : Win 11 6 (6,2) (5,5) (8,4) := by
  refine ⟨(6,2),(6,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(9,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_375⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_350⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_466 : Win 11 7 (6,2) (5,7) (7,4) := by
  refine ⟨(6,2),(5,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(8,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_465⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_464⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_467 : Win 11 1 (8,4) (9,7) (10,3) := by
  refine ⟨(8,4),(9,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_468 : Win 11 1 (8,4) (9,7) (10,5) := by
  refine ⟨(8,4),(9,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_469 : Win 11 2 (7,4) (9,7) (10,4) := by
  refine ⟨(8,4),(9,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_468⟩
    · exact ⟨by decide,win_mono (by decide) cert_467⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_470 : Win 11 2 (7,4) (9,7) (10,5) := by
  refine ⟨(8,3),(9,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_329⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_471 : Win 11 3 (7,4) (6,7) (9,5) := by
  refine ⟨(7,4),(9,7),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_470⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_469⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_472 : Win 11 3 (7,4) (7,7) (10,5) := by
  refine ⟨(7,4),(9,7),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_469⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_473 : Win 11 1 (8,5) (7,7) (10,5) := by
  refine ⟨(8,5),(9,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_474 : Win 11 2 (7,4) (7,7) (10,6) := by
  refine ⟨(8,5),(7,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_473⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_475 : Win 11 4 (7,4) (6,7) (9,6) := by
  refine ⟨(7,4),(7,7),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_474⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_472⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_476 : Win 11 5 (7,4) (5,7) (8,6) := by
  refine ⟨(7,4),(6,7),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(9,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_475⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_471⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_477 : Win 11 6 (6,3) (5,7) (7,6) := by
  refine ⟨(7,4),(5,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(8,6),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_476⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_478 : Win 11 7 (6,2) (5,7) (6,5) := by
  refine ⟨(6,3),(5,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(7,6),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_477⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_479 : Win 11 8 (5,1) (5,7) (6,4) := by
  refine ⟨(6,2),(5,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(7,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_466⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_478⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_480 : Win 11 5 (6,1) (6,6) (8,2) := by
  refine ⟨(6,1),(6,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(9,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_233⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_147⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_481 : Win 11 3 (6,1) (7,3) (8,1) := by
  refine ⟨(6,1),(9,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(8,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_107⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_482 : Win 11 4 (6,1) (7,3) (10,1) := by
  refine ⟨(6,1),(9,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_116⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_483 : Win 11 3 (7,0) (7,3) (10,1) := by
  refine ⟨(7,0),(9,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_121⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_484 : Win 11 1 (8,0) (7,3) (10,1) := by
  refine ⟨(8,0),(9,1),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_485 : Win 11 1 (8,1) (7,3) (10,1) := by
  refine ⟨(8,1),(9,1),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_486 : Win 11 2 (8,0) (7,3) (10,2) := by
  refine ⟨(8,1),(7,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_485⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_487 : Win 11 3 (7,0) (7,3) (9,2) := by
  refine ⟨(8,0),(7,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_486⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_484⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_488 : Win 11 4 (6,1) (7,3) (10,2) := by
  refine ⟨(7,0),(7,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_487⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_483⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_489 : Win 11 5 (6,1) (6,4) (9,2) := by
  refine ⟨(6,1),(7,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(8,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_488⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_482⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_481⟩

lemma cert_490 : Win 11 3 (7,2) (6,4) (9,2) := by
  refine ⟨(7,2),(9,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_184⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_182⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_491 : Win 11 3 (7,2) (6,4) (10,2) := by
  refine ⟨(7,2),(9,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_182⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_492 : Win 11 1 (8,2) (6,4) (10,2) := by
  refine ⟨(8,2),(10,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_493 : Win 11 2 (7,2) (6,4) (10,3) := by
  refine ⟨(8,2),(6,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_492⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_494 : Win 11 4 (6,1) (6,4) (9,3) := by
  refine ⟨(7,2),(6,4),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_493⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_490⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_491⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_495 : Win 11 6 (6,1) (6,6) (8,3) := by
  refine ⟨(6,1),(6,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(9,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_494⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_489⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_496 : Win 11 3 (8,3) (6,6) (9,5) := by
  refine ⟨(8,3),(7,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_395⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_394⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_497 : Win 11 4 (7,2) (6,6) (8,5) := by
  refine ⟨(8,3),(6,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_496⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_498 : Win 11 5 (6,1) (6,6) (7,4) := by
  refine ⟨(7,2),(6,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(8,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_497⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_499 : Win 11 7 (5,1) (6,6) (7,3) := by
  refine ⟨(6,1),(6,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(8,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_495⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_498⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_480⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_500 : Win 11 3 (6,2) (9,3) (8,1) := by
  refine ⟨(6,1),(9,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(8,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_107⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_501 : Win 11 3 (6,2) (9,3) (10,1) := by
  refine ⟨(7,1),(9,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_127⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_502 : Win 11 4 (6,2) (6,3) (9,1) := by
  refine ⟨(6,2),(9,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_501⟩
    · exact ⟨by decide,win_mono (by decide) cert_500⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_178⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_118⟩

lemma cert_503 : Win 11 4 (6,2) (6,3) (9,2) := by
  refine ⟨(7,1),(6,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_232⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_229⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_230⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_504 : Win 11 5 (6,2) (6,6) (8,2) := by
  refine ⟨(6,2),(6,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(9,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_503⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_502⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_505 : Win 11 1 (7,2) (9,4) (7,0) := by
  refine ⟨(7,2),(9,0),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(-1,0),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_506 : Win 11 2 (7,2) (9,3) (8,0) := by
  refine ⟨(7,2),(9,4),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(7,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_505⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_507 : Win 11 1 (8,1) (9,3) (10,1) := by
  refine ⟨(8,1),(9,1),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_508 : Win 11 2 (7,2) (9,3) (10,0) := by
  refine ⟨(8,1),(9,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_507⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_509 : Win 11 1 (8,1) (9,3) (10,0) := by
  refine ⟨(8,1),(9,0),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_510 : Win 11 2 (7,2) (9,3) (10,1) := by
  refine ⟨(8,1),(9,3),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_509⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_511 : Win 11 3 (7,2) (6,6) (9,1) := by
  refine ⟨(7,2),(9,3),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_510⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_508⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_506⟩

lemma cert_512 : Win 11 1 (8,1) (6,6) (10,0) := by
  refine ⟨(8,1),(10,2),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_513 : Win 11 2 (7,2) (6,6) (10,1) := by
  refine ⟨(8,1),(6,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,0),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_512⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_514 : Win 11 1 (8,3) (6,6) (10,4) := by
  refine ⟨(8,3),(10,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_515 : Win 11 2 (7,2) (6,6) (10,3) := by
  refine ⟨(8,3),(6,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_514⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_516 : Win 11 4 (6,2) (6,6) (9,2) := by
  refine ⟨(7,2),(6,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,1),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_511⟩
    · exact ⟨by decide,win_mono (by decide) cert_515⟩
    · exact ⟨by decide,win_mono (by decide) cert_513⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_517 : Win 11 5 (6,2) (6,6) (7,4) := by
  refine ⟨(7,2),(6,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(8,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_497⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_518 : Win 11 2 (7,3) (6,6) (10,3) := by
  refine ⟨(8,3),(6,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_514⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_519 : Win 11 3 (7,3) (6,6) (10,4) := by
  refine ⟨(7,3),(9,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_194⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_520 : Win 11 4 (7,3) (6,6) (8,5) := by
  refine ⟨(8,3),(6,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_496⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_521 : Win 11 1 (8,4) (6,6) (10,4) := by
  refine ⟨(8,4),(10,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_522 : Win 11 2 (7,3) (6,6) (10,5) := by
  refine ⟨(8,4),(6,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_521⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_523 : Win 11 5 (6,2) (6,6) (9,4) := by
  refine ⟨(7,3),(6,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_519⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_200⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_522⟩
    · exact ⟨by decide,win_mono (by decide) cert_518⟩
    · exact ⟨by decide,win_mono (by decide) cert_520⟩
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_524 : Win 11 6 (5,1) (6,6) (8,3) := by
  refine ⟨(6,2),(6,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(8,2),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_504⟩
    · exact ⟨by decide,win_mono (by decide) cert_523⟩
    · exact ⟨by decide,win_mono (by decide) cert_516⟩
    · exact ⟨by decide,win_mono (by decide) cert_517⟩
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_525 : Win 11 5 (6,2) (6,6) (9,5) := by
  refine ⟨(7,3),(6,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_522⟩
    · exact ⟨by decide,win_mono (by decide) cert_520⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_196⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_519⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_526 : Win 11 6 (5,1) (6,6) (8,5) := by
  refine ⟨(6,2),(6,6),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(7,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_525⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_523⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_517⟩

lemma cert_527 : Win 11 8 (5,1) (5,7) (7,4) := by
  refine ⟨(5,1),(6,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(7,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_499⟩
    · exact ⟨by decide,win_mono (by decide) cert_526⟩
    · exact ⟨by decide,win_mono (by decide) cert_524⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_528 : Win 11 6 (6,2) (5,7) (8,5) := by
  refine ⟨(6,2),(6,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(7,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_525⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_523⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_517⟩

lemma cert_529 : Win 11 1 (8,4) (7,7) (10,5) := by
  refine ⟨(8,4),(9,5),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_530 : Win 11 2 (8,4) (7,7) (10,6) := by
  refine ⟨(8,5),(7,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_473⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_531 : Win 11 3 (8,4) (6,7) (9,6) := by
  refine ⟨(8,4),(7,7),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_530⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_529⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_532 : Win 11 4 (7,3) (6,7) (8,6) := by
  refine ⟨(8,4),(6,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,6),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_531⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_533 : Win 11 5 (6,2) (6,7) (7,5) := by
  refine ⟨(7,3),(6,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(8,6),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_532⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_534 : Win 11 6 (6,2) (6,7) (9,5) := by
  refine ⟨(6,2),(7,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(8,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_400⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_398⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_397⟩

lemma cert_535 : Win 11 4 (7,3) (6,7) (9,5) := by
  refine ⟨(7,3),(7,6),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_199⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_197⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_536 : Win 11 2 (7,3) (9,7) (10,4) := by
  refine ⟨(8,4),(9,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,3),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_468⟩
    · exact ⟨by decide,win_mono (by decide) cert_467⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_537 : Win 11 3 (7,3) (6,7) (10,5) := by
  refine ⟨(7,3),(9,7),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(10,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_536⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_538 : Win 11 1 (8,4) (6,7) (10,5) := by
  refine ⟨(8,4),(10,7),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_539 : Win 11 4 (7,3) (6,7) (10,6) := by
  refine ⟨(8,4),(6,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(10,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exact ⟨by decide,win_mono (by decide) cert_531⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_538⟩
    · norm_num [BMove,OnBoard,KAdj] at hc
    · norm_num [BMove,OnBoard,KAdj] at hc
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · norm_num [BMove,OnBoard,KAdj] at hc

lemma cert_540 : Win 11 5 (6,2) (6,7) (9,6) := by
  refine ⟨(7,3),(6,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(9,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_539⟩
    · exact ⟨by decide,win_mono (by decide) cert_532⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_535⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,4,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_537⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_541 : Win 11 7 (6,2) (5,7) (8,6) := by
  refine ⟨(6,2),(6,7),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · right; refine ⟨(7,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_540⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_534⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_533⟩

lemma cert_542 : Win 11 8 (5,1) (5,7) (7,6) := by
  refine ⟨(6,2),(5,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(6,5),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_541⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_528⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,0),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_478⟩

lemma cert_543 : Win 11 9 (4,0) (5,7) (6,5) := by
  refine ⟨(5,1),(5,7),?_,?_,?_⟩
  · exact Or.inl (by decide)
  · right; refine ⟨(6,4),?_⟩
    refine ⟨by decide,by decide,by decide,by decide,Or.inr ?_⟩
    intro h
    have hh := attacked_aligned h
    norm_num [Aligned] at hh
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_479⟩
    · exact ⟨by decide,win_mono (by decide) cert_542⟩
    · exact ⟨by decide,win_mono (by decide) cert_527⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega

lemma cert_544 : Win 11 10 (4,0) (0,2) (5,5) := by
  refine ⟨(4,0),(5,7),?_,?_,?_⟩
  · refine Or.inr ⟨rfl,by decide,by decide,by decide,?_⟩
    refine ⟨(1,1),by decide,5,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · left
    refine ⟨(0,-1),by decide,2,by decide,by decide,?_⟩
    intro j hj hj'
    simp only [Prod.mk.injEq]
    omega
  · intro c hc
    rcases kadj_cases hc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,win_mono (by decide) cert_543⟩
    · exact ⟨by decide,win_mono (by decide) cert_462⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(0,-1),by decide,3,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_404⟩
    · exfalso
      apply (hc.2.2.2.2.resolve_left (by decide))
      refine ⟨(-1,-1),by decide,1,by decide,by decide,?_⟩
      intro j hj hj'
      simp only [Prod.mk.injEq]
      omega
    · exact ⟨by decide,win_mono (by decide) cert_100⟩

lemma auxiliary_bound_counterexample :
    Start 11 (4,0) (0,2) (5,5) ∧ Win 11 10 (4,0) (0,2) (5,5) := by
  refine ⟨?_,cert_544⟩
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
  intro h
  have hh := attacked_aligned h
  norm_num [Aligned] at hh


lemma auxiliary_cap_lower_false :
    ¬ (∀ n k : ℕ, ∀ w q b : ℤ × ℤ, 8 < n → Start n w q b → Win n k w q b →
      kingDistance w b + 2*edgeMargin n b - 4 ≤ (k : ℤ)) := by
  intro h
  obtain ⟨hs,hw⟩ := auxiliary_bound_counterexample
  have hh := h 11 10 (4,0) (0,2) (5,5) (by decide) hs hw
  norm_num [kingDistance,edgeMargin] at hh

end OMA.S_oeis_a225551
