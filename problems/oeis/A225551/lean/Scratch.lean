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

end OMA.S_oeis_a225551
