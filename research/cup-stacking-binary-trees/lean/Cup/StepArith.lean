/-
Step Theorem (proof.md, Theorem 7.2): the arithmetical content `Cup.StepArith` (Steps 1-4 and 6).
Step 1 (normalisation), Steps 2-3 (file StepArithB), Step 4 (integrality, via Lemma 6.1 = `Cup.rounding`),
Step 6 (the new kind distribution is within eps of uniform, using (N6)).
-/
import Cup.StepArithB
import Cup.StepArithNum
import Cup.Rounding

namespace Cup

open Finset

theorem list_filter_map_sum {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] (f : α → ℕ) :
    ((l.filter (fun a => decide (p a))).map f).sum = (l.map fun a => if p a then f a else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

theorem list_map_sum_range {α : Type} (l : List α) (d : α) (h : α → ℕ) :
    (l.map h).sum = ∑ e ∈ range l.length, h (l.getD e d) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ih]
    simp [add_comm]

/-- `Mass ≥ v0 - 3`: the class 0 has at least one object, of size at least `v0 - 3`. -/
theorem mass_lower (n0 n1 n2 n3 v0 Mass : ℕ) (hM : 0 < Mass)
    (e : n0 * (v0 + 0 - 0) + n1 * (v0 + 0 - 1) + n2 * (v0 + 0 - 2) + n3 * (v0 + 0 - 3) = Mass) :
    v0 - 3 ≤ Mass := by
  have i0 : n0 * (v0 - 3) ≤ n0 * (v0 + 0 - 0) := Nat.mul_le_mul_left _ (by omega)
  have i1 : n1 * (v0 - 3) ≤ n1 * (v0 + 0 - 1) := Nat.mul_le_mul_left _ (by omega)
  have i2 : n2 * (v0 - 3) ≤ n2 * (v0 + 0 - 2) := Nat.mul_le_mul_left _ (by omega)
  have i3 : n3 * (v0 - 3) ≤ n3 * (v0 + 0 - 3) := Nat.mul_le_mul_left _ (by omega)
  have hS : 1 ≤ n0 + n1 + n2 + n3 := by
    by_contra h
    have e0 : n0 = 0 := by omega
    have e1 : n1 = 0 := by omega
    have e2 : n2 = 0 := by omega
    have e3 : n3 = 0 := by omega
    rw [e0, e1, e2, e3] at e
    simp at e
    omega
  have h1 : v0 - 3 ≤ (n0 + n1 + n2 + n3) * (v0 - 3) := Nat.le_mul_of_pos_left _ hS
  have h2 : (n0 + n1 + n2 + n3) * (v0 - 3) = n0 * (v0 - 3) + n1 * (v0 - 3) + n2 * (v0 - 3) + n3 * (v0 - 3) := by
    ring
  linarith

/-- The arithmetic of the Step Theorem for an arbitrary data set satisfying (N1)-(N6) and `WF`. -/
theorem stepArith_core (D : StepCase) (h1 : D.N1) (h2 : D.N2) (h3 : D.N3) (h4 : D.N4) (h5 : D.N5)
    (h6 : D.N6) (hwf : D.WF) (v0 Mass : ℕ) (Nc : ℕ → ℕ → ℕ) (hv : 1002 ≤ v0) (hM : 0 < Mass)
    (hmass : ∀ c < D.m, ∑ k ∈ range 4, Nc c k * (v0 + c - k) = Mass)
    (hgood : ∀ c < D.m, KindGood (Nc c)) :
    ∃ (t : ℕ → ℕ) (x : PEdge → ℕ),
      (∑ c ∈ range D.m, t c = 2 ^ 20) ∧ (∀ c < D.m, 1 ≤ t c) ∧
      (∀ c < D.m, ∀ k < 4,
        ((D.E.filter fun e => e.c = c ∧ e.i = k).map x).sum +
          ((D.E.filter fun e => e.c' = c ∧ e.j = k).map x).sum = t c * Nc c k) ∧
      KindGood (fun j => ((D.E.filter fun e => e.j = j).map x).sum) := by
  have hMq : (0 : ℚ) < Mass := by exact_mod_cast hM
  have hvq : (1002 : ℚ) ≤ v0 := by exact_mod_cast hv
  have hv0 : (0 : ℚ) < v0 := by linarith
  -- Step 1: normalisation
  obtain ⟨g, hgdef⟩ : ∃ g : ℕ → ℕ → ℚ, g = fun c k => (Nc c k : ℚ) * v0 / Mass := ⟨_, rfl⟩
  have hg : ∀ c < D.m, ∀ k < 4, |g c k - 1 / 4| ≤ sEta := by
    intro c hc k hk
    have hm := hmass c hc
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero] at hm
    have hmq : (Nc c 0 : ℚ) * (v0 + c - 0) + Nc c 1 * (v0 + c - 1) + Nc c 2 * (v0 + c - 2)
        + Nc c 3 * (v0 + c - 3) = Mass := by
      have := congrArg (Nat.cast : ℕ → ℚ) hm
      push_cast [Nat.cast_sub (show 1 ≤ v0 + c by omega), Nat.cast_sub (show 2 ≤ v0 + c by omega),
        Nat.cast_sub (show 3 ≤ v0 + c by omega)] at this
      linarith
    have gd : ∀ k' < 4, 5000 * |4 * (Nc c k' : ℚ) - ((Nc c 0 : ℚ) + Nc c 1 + Nc c 2 + Nc c 3)|
        ≤ 4 * ((Nc c 0 : ℚ) + Nc c 1 + Nc c 2 + Nc c 3) := by
      intro k' hk'
      have := hgood c hc k' hk'
      simp only [sum_range_succ, sum_range_zero, zero_add] at this
      exact_mod_cast this
    have hc5 : (c : ℚ) ≤ 5 := by
      have : c ≤ 5 := by have := hwf.1; omega
      exact_mod_cast this
    rw [hgdef]
    exact g_bound_one (Nc c 0) (Nc c 1) (Nc c 2) (Nc c 3) (Nc c k) v0 c Mass (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hvq (Nat.cast_nonneg _) hc5 hMq hmq
      (gd 0 (by norm_num)) (gd 1 (by norm_num)) (gd 2 (by norm_num)) (gd 3 (by norm_num)) (gd k hk)
  -- Step 2: the mixing weights
  obtain ⟨tZ, hpos, heven, hsumZ, hzeta, hdelta⟩ := exists_theta D g h1 h2 h3 h4 hwf hg
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℕ → ℚ, θ = fun c => (tZ c : ℚ) / 2 ^ 20 := ⟨_, rfl⟩
  rw [← hθdef] at hdelta
  have hzeta' : ∀ c < D.m, |θ c - D.th0 c| ≤ D.zeta c := by
    intro c hc; rw [hθdef]; exact hzeta c hc
  have hθpos : ∀ c < D.m, 0 < θ c := by
    intro c hc
    rw [hθdef]
    have : (0 : ℚ) < (tZ c : ℚ) := by exact_mod_cast hpos c hc
    positivity
  have hθsum : ∑ c ∈ range D.m, θ c = 1 := by
    rw [hθdef, ← sum_div]
    have : ((∑ c ∈ range D.m, tZ c : ℤ) : ℚ) = ((2 ^ 20 : ℤ) : ℚ) := by rw [hsumZ]
    push_cast at this
    rw [this]; norm_num
  obtain ⟨t, htdef⟩ : ∃ t : ℕ → ℕ, t = fun c => (tZ c).toNat := ⟨_, rfl⟩
  have htZ : ∀ c < D.m, ((t c : ℕ) : ℤ) = tZ c := by
    intro c hc; rw [htdef]; exact Int.toNat_of_nonneg (hpos c hc).le
  have htq : ∀ c < D.m, ((t c : ℕ) : ℚ) = 2 ^ 20 * θ c := by
    intro c hc
    have : (((t c : ℕ) : ℤ) : ℚ) = (tZ c : ℚ) := by rw [htZ c hc]
    rw [hθdef]
    push_cast at this
    rw [this]; ring
  -- Step 3: the real pairing is non-negative
  have hxh := xh_nonneg D g h4 h5 hg θ hzeta'
  have hYt := Yt_lower D g hg θ (fun c hc => (hθpos c hc).le) hθsum
  have hq : (0 : ℚ) < 1 - 4 * sEta := by norm_num [sEta, sGam, sEps, sV]
  -- Step 4: integrality
  obtain ⟨G, hGdef⟩ : ∃ G : ℚ, G = (Mass : ℚ) * 2 ^ 20 / v0 := ⟨_, rfl⟩
  have hG0 : 0 < G := by rw [hGdef]; positivity
  have hY : ∀ c < D.m, ∀ k, ((t c * Nc c k : ℕ) : ℚ) = G * (θ c * g c k) := by
    intro c hc k
    rw [Nat.cast_mul, htq c hc, hGdef, hgdef]
    field_simp
  have hed : ∀ e : Fin D.nE, (D.ed e).c < D.m ∧ (D.ed e).i < 4 ∧ (D.ed e).c' < D.m ∧ (D.ed e).j < 4 :=
    fun e => hwf.2.2.1 _ (D.ed_mem e e.2)
  let s : Fin D.nE → Fin D.m × Fin 4 := fun e => (⟨(D.ed e).c, (hed e).1⟩, ⟨(D.ed e).i, (hed e).2.1⟩)
  let tt : Fin D.nE → Fin D.m × Fin 4 := fun e => (⟨(D.ed e).c', (hed e).2.2.1⟩, ⟨(D.ed e).j, (hed e).2.2.2⟩)
  have hinc : ∀ (a : Fin D.m × Fin 4) (e : Fin D.nE),
      (((if s e = a then 1 else 0) + (if tt e = a then 1 else 0) : ℕ) : ℚ) = D.A a.1 a.2 e := by
    intro a e
    simp only [StepCase.A, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, s, tt,
      Prod.ext_iff, Fin.ext_iff]
  have hYeven : ∀ a : Fin D.m × Fin 4, Even (t a.1 * Nc a.1 a.2) := by
    intro a
    have : Even ((t a.1 : ℕ) : ℤ) := by rw [htZ _ a.1.2]; exact heven _
    exact ((Int.even_coe_nat _).mp this).mul_right _
  obtain ⟨x, hx, hxb⟩ := rounding s tt (fun a => t a.1 * Nc a.1 a.2) hYeven
    (fun e => G * xh D g θ e) (fun e => mul_nonneg hG0.le (hxh e e.2))
    (by
      intro a
      have e1 : ∑ e : Fin D.nE, (((if s e = a then 1 else 0) + (if tt e = a then 1 else 0) : ℕ) : ℚ)
            * (G * xh D g θ e)
          = ∑ e ∈ range D.nE, D.A a.1 a.2 e * (G * xh D g θ e) := by
        rw [Finset.sum_range (fun e => D.A a.1 a.2 e * (G * xh D g θ e))]
        exact sum_congr rfl fun e _ => by rw [hinc a e]
      rw [e1]
      have e2 : ∑ e ∈ range D.nE, D.A a.1 a.2 e * (G * xh D g θ e)
          = G * ∑ e ∈ range D.nE, D.A a.1 a.2 e * xh D g θ e := by
        rw [mul_sum]; exact sum_congr rfl fun e _ => by ring
      rw [e2, A_xh D g h1 θ a.1 a.2 a.1.2 a.2.2]
      exact (hY a.1 a.1.2 a.2).symm)
  -- back to functions on ℕ and on `PEdge`
  obtain ⟨xN, hxN⟩ : ∃ xN : ℕ → ℕ, xN = fun e => if h : e < D.nE then x ⟨e, h⟩ else 0 := ⟨_, rfl⟩
  have hxNe : ∀ e : Fin D.nE, xN e = x e := by
    intro e; rw [hxN]; simp
  obtain ⟨xP, hxPdef⟩ : ∃ xP : PEdge → ℕ, xP = fun p => xN (D.E.idxOf p) := ⟨_, rfl⟩
  have hxP : ∀ e < D.nE, xP (D.ed e) = xN e := by
    intro e he
    rw [hxPdef]
    show xN (D.E.idxOf (D.E.getD e ⟨0, 0, 0, 0⟩)) = xN e
    have he' : e < D.E.length := he
    rw [List.getD_eq_getElem _ _ he']
    exact congrArg xN (hwf.2.1.idxOf_getElem e he')
  have hconv : ∀ (p : PEdge → Prop) [DecidablePred p],
      ((D.E.filter (fun e => decide (p e))).map xP).sum
        = ∑ e ∈ range D.nE, if p (D.ed e) then xN e else 0 := by
    intro p _
    rw [list_filter_map_sum, list_map_sum_range _ (⟨0, 0, 0, 0⟩ : PEdge)]
    refine sum_congr rfl fun e he => ?_
    show (if p (D.ed e) then xP (D.ed e) else 0) = _
    rw [hxP e (mem_range.mp he)]
  have hnode : ∀ c (hc : c < D.m) k (hk : k < 4),
      ∑ e ∈ range D.nE, ((if (D.ed e).c = c ∧ (D.ed e).i = k then 1 else 0)
        + (if (D.ed e).c' = c ∧ (D.ed e).j = k then 1 else 0)) * xN e = t c * Nc c k := by
    intro c hc k hk
    have := hx (⟨c, hc⟩, ⟨k, hk⟩)
    rw [← this, Finset.sum_range (fun e => ((if (D.ed e).c = c ∧ (D.ed e).i = k then 1 else 0)
        + (if (D.ed e).c' = c ∧ (D.ed e).j = k then 1 else 0)) * xN e)]
    refine sum_congr rfl fun e _ => ?_
    rw [hxNe e]
    simp only [s, tt, Prod.ext_iff, Fin.ext_iff]
  have hnodeQ : ∀ c (hc : c < D.m) k (hk : k < 4),
      ∑ e ∈ range D.nE, D.A c k e * (xN e : ℚ) = G * (θ c * g c k) := by
    intro c hc k hk
    rw [← hY c hc k, ← hnode c hc k hk]
    push_cast
    exact sum_congr rfl fun e _ => by simp only [StepCase.A]
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ, F = fun j => ((D.E.filter fun e => e.j = j).map xP).sum := ⟨_, rfl⟩
  have hFq : ∀ j, (F j : ℚ) = ∑ e ∈ range D.nE, D.Bm j e * (xN e : ℚ) := by
    intro j
    rw [hF]
    show (((D.E.filter fun e => decide (e.j = j)).map xP).sum : ℚ) = _
    rw [hconv (fun e => e.j = j)]
    push_cast
    refine sum_congr rfl fun e _ => ?_
    unfold StepCase.Bm
    split_ifs <;> simp
  refine ⟨t, xP, ?_, ?_, ?_, ?_⟩
  · have e1 : ∑ c ∈ range D.m, ((t c : ℕ) : ℤ) = ∑ c ∈ range D.m, tZ c :=
      sum_congr rfl fun c hc => htZ c (mem_range.mp hc)
    have : ((∑ c ∈ range D.m, t c : ℕ) : ℤ) = 2 ^ 20 := by
      rw [Nat.cast_sum, e1, hsumZ]
    exact_mod_cast this
  · intro c hc
    have := hpos c hc
    have h' := htZ c hc
    omega
  · intro c hc k hk
    show ((D.E.filter fun e => decide (e.c = c ∧ e.i = k)).map xP).sum
      + ((D.E.filter fun e => decide (e.c' = c ∧ e.j = k)).map xP).sum = t c * Nc c k
    rw [hconv (fun e => e.c = c ∧ e.i = k), hconv (fun e => e.c' = c ∧ e.j = k), ← sum_add_distrib,
      ← hnode c hc k hk]
    refine sum_congr rfl fun e _ => ?_
    split_ifs <;> simp <;> omega
  · -- Step 6: the new state is good
    rw [← hF]
    have hFtot : ∑ j ∈ range 4, (F j : ℚ) = ∑ e ∈ range D.nE, (xN e : ℚ) := by
      rw [← B_colsum D hwf]
      exact sum_congr rfl fun j _ => hFq j
    have h2x : 2 * ∑ e ∈ range D.nE, (xN e : ℚ) = G * Yt D g θ := by
      rw [← A_colsum D hwf, Yt, mul_sum]
      refine sum_congr rfl fun c hc => ?_
      rw [s1, mul_sum, mul_sum]
      exact sum_congr rfl fun k hk => hnodeQ c (mem_range.mp hc) k (mem_range.mp hk)
    have hdev : ∀ j, |(F j : ℚ) - G * (Yt D g θ / 8 + delta D g θ j)| ≤ 2 * D.nE := by
      intro j
      rw [hFq j, ← B_xh D g θ j, mul_sum, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ e ∈ range D.nE, |D.Bm j e * (xN e : ℚ) - G * (D.Bm j e * xh D g θ e)| ≤ 2 := by
        intro e he
        have hb := hxb ⟨e, mem_range.mp he⟩
        rw [← hxNe ⟨e, mem_range.mp he⟩] at hb
        have e' : D.Bm j e * (xN e : ℚ) - G * (D.Bm j e * xh D g θ e)
            = D.Bm j e * ((xN e : ℚ) - G * xh D g θ e) := by ring
        rw [e', abs_mul]
        have hB : |D.Bm j e| ≤ 1 := by
          unfold StepCase.Bm; split_ifs <;> simp
        calc |D.Bm j e| * |(xN e : ℚ) - G * xh D g θ e|
            ≤ 1 * 2 := mul_le_mul hB hb (abs_nonneg _) (by norm_num)
          _ = 2 := by norm_num
      refine (sum_le_sum this).trans (le_of_eq ?_)
      simp [mul_comm]
    -- G ≥ 2^N (1 - 3/V)
    have hm0 : 0 < D.m := by
      rcases Nat.eq_zero_or_pos D.m with h | h
      · have := h4.2.1; rw [h] at this; simp at this
      · exact h
    have hMass3 : (v0 : ℚ) - 3 ≤ Mass := by
      have hm := hmass 0 hm0
      simp only [sum_range_succ, sum_range_zero, zero_add] at hm
      have := mass_lower _ _ _ _ v0 Mass hM hm
      have h' : ((v0 - 3 : ℕ) : ℚ) ≤ (Mass : ℚ) := by exact_mod_cast this
      rwa [Nat.cast_sub (by omega)] at h'
    obtain ⟨Gm, hGm⟩ : ∃ Gm : ℚ, Gm = 2 ^ sN * (1 - 3 / sV) := ⟨_, rfl⟩
    have hGm0 : 0 < Gm := by rw [hGm]; norm_num [sN, sV]
    have hGG : Gm ≤ G := by
      rw [hGdef, hGm, le_div_iff₀ hv0]
      norm_num [sN, sV]
      linarith
    have h6' : 4 * D.kM * (1 / 2 ^ sN) + 4 * (D.nE : ℚ) / Gm ≤ sEps * (1 - 4 * sEta) := by
      have := mul_le_mul_of_nonneg_right h6 hq.le
      have e : (4 * D.kM * (1 / 2 ^ sN) / (1 - 4 * sEta)
          + 4 * (D.nE : ℚ) / (2 ^ sN * (1 - 3 / sV) * (1 - 4 * sEta))) * (1 - 4 * sEta)
          = 4 * D.kM * (1 / 2 ^ sN) + 4 * (D.nE : ℚ) / Gm := by
        rw [hGm]
        have hne : (1 - 4 * sEta) ≠ 0 := hq.ne'
        have hne2 : (2 : ℚ) ^ sN * (1 - 3 / sV) ≠ 0 := by rw [← hGm]; exact hGm0.ne'
        field_simp
      rwa [e] at this
    have hnE0 : (0 : ℚ) ≤ 4 * (D.nE : ℚ) / Gm := by positivity
    have i1 : G * (4 * D.kM * (1 / 2 ^ sN) + 4 * (D.nE : ℚ) / Gm) ≤ G * (sEps * (1 - 4 * sEta)) :=
      mul_le_mul_of_nonneg_left h6' hG0.le
    have i2 : G * (sEps * (1 - 4 * sEta)) ≤ G * (sEps * Yt D g θ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYt (by norm_num [sEps])) hG0.le
    have i3 : 4 * (D.nE : ℚ) ≤ G * (4 * (D.nE : ℚ) / Gm) := by
      have := mul_le_mul_of_nonneg_left hGG hnE0
      rw [div_mul_cancel₀ _ hGm0.ne'] at this
      linarith
    have hkM := D.kM_nonneg
    intro j hj
    have hd := abs_le.mp (hdev j)
    have hδ := abs_le.mp (hdelta j hj)
    have hGδ1 : G * delta D g θ j ≤ G * (2 * D.kM / 2 ^ 20) := mul_le_mul_of_nonneg_left hδ.2 hG0.le
    have hGδ2 : G * (-(2 * D.kM / 2 ^ 20)) ≤ G * delta D g θ j := mul_le_mul_of_nonneg_left hδ.1 hG0.le
    have hsN : (1 : ℚ) / 2 ^ sN = 1 / 2 ^ 20 := by norm_num [sN]
    rw [hsN] at i1
    have hsE : sEps = 1 / 5000 := rfl
    rw [hsE] at i1 i2
    have key : 5000 * |4 * (F j : ℚ) - ∑ k' ∈ range 4, (F k' : ℚ)| ≤ 4 * ∑ k' ∈ range 4, (F k' : ℚ) := by
      rw [hFtot]
      have hb : |4 * (F j : ℚ) - ∑ e ∈ range D.nE, (xN e : ℚ)|
          ≤ 8 * D.nE + G * (8 * D.kM / 2 ^ 20) := by
        rw [abs_le]; constructor <;> linarith
      linarith
    exact_mod_cast key

/-- The arithmetical content of the Step Theorem (proof.md, Theorem 7.2, Steps 1-4 and 6). -/
theorem stepArith : StepArith := by
  intro r v0 Mass Nc hr hv _ hM hmass hgood
  interval_cases r
  · exact stepArith_core (stepCase 0) N1_case0 N2_case0 N3_case0 N4_case0 N5_case0 N6_case0 WF_case0
      v0 Mass Nc hv hM hmass hgood
  · exact stepArith_core (stepCase 1) N1_case1 N2_case1 N3_case1 N4_case1 N5_case1 N6_case1 WF_case1
      v0 Mass Nc hv hM hmass hgood
  · exact stepArith_core (stepCase 2) N1_case2 N2_case2 N3_case2 N4_case2 N5_case2 N6_case2 WF_case2
      v0 Mass Nc hv hM hmass hgood
  · exact stepArith_core (stepCase 3) N1_case3 N2_case3 N3_case3 N4_case3 N5_case3 N6_case3 WF_case3
      v0 Mass Nc hv hM hmass hgood

#print axioms stepArith_core
#print axioms stepArith

end Cup
