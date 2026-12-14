namespace A264946Proof
open OMA.S_oeis_a264946

def BalancedProper (n : ℕ) (v : Fin 3 → Fin n → Fin 3) : Prop :=
  (∀ c : Fin 3, (Finset.univ.filter (fun p : Fin 3 × Fin n => v p.1 p.2 = c)).card = n) ∧
  (∀ (i : Fin 3) (j l : Fin n), (l : ℕ) = j + 1 → v i j ≠ v i l)

instance balancedProperDecidable (n : ℕ) (v : Fin 3 → Fin n → Fin 3) :
    Decidable (BalancedProper n v) := by
  unfold BalancedProper
  infer_instance

def relabel {n : ℕ} (e : Equiv.Perm (Fin 3)) (v : Fin 3 → Fin n → Fin 3) :=
  fun i j => e (v i j)

theorem balancedProper_relabel {n : ℕ} (e : Equiv.Perm (Fin 3))
    {v : Fin 3 → Fin n → Fin 3} (h : BalancedProper n v) :
    BalancedProper n (relabel e v) := by
  constructor
  · intro c
    have he : (Finset.univ.filter (fun p : Fin 3 × Fin n => relabel e v p.1 p.2 = c)) =
        Finset.univ.filter (fun p : Fin 3 × Fin n => v p.1 p.2 = e.symm c) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact e.eq_symm_apply.symm
    rw [he]
    exact h.1 (e.symm c)
  · intro i j l hlj heq
    exact h.2 i j l hlj (e.injective heq)

theorem exists_perm_first_two (x y : Fin 3) (h : x ≠ y) :
    ∃ e : Equiv.Perm (Fin 3), e 0 = x ∧ e 1 = y := by
  revert x y
  decide +kernel

theorem perm_ext_first_two (e f : Equiv.Perm (Fin 3))
    (h0 : e 0 = f 0) (h1 : e 1 = f 1) : e = f := by
  have hh : ∀ e f : Equiv.Perm (Fin 3), e 0 = f 0 → e 1 = f 1 → e = f := by
    decide +kernel
  exact hh e f h0 h1

def relabelGood {n : ℕ} (p : Equiv.Perm (Fin 3) × {v // Good n v}) :
    {v // BalancedProper n v} :=
  ⟨relabel p.1 p.2.1, balancedProper_relabel p.1 ⟨p.2.2.1, p.2.2.2.1⟩⟩

theorem relabelGood_bijective {n : ℕ} (hn : 2 ≤ n) :
    Function.Bijective (@relabelGood n) := by
  constructor
  · rintro ⟨e,v⟩ ⟨f,w⟩ h
    have heq : relabel e v.1 = relabel f w.1 := congrArg Subtype.val h
    have h0 : e 0 = f 0 := by
      have := congrFun (congrFun heq 0) (⟨0, by omega⟩ : Fin n)
      simpa only [relabel, good_first (by omega : 0 < n) v.2,
        good_first (by omega : 0 < n) w.2] using this
    have h1 : e 1 = f 1 := by
      have := congrFun (congrFun heq 0) (⟨1, by omega⟩ : Fin n)
      simpa only [relabel, good_second hn v.2, good_second hn w.2] using this
    have hef := perm_ext_first_two e f h0 h1
    subst f
    have hvw : v = w := by
      apply Subtype.ext
      funext i j
      exact e.injective (congrFun (congrFun heq i) j)
    subst w
    rfl
  · intro v
    have hne : v.1 0 ⟨0, by omega⟩ ≠ v.1 0 ⟨1, by omega⟩ :=
      v.2.2 0 ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
    obtain ⟨e,he0,he1⟩ := exists_perm_first_two _ _ hne
    have hg : Good n (relabel e.symm v.1) := by
      apply (good_iff_first_two hn _).mpr
      have hb := balancedProper_relabel e.symm v.2
      refine ⟨hb.1,hb.2,?_,?_⟩
      · simp only [relabel, ← he0, Equiv.symm_apply_apply]
      · simp only [relabel, ← he1, Equiv.symm_apply_apply]
    refine ⟨⟨e,⟨relabel e.symm v.1,hg⟩⟩,?_⟩
    apply Subtype.ext
    funext i j
    exact e.apply_symm_apply _

theorem balanced_count {n : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter (BalancedProper n)).card = 6 * a n := by
  classical
  have h := Fintype.card_congr (Equiv.ofBijective (@relabelGood n) (relabelGood_bijective hn))
  simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_subtype] at h
  norm_num at h
  unfold a
  convert h.symm using 1
  congr 2
  ext v
  simp
end A264946Proof
