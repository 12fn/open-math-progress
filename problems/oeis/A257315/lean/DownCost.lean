import Intervals
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {E : ℕ}

lemma dirty_down (hr : Regime l B) (ha : B^(l*l) ≤ A)
    (he : E*(l*l) ≤ e) (hap : A^l < p) (hpa : p ≤ A^E)
    (hk : 2 ≤ k) (hm : a (k+1) ∈ dirty e p Y) : GoesDown l A k := by
  obtain ⟨hl,hB,hc,_⟩ := hr
  have hba : B ≤ A := (Nat.le_self_pow (by positivity : l*l ≠ 0) _).trans ha
  obtain ⟨_,hd,hp,s,hs,hsl,hsd⟩ := mem_dirty.mp hm
  have hpm := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < a (k+1)) hd
  have hw := joint_spec hk
  have hbw : A < joint k := by
    by_contra! hle
    exact hap.not_ge (hpm.trans ((hc A hba).2 _ hk _ hw.2.1 hw.2.2.1 hle))
  have hE : 0 < E := by
    by_contra! he
    rw [show E = 0 by omega,pow_zero] at hpa
    have := (hc A hba).1
    omega
  have hsa : s^(l*l) ≤ A := by
    apply (Nat.pow_le_pow_iff_left hE.ne').mp
    rw [← pow_mul,mul_comm (l*l)]
    exact (Nat.pow_le_pow_right hs.pos he).trans (hsl.trans hpa)
  have hmax : (max B s)^(l*l) ≤ A := by
    rcases le_total B s with h|h
    · rwa [max_eq_right h]
    rwa [max_eq_left h]
  have hk' : 2 ≤ k+1 := by omega
  have ht := joint_spec hk'
  have hx := (a_odd_and_ge_35 (by omega : 2 ≤ k+1+1)).2
  have hnext := (Nat.le_of_dvd (by omega : 0 < a (k+1+1)) ht.2.2.2).trans
    ((hc (max B s) (le_max_left _ _)).2 _ hk' _ hs hsd (le_max_right _ _))
  rw [pow_mul] at hmax
  exact ⟨hk,hbw.trans_le (joint_le_level hl k),(level_upper l _).trans
    ((Nat.pow_le_pow_left hnext _).trans hmax)⟩

lemma down_pool (hn : ¬Perm) (hl : 2 ≤ l) (A : ℕ) :
    ∃ T : Finset ℕ, T.card ≤ downCount l A ∧
      (∀ k, GoesDown l A k → a (k+1) ∈ T) ∧ ∀ m ∈ T, 0 < m := by
  classical
  let S := (downs_finite hn hl A).toFinset
  refine ⟨S.image (fun k => a (k+1)),?_,?_,?_⟩
  · apply Finset.card_image_le.trans
    exact (Set.ncard_eq_toFinset_card _ (downs_finite hn hl A)).ge
  · exact fun k hk => Finset.mem_image.mpr ⟨k,(Set.Finite.mem_toFinset _).mpr hk,rfl⟩
  intro m hm
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hm
  have h : GoesDown l A k := (downs_finite hn hl A).mem_toFinset.mp hk
  exact (by decide : 0 < 35).trans_le ((a_odd_and_ge_35 (Nat.le_succ_of_le h.1)).2)


lemma dirty_in_pool (hr : Regime l B) (ha : B^(l*l) ≤ A) (he : E*(l*l) ≤ e)
    (hap : A^l < p) (hpa : p ≤ A^E) (hy : Reaches N p Y)
    (T : Finset ℕ) (ht : ∀ k, GoesDown l A k → a (k+1) ∈ T) :
    dirty e p Y ⊆ T := by
  intro m hm
  obtain ⟨k,hk,_,rfl⟩ := hy.sat hm
  have hl := hr.1
  have hbp : 35 < p := (hr.2.1.trans ((Nat.le_self_pow (by positivity : l*l ≠ 0) _).trans
    (ha.trans (Nat.le_self_pow (by omega : l ≠ 0) _)))).trans_lt hap
  have hpos := (mem_dirty.mp hm).2.2.1.two_le
  have hpm := Nat.le_of_dvd (by omega : 0 < a k) (mem_dirty.mp hm).2.1
  have hk3 : 3 ≤ k := by
    by_contra! hlt
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · have : a 1 = 34 := rfl
      omega
    have : a 2 = 35 := rfl
    omega
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  exact ht j (dirty_down hr ha he hap hpa (by omega) hm)


lemma down_total (hn : ¬Perm) (hr : Regime l B) (ha : B^(l*l) ≤ A) (he : E*(l*l) ≤ e)
    (P : Finset ℕ) (Y : ℕ → ℕ)
    (h : ∀ p ∈ P, A^l < p ∧ p ≤ A^E ∧ Reaches N p (Y p) ∧ Y p ≤ p^l) :
    ∑ p ∈ P, (dirty e p (Y p)).card ≤ l * downCount l A := by
  classical
  obtain ⟨Z,hZ,hz,hposZ⟩ := down_pool hn hr.1 A
  apply le_trans _ (Nat.mul_le_mul_left _ hZ)
  let D (p : ℕ) := dirty e p (Y p)
  let T (p : ℕ) := (D p).image (fun m => (m,p))
  have hd : Set.PairwiseDisjoint (↑P : Set ℕ) T := by
    intro p _ q _ hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨n,_,he⟩ := Finset.mem_image.mp hy
    exact hne (congrArg Prod.snd he.symm)
  have ht (p : ℕ) : (dirty e p (Y p)).card = (T p).card :=
    (Finset.card_image_of_injective _ (fun _ _ he => congrArg Prod.fst he)).symm
  simp_rw [ht]
  rw [← Finset.card_biUnion hd]
  have hmem (x : ℕ × ℕ) (hx : x ∈ P.biUnion T) :
      x.1 ∈ Z ∧ x.2.Prime ∧ x.2 ∣ x.1 ∧ x.1 ≤ x.2^l := by
    obtain ⟨p,hp,ht⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hb,hpa,hy,hyl⟩ := h p hp
    obtain ⟨hm',hd,_⟩ := mem_dirty.mp hm
    exact ⟨dirty_in_pool hr ha he hb hpa hy Z hz hm,hy.1,hd,hm'.trans hyl⟩
  apply Finset.card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun x hx => (hmem x hx).1)
  intro m hm
  let S := (P.biUnion T).filter (fun x => x.1 = m)
  have hinj : Set.InjOn Prod.snd (↑S : Set (ℕ × ℕ)) := by
    intro x hx y hy he
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) he
  have hpos := hposZ m hm
  rw [← Finset.card_image_of_injOn hinj]
  apply count_big_divisors hpos
  intro q hq
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
  rw [← he]
  exact (hmem _ hx).2



