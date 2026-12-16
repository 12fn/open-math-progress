import bivar
namespace PrimeCollision.ZeroGrid

open Finset Polynomial
open scoped Polynomial.Bivariate
noncomputable section

variable {n d A J m q : ℕ} {i j : ℕ × ℕ} {f : ℚ[X][Y]}

def lattice (n d A J : ℕ) : Finset (ℕ × ℕ) :=
  ((range (A*d)) ×ˢ range J).filter fun i => d ∣ xx n i

theorem lat_mem : i ∈ lattice n d A J ↔ i.1 < A*d ∧ i.2 < J ∧ d ∣ xx n i := by
  simp [lattice,and_assoc]

theorem lat_sub (ha : A*d ≤ n) (hj : J ≤ n) : lattice n d A J ⊆ square n := by
  intro i hi
  obtain ⟨h1,h2,_⟩ := lat_mem.mp hi
  exact mem_square.mpr ⟨h1.trans_le ha,h2.trans_le hj⟩

theorem lat_card (hd : 0 < d) : A*J ≤ (lattice n d A J).card := by
  let r (j : ℕ) := (d-j*n%d)%d
  have hr (j : ℕ) : r j < d := Nat.mod_lt _ hd
  have hr' (j : ℕ) : d ∣ r j + j*n := by
    apply Nat.dvd_of_mod_eq_zero
    unfold r
    rw [Nat.mod_add_mod,← Nat.add_mod_mod]
    rw [Nat.sub_add_cancel (Nat.mod_lt _ hd).le,Nat.mod_self]
  let F (i : ℕ × ℕ) := (r i.2+d*i.1,i.2)
  have h : (range A ×ˢ range J).card ≤ (lattice n d A J).card := by
    apply card_le_card_of_injOn F
    · intro i hi
      obtain ⟨hi,hj⟩ := mem_product.mp hi
      apply lat_mem.mpr
      dsimp [F,xx]
      refine ⟨?_,mem_range.mp hj,?_⟩
      · have he := Nat.mul_le_mul_left d (show i.1+1 ≤ A from mem_range.mp hi)
        rw [Nat.mul_succ,mul_comm d A] at he
        have := hr i.2
        omega
      · rw [add_right_comm]
        exact dvd_add (hr' _) (dvd_mul_right _ _)
    intro i _ j _ h
    simp only [F, Prod.mk.injEq] at h
    obtain ⟨h,hj⟩ := h
    rw [hj] at h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)) hj
  simpa using h

def deltas (n d A J : ℕ) := (lattice n d A J).offDiag.image (diff n)

theorem delta_props (ha : A*d ≤ n) (hj : J ≤ n) (hi : i ∈ deltas n d A J) :
    n < i.1+A*d ∧ i.1 < n+A*d ∧ n < i.2+J ∧ i.2 < n+J ∧
    xx n i ≡ xx n (n,n) [MOD d] := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  obtain ⟨h1,h2,_⟩ := mem_offDiag.mp hu
  obtain ⟨h1a,h1b,h1c⟩ := lat_mem.mp h1
  obtain ⟨h2a,h2b,h2c⟩ := lat_mem.mp h2
  refine ⟨by simp only [diff]; omega,by simp only [diff]; omega,
    by simp only [diff]; omega,by simp only [diff]; omega,?_⟩
  have e : diff n u + u.1 = (n,n) + u.2 := by
    ext <;> simp only [diff,Prod.fst_add,Prod.snd_add] <;> omega
  have he := congrArg (xx n) e
  rw [xx_add,xx_add] at he
  have h := congrArg (· % d) he
  rwa [Nat.add_mod,Nat.mod_eq_zero_of_dvd h1c,add_zero,Nat.mod_mod,
    Nat.add_mod,Nat.mod_eq_zero_of_dvd h2c,add_zero,Nat.mod_mod] at h



theorem deltas_card (ha : A*d ≤ n) (hj : J ≤ n) (hd : 0 < d) :
    (deltas n d A J).card ≤ 4*(A*J) := by
  let F (i : ℕ × ℕ) := ((i.1+A*d-n)/d,i.2+J-n)
  have h : (deltas n d A J).card ≤ (range (2*A) ×ˢ range (2*J)).card := by
    apply card_le_card_of_injOn F
    · intro i hi
      obtain ⟨h1,h2,h3,h4,_⟩ := delta_props ha hj hi
      simp only [F,mem_coe,mem_product,mem_range]
      rw [Nat.div_lt_iff_lt_mul hd,mul_assoc]
      constructor <;> omega
    intro i hi j hj' he
    obtain ⟨h1,h2,h3,h4,h5⟩ := delta_props ha hj hi
    obtain ⟨k1,k2,k3,k4,k5⟩ := delta_props ha hj hj'
    simp only [F,Prod.mk.injEq] at he
    have e : i.2 = j.2 := by omega
    have hcon : i.1 ≡ j.1 [MOD d] := by
      have h := h5.trans k5.symm
      unfold xx at h
      rw [e] at h
      exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) h
    have hmod : (i.1+A*d-n)%d = (j.1+A*d-n)%d := by
      apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl n)
      rw [Nat.sub_add_cancel h1.le,Nat.sub_add_cancel k1.le]
      exact hcon.add_right _
    have e₁ := Nat.div_add_mod (i.1+A*d-n) d
    have e₂ := Nat.div_add_mod (j.1+A*d-n) d
    rw [he.1,hmod] at e₁
    exact Prod.ext (by omega) e
  rw [card_product,card_range,card_range] at h
  exact h.trans_eq (by ring)

def hits (n d A J : ℕ) (f : ℚ[X][Y]) :=
  (lattice n d A J).filter fun i => f.evalEval (xx n i : ℚ) (yy n i : ℚ) = 0

theorem hits_sub (ha : A*d ≤ n) (hj : J ≤ n) : hits n d A J f ⊆ zeros n n f :=
  filter_subset_filter _ (lat_sub ha hj)

theorem hits_pair (hn : 0 < n) (ha : A*d ≤ n) (hj : J ≤ n) (hd : 0 < d)
    (hm : A*J = m*m) (hq : q.Prime) (hqn : q ∣ n) (hq2 : ¬ q ∣ 2)
    (hf : Irreducible f) (hdeg : f.natDegree ≠ 0)
    {r s : ℕ} (hr : f.coeff r ≠ 0) (hs : f.coeff s ≠ 0) (hrs : r ≠ s) :
    (hits n d A J f).card * (hits n d A J f).card - (hits n d A J f).card ≤
      8*m*m*degX f*f.natDegree := by
  have hm' : ∀ u ∈ (hits n d A J f).offDiag, diff n u ∈ deltas n d A J := by
    intro u hu
    obtain ⟨h₁,h₂,h₃⟩ := mem_offDiag.mp hu
    exact mem_image.mpr ⟨u,mem_offDiag.mpr
      ⟨(mem_filter.mp h₁).1,(mem_filter.mp h₂).1,h₃⟩,rfl⟩
  have h : (hits n d A J f).offDiag.card ≤ 2*degX f*f.natDegree*(deltas n d A J).card := by
    apply card_le_mul_card_image_of_maps_to hm'
    intro c _
    apply le_trans _ (fiber_bound hn le_rfl hq hqn hq2 hf hdeg hr hs hrs c)
    apply card_le_card
    apply filter_subset_filter
    intro u hu
    obtain ⟨h₁,h₂,h₃⟩ := mem_offDiag.mp hu
    exact mem_offDiag.mpr ⟨hits_sub ha hj h₁,hits_sub ha hj h₂,h₃⟩
  rw [offDiag_card] at h
  exact (h.trans (Nat.mul_le_mul_left _ (deltas_card ha hj hd))).trans_eq (by rw [hm]; ring)


theorem irreducible_hits (hn : 0 < n) (ha : A*d ≤ n) (hj : J ≤ n) (hd' : 0 < d)
    (hm : A*J = m*m) (hq : q.Prime) (hd : q ∣ n)
    (hq2 : ¬ q ∣ 2) (hf : Irreducible f) {R : ℕ} (hr : 0 < R) :
    R*(hits n d A J f).card ≤ (2*m+R)*(degX f + R^2*f.natDegree) := by
  by_cases h : ∀ j, f.coeff j ≠ 0 → j = f.natDegree
  · exact Nat.mul_le_mul (by omega) (((card_le_card (hits_sub ha hj)).trans (single_bound hn le_rfl hf.ne_zero h)).trans (by omega))
  push Not at h
  obtain ⟨j,hcoef,hj'⟩ := h
  have hdeg : 0 < f.natDegree := by
    have := le_of_not_gt (mt coeff_eq_zero_of_natDegree_lt hcoef)
    omega
  exact pair_arithmetic hdeg (hits_pair hn ha hj hd' hm hq hd hq2 hf hdeg.ne' hcoef
    (show f.coeff f.natDegree ≠ 0 from leadingCoeff_ne_zero.mpr hf.ne_zero) hj') hr



theorem hits_bound (hn : 0 < n) (ha : A*d ≤ n) (hj : J ≤ n) (hd' : 0 < d)
    (hm : A*J = m*m) (hq : q.Prime) (hd : q ∣ n)
    (hq2 : ¬ q ∣ 2) {R : ℕ} (hr : 0 < R) (f : ℚ[X][Y]) (hf : f ≠ 0) :
    R*(hits n d A J f).card ≤ (2*m+R)*(degX f + R^2*f.natDegree) := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ x hx =>
    have he : hits n d A J x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      exact (hx.map (evalEvalRingHom (xx n i : ℚ) (yy n i : ℚ))).ne_zero (mem_filter.mp hi).2
    simp [he]
  | h₃ a p hane hp ih =>
    have hsub : hits n d A J (p*a) ⊆ hits n d A J p ∪ hits n d A J a := by
      intro i hi
      obtain ⟨hi,hz⟩ := mem_filter.mp hi
      rw [evalEval_mul,mul_eq_zero] at hz
      exact mem_union.mpr (hz.imp (fun h => mem_filter.mpr ⟨hi,h⟩) (fun h => mem_filter.mpr ⟨hi,h⟩))
    have hu := (card_le_card hsub).trans (card_union_le _ _)
    rw [degX_mul hp.ne_zero hane,natDegree_mul hp.ne_zero hane]
    have h₁ := irreducible_hits hn ha hj hd' hm hq hd hq2 hp.irreducible hr
    have h₂ := ih hane
    exact (Nat.mul_le_mul_left R hu).trans (by rw [mul_add]; exact (Nat.add_le_add h₁ h₂).trans_eq (by ring))

theorem lattice_nonzero (hn : 0 < n) (ha : A*d ≤ n) (hj : J ≤ n) (hd' : 0 < d)
    (hm : A*J = m*m) (hq : q.Prime) (hd : q ∣ n)
    (hq2 : ¬ q ∣ 2) {R : ℕ} (hr : 0 < R) (hf : f ≠ 0)
    (hbig : (2*m+R)*(degX f + R^2*f.natDegree) < R*(m*m)) :
    ∃ i ∈ lattice n d A J, f.evalEval (xx n i : ℚ) (yy n i : ℚ) ≠ 0 := by
  by_contra! h
  have he : hits n d A J f = lattice n d A J := filter_true_of_mem h
  have hu := hits_bound hn ha hj hd' hm hq hd hq2 hr f hf
  rw [he] at hu
  rw [← hm] at hbig
  exact hbig.not_ge ((Nat.mul_le_mul_left R (lat_card hd')).trans hu)

#print axioms lattice_nonzero
end
end PrimeCollision.ZeroGrid



