import Hyperbola

open EuclideanGeometry Finset CircumradiusBarrier HyperbolaBarrier
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
namespace HyperbolaFive

abbrev paramZ (i : Fin 37) : ℤ := if i.val < 5 then -((i.val : ℤ)+2) else (i.val : ℤ)-3

lemma paramZ_inj : Function.Injective paramZ := by decide
lemma paramZ_abs : ∀ i : Fin 37, 1 < |paramZ i| := by decide

noncomputable def param (i : Fin 37) : ℝ := paramZ i
noncomputable def indexed (i : Fin 37) : ℝ² := point (param i)

lemma param_inj : Function.Injective param := by
  intro i j h
  apply paramZ_inj
  change (paramZ i : ℝ) = (paramZ j : ℝ) at h
  exact_mod_cast h

lemma param_abs (i : Fin 37) : 1 < |param i| := by
  have h := paramZ_abs i
  change (1:ℝ) < |(paramZ i : ℝ)|
  exact_mod_cast h

lemma param_ne_zero (i : Fin 37) : param i ≠ 0 := by
  intro h
  have hh := param_abs i
  rw [h,abs_zero] at hh
  norm_num at hh

noncomputable def X : Finset ℝ² := Finset.univ.image indexed

lemma X_card : X.card = 37 := by
  change (Finset.univ.image (point ∘ param)).card = 37
  rw [Finset.card_image_of_injective _ (point_injective.comp param_inj)]
  decide

open scoped Classical
noncomputable section

lemma X_nontrilinear :
    ∀ u ∈ X, ∀ v ∈ X, ∀ w ∈ X,
      u ≠ v → v ≠ w → u ≠ w → ¬ Collinear ℝ ({u,v,w} : Set ℝ²) := by
  intro u hu v hv w hw huv hvw huw
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
  apply not_collinear _ _ _ (param_ne_zero i) (param_ne_zero j) (param_ne_zero k)
  · exact fun h => huv (congrArg point h)
  · exact fun h => huw (congrArg point h)
  · exact fun h => hvw (congrArg point h)

lemma product_ne_one (i j k l : Fin 37) : param i * param j * param k * param l ≠ 1 := by
  have hi := param_abs i
  have hj := param_abs j
  have hk := param_abs k
  have hl := param_abs l
  have h1 : 1 < |param i| * |param j| := by nlinarith
  have h2 : 1 < |param i| * |param j| * |param k| := by nlinarith
  have h3 : 1 < |param i| * |param j| * |param k| * |param l| := by nlinarith
  intro h
  rw [← abs_mul,← abs_mul,← abs_mul,h,abs_one] at h3
  exact (lt_irrefl _ h3)

lemma X_no_four_concyclic :
    ∀ T ⊆ (X : Set ℝ²), T.ncard = 4 → ¬ Cospherical T := by
  intro T hT h4 hcos
  have hf : T.Finite := X.finite_toSet.subset hT
  have hc : hf.toFinset.card = 4 := by
    rw [← Set.ncard_coe_finset,hf.coe_toFinset]
    exact h4
  obtain ⟨u,v,w,z,huv,huw,huz,hvw,hvz,hwz,heq⟩ := Finset.card_eq_four.mp hc
  have hmem (p : ℝ²) (hp : p ∈ ({u,v,w,z} : Finset ℝ²)) : p ∈ X := by
    apply hT
    rw [← heq] at hp
    exact hf.mem_toFinset.mp hp
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hmem u (by simp))
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hmem v (by simp))
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (hmem w (by simp))
  obtain ⟨l, _, hl⟩ := Finset.mem_image.mp (hmem z (by simp))
  have hcos' : Cospherical ({indexed i,indexed j,indexed k,indexed l} : Set ℝ²) := by
    convert hcos using 1
    rw [hi,hj,hk,hl]
    have hh : (hf.toFinset : Set ℝ²) = T := hf.coe_toFinset
    rw [heq] at hh
    simpa using hh
  apply not_cospherical _ _ _ _ (param_ne_zero i) (param_ne_zero j) (param_ne_zero k)
    (param_ne_zero l) _ _ _ _ _ _ (product_ne_one i j k l) hcos'
  · exact fun h => huv (hi.symm.trans ((congrArg point h).trans hj))
  · exact fun h => huw (hi.symm.trans ((congrArg point h).trans hk))
  · exact fun h => huz (hi.symm.trans ((congrArg point h).trans hl))
  · exact fun h => hvw (hj.symm.trans ((congrArg point h).trans hk))
  · exact fun h => hvz (hj.symm.trans ((congrArg point h).trans hl))
  · exact fun h => hwz (hk.symm.trans ((congrArg point h).trans hl))

noncomputable def bad4 : Finset (Finset ℝ²) :=
  (X.powersetCard 4).filter fun D => ∃ T ∈ D.powersetCard 3, ∃ U ∈ D.powersetCard 3,
    T ≠ U ∧ ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r

lemma pair_forces_bad4 {D : Finset ℝ²} {a : ℝ}
    (ha : a ≠ 0) (hD : D ∈ X.powersetCard 4)
    (hpair : {point a,point (-a)} ⊆ D) : D ∈ bad4 := by
  let E : Finset ℝ² := {point a,point (-a)}
  have hne : point a ≠ point (-a) := by
    intro h
    have hh := point_injective h
    apply ha
    linarith
  have hE : E.card = 2 := Finset.card_pair hne
  have hDiff : (D \ E).card = 2 := by
    rw [card_sdiff_of_subset hpair]
    change D.card - E.card = 2
    rw [(mem_powersetCard.mp hD).2,hE]
  obtain ⟨u,v,huv,hdiff⟩ := Finset.card_eq_two.mp hDiff
  have hu : u ∈ D \ E := by rw [hdiff]; simp
  have hv : v ∈ D \ E := by rw [hdiff]; simp
  have huD := (mem_sdiff.mp hu).1
  have hvD := (mem_sdiff.mp hv).1
  have huE := (mem_sdiff.mp hu).2
  have hvE := (mem_sdiff.mp hv).2
  have huA : u ≠ point a := fun h => huE (by simp [E,h])
  have huN : u ≠ point (-a) := fun h => huE (by simp [E,h])
  have hvA : v ≠ point a := fun h => hvE (by simp [E,h])
  have hvN : v ≠ point (-a) := fun h => hvE (by simp [E,h])
  have hDX := (mem_powersetCard.mp hD).1
  obtain ⟨i,_,hi⟩ := mem_image.mp (hDX huD)
  obtain ⟨j,_,hj⟩ := mem_image.mp (hDX hvD)
  obtain ⟨r,hr,hr'⟩ := opposite_triples (param i) (param j) a
    (param_ne_zero i) (param_ne_zero j) ha
  change OnCircleOfRadius {indexed i,indexed j,point a} r at hr
  change OnCircleOfRadius {indexed i,indexed j,point (-a)} r at hr'
  rw [hi,hj] at hr hr'
  apply mem_filter.mpr
  refine ⟨hD,{u,v,point a},?_,{u,v,point (-a)},?_,?_,r,hr,hr'⟩
  · apply mem_powersetCard.mpr
    exact ⟨by simpa [insert_subset_iff] using ⟨huD,hvD,hpair (by simp)⟩,
      by simp [huv,huA,hvA]⟩
  · apply mem_powersetCard.mpr
    exact ⟨by simpa [insert_subset_iff] using ⟨huD,hvD,hpair (by simp)⟩,
      by simp [huv,huN,hvN]⟩
  · intro heq
    have hm : point a ∈ ({u,v,point (-a)} : Finset ℝ²) := heq ▸ (by simp)
    simp [huA.symm,hvA.symm,hne] at hm

noncomputable def P : Finset ℝ² := {point 2,point (-2)}
noncomputable def Q : Finset ℝ² := {point 3,point (-3)}
noncomputable def extensions (E : Finset ℝ²) : Finset (Finset ℝ²) :=
  (X.powersetCard 4).filter (E ⊆ ·)

lemma P_card : P.card = 2 := by norm_num [P,point,pt]
lemma Q_card : Q.card = 2 := by norm_num [Q,point,pt]
lemma PQ_card : (P ∪ Q).card = 4 := by norm_num [P,Q,point,pt]

lemma P_subset : P ⊆ X := by
  intro p hp
  simp only [P,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact mem_image.mpr ⟨5,by simp,by norm_num [indexed,param,paramZ,Fin.ext_iff]⟩
  · exact mem_image.mpr ⟨0,by simp,by norm_num [indexed,param,paramZ,Fin.ext_iff]⟩

lemma Q_subset : Q ⊆ X := by
  intro p hp
  simp only [Q,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact mem_image.mpr ⟨6,by simp,by norm_num [indexed,param,paramZ,Fin.ext_iff]⟩
  · exact mem_image.mpr ⟨1,by simp,by norm_num [indexed,param,paramZ,Fin.ext_iff]⟩

lemma extensions_card {E : Finset ℝ²} (hE : E ⊆ X) (h2 : E.card = 2) :
    (extensions E).card = 595 := by
  rw [extensions,card_filter_powersetCard_subset E X 4 hE (by omega),X_card,h2]
  decide

lemma extensions_inter : extensions P ∩ extensions Q = extensions (P ∪ Q) := by
  ext D
  simp only [extensions,mem_inter,mem_filter,union_subset_iff]
  tauto

lemma extensions_inter_card : (extensions P ∩ extensions Q).card = 1 := by
  rw [extensions_inter,extensions,
    card_filter_powersetCard_subset (P ∪ Q) X 4 (union_subset P_subset Q_subset) (by rw [PQ_card]),
    X_card,PQ_card]
  decide

lemma extensions_union_card : (extensions P ∪ extensions Q).card = 1189 := by
  have h := card_union_add_card_inter (extensions P) (extensions Q)
  rw [extensions_card P_subset P_card,extensions_card Q_subset Q_card,extensions_inter_card] at h
  omega

lemma bad4_lower : 1189 ≤ bad4.card := by
  have hsub : extensions P ∪ extensions Q ⊆ bad4 := by
    intro D hD
    rcases mem_union.mp hD with hD | hD
    · obtain ⟨hd,hp⟩ := mem_filter.mp hD
      exact pair_forces_bad4 (by norm_num : (2:ℝ) ≠ 0) hd hp
    · obtain ⟨hd,hp⟩ := mem_filter.mp hD
      exact pair_forces_bad4 (by norm_num : (3:ℝ) ≠ 0) hd hp
  simpa [extensions_union_card] using card_le_card hsub

#print axioms X_card
#print axioms X_nontrilinear
#print axioms X_no_four_concyclic
#print axioms bad4_lower
end
end HyperbolaFive
