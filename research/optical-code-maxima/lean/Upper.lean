import Singleton

namespace OOC
open Finset
variable {v k m : ℕ} {A : Word v} {x : ℕ → ZMod v}

structure Labels (A : Word v) (k : ℕ) (x : ℕ → ZMod v) : Prop where
  mem : ∀ i, i < k → x i ∈ A
  inj : ∀ i j, i < k → j < k → x i = x j → i = j
  onto : ∀ a ∈ A, ∃ i, i < k ∧ x i = a

theorem label (wt : A.card = k) (hk : 2 ≤ k) {r} (hr : r ∈ A.offDiag) :
    ∃ x : ℕ → ZMod v, Labels A k x ∧ (x 0,x 1) = r := by
  obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hr
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  let a : A := ⟨r.1,ha⟩
  let b : A := ⟨r.2,hb⟩
  let E := (equivFinOfCardEq wt).symm
  let F := (Equiv.swap i (E.symm a)).trans E
  have f : F i = a := by simp [F]
  have ni : i ≠ F.symm b := by
    intro h
    have : a = b := by rw [← f,h,Equiv.apply_symm_apply]
    exact hne (congrArg Subtype.val this)
  let H := (Equiv.swap j (F.symm b)).trans F
  have hi : H i = a := by
    rw [show H i = F ((Equiv.swap j (F.symm b)) i) from rfl,
      Equiv.swap_apply_of_ne_of_ne (by simp [i,j]) ni,f]
  have hj : H j = b := by simp [H]
  let x : ℕ → ZMod v := fun n => if h : n < k then (H ⟨n,h⟩).val else 0
  have hx (u : Fin k) : x u.val = (H u).val := by simp [x]
  refine ⟨x,⟨?_,?_,?_⟩,?_⟩
  · intro u hu
    rw [hx ⟨u,hu⟩]
    exact (H _).property
  · intro u w hu hw e
    rw [hx ⟨u,hu⟩,hx ⟨w,hw⟩] at e
    exact congrArg Fin.val (H.injective (Subtype.ext e))
  · intro u hu
    let y : A := ⟨u,hu⟩
    exact ⟨_,(H.symm y).isLt,by rw [hx,H.apply_symm_apply]⟩
  · change (x i.val,x j.val) = r
    rw [hx,hx,hi,hj]

theorem Labels.off (L : Labels A k x) {a b} (ha : a < k) (hb : b < k) (ne : a ≠ b) :
    (x a,x b) ∈ A.offDiag :=
  mem_offDiag.mpr ⟨L.mem a ha,L.mem b hb,fun h => ne (L.inj a b ha hb h)⟩

theorem uniqueQ (L : Labels A k x) (au : Auto A) {q r}
    (hq : RealQ k x q) (hr : RealQ k x r) (ea : q.a = r.a) (eb : q.b = r.b) :
    q = r := by
  obtain ⟨a,b,c,d,ab,cd,ac,_⟩ := form_iff.mp hq.1
  obtain ⟨_,_,u,w,_,uw,au',_⟩ := form_iff.mp hr.1
  have h0 := L.off a b ab
  have n1 : (x q.a,x q.b) ≠ (x q.c,x q.d) :=
    fun h => ac (L.inj _ _ a c (congrArg Prod.fst h))
  have n2 : (x q.a,x q.b) ≠ (x r.c,x r.d) := by
    rw [ea]
    exact fun h => au' (L.inj _ _ (ea ▸ a) u (congrArg Prod.fst h))
  have h1 : (x q.c,x q.d) ∈ hits A A (diff (x q.a,x q.b)) :=
    mem_hits.mpr ⟨L.mem _ c,L.mem _ d,hq.2.symm⟩
  have h2 : (x r.c,x r.d) ∈ hits A A (diff (x q.a,x q.b)) := by
    rw [ea,eb]
    exact mem_hits.mpr ⟨L.mem _ u,L.mem _ w,hr.2.symm⟩
  have e := pair_forced (au _ (nonzero h0)) (hits_of_off h0) h1 h2 n1 n2
  have ec := L.inj _ _ c u (congrArg Prod.fst e)
  have ed := L.inj _ _ d w (congrArg Prod.snd e)
  cases q; cases r; simp_all only

theorem labels_mate (L : Labels A k x) {a b} (ha : a < k) (hb : b < k) (ab : a ≠ b) :
    Mate A (x a,x b) ↔ ∃ c d, RealQ k x ⟨a,b,c,d⟩ := by
  constructor
  · rintro ⟨⟨p,q⟩,hm,he,ne,rev⟩
    obtain ⟨hp,hq,pq⟩ := mem_offDiag.mp hm
    obtain ⟨c,hc,ec⟩ := L.onto _ hp
    obtain ⟨d,hd,ed⟩ := L.onto _ hq
    dsimp only at ec ed pq
    subst p; subst q
    change x c - x d = x a - x b at he
    refine ⟨c,d,form_iff.mpr ⟨ha,hb,hc,hd,ab,fun e => pq (congrArg x e),?_,?_,?_⟩,he.symm⟩
    · change a ≠ c
      intro e; subst c
      have eq : x d = x b := by linear_combination -he
      exact ne (by rw [eq])
    · change b ≠ d
      intro e; subst d
      have eq : x c = x a := by linear_combination he
      exact ne (by rw [eq])
    · change a ≠ d ∨ b ≠ c
      by_contra! h
      exact rev (by rw [h.1,h.2]; rfl)
  · rintro ⟨c,d,h⟩
    obtain ⟨_,_,hc,hd,_,cd,ac,_,hn⟩ := form_iff.mp h.1
    refine ⟨_,L.off hc hd cd,h.2.symm,?_,?_⟩
    · exact fun e => ac (L.inj _ _ ha hc (congrArg Prod.fst e.symm))
    · intro e
      exact hn.elim (fun ad => ad (L.inj _ _ ha hd (congrArg Prod.snd e.symm)))
        (fun bc => bc (L.inj _ _ hb hc (congrArg Prod.fst e.symm)))

variable [NeZero v]
theorem toGood (au : Auto A) (wt : A.card = k) (hk : 2 ≤ k ∧ k ≤ 7)
    (hm : k*(k-1)/2+1 = 2*m) (small : (supp A).card ≤ m) :
    ∃ x : ℕ → ZMod v, Good k x := by
  obtain ⟨r,hr,hh⟩ := singleton au wt hm small
  obtain ⟨x,L,rfl⟩ := label wt hk.1 (side_sub _ hr)
  refine ⟨x,hk,L.inj,uniqueQ L au,?_,?_⟩
  · intro a b ha hb ab
    rw [← labels_mate L ha hb ab,hh _ (L.off ha hb ab)]
    have iff' (i j) (a : i < k) (b : j < k) : x i = x j ↔ i = j :=
      ⟨L.inj _ _ a b,congrArg x⟩
    have z : 0 < k := by omega
    have o : 1 < k := by omega
    simp only [Exc,Prod.swap_prod_mk,ne_eq,Prod.mk.injEq,iff' a 0 ha z,iff' a 1 ha o,
      iff' b 0 hb z,iff' b 1 hb o]
    omega
  · intro g h hz
    apply small_subgroup au wt g h
    intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := L.onto _ ha
    obtain ⟨j,hj,rfl⟩ := L.onto _ hb
    linear_combination hz i hi - hz j hj

omit [NeZero v] in
theorem supports_disjoint (h : Cross A B) : Disjoint (supp A) (supp B) := by
  apply disjoint_left.mpr
  intro z ha hb
  obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨⟨c,d⟩,hq,e⟩ := mem_image.mp hb
  obtain ⟨aa,bb,ne⟩ := mem_offDiag.mp (side_sub _ hp)
  obtain ⟨cc,dd,_⟩ := mem_offDiag.mp (side_sub _ hq)
  change c-d=a-b at e
  have h1 : (a,c) ∈ hits A B (a-c) := mem_hits.mpr ⟨aa,cc,rfl⟩
  have h2 : (b,d) ∈ hits A B (a-c) := mem_hits.mpr ⟨bb,dd,by change b-d=a-c; linear_combination e⟩
  exact ne (congrArg Prod.fst (card_le_one.mp (h _) _ h1 _ h2))

theorem upperBound {vs : List ℕ} (no : Bad k vs []) (hv : v ∈ vs)
    (hk : 2 ≤ k ∧ k ≤ 7) (hm : k*(k-1)/2+1 = 2*m) {s : ℕ} (cap : v/2 < (s+1)*(m+1))
    (C : Code v) (h : Ooc k C) : C.card ≤ s := by
  have large : ∀ A ∈ C, m+1 ≤ (supp A).card := by
    intro A ha
    by_contra! hn
    obtain ⟨x,G⟩ := toGood (h.1 A ha).2 (h.1 A ha).1 hk hm (by omega)
    exact no v hv x G (by simp [Holds])
  have maxC : (C.biUnion supp).card ≤ (Icc 1 (v/2)).card := by
    apply card_le_card_of_injOn ZMod.val _ (ZMod.val_injective v).injOn
    intro z hz
    obtain ⟨A,_,hs⟩ := mem_biUnion.mp hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    exact capacity _ hp
  rw [card_biUnion (fun A ha B hb hne => supports_disjoint (h.2 A ha B hb hne)), Nat.card_Icc] at maxC
  have le := sum_le_sum large
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at le
  by_contra! hn
  have : (s+1)*(m+1) ≤ C.card*(m+1) := Nat.mul_le_mul_right (m+1) hn
  omega

end OOC
