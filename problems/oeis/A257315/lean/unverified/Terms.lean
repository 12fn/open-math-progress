import Factors
import ThinPath
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {l B K A q i j X Z : ℕ}

lemma Limitation.multiplicity (h : Limitation l B K) (ha : B ≤ A)
    (hm : Moderate l A i) (q : ℕ) : (a i).factorization q ≤ l^11 := by
  have hpos := h.big.trans ha
  by_cases he : (a i).factorization q = 0
  · simp [he]
  rw [Nat.factorization_eq_zero_iff] at he
  push Not at he
  obtain ⟨hp,hd,hn⟩ := he
  have hge := (h.moderate ha hm hp hd).1
  have hu := (h.ctrl A ha).1
  have hv := (h.ctrl (A^l) (ha.trans hu)).1
  have hq := (hu.trans hv).trans hge.le
  have hbound : q ^ (a i).factorization q ≤ a i :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.ordProj_dvd _ _)
  by_contra! hg
  exact (Nat.pow_lt_pow_right (by omega : 1 < A) hg).not_ge
    (((Nat.pow_le_pow_left hq _).trans hbound).trans hm.2.1)

lemma factorization_off {S : Finset ℕ} (hi : i ∈ S)
    (hq : q ∉ S.biUnion (fun i => (a i).primeFactors)) :
    (a i).factorization q = 0 := by
  rw [Nat.factorization_eq_zero_iff]
  by_contra! h
  exact hq (Finset.mem_biUnion.mpr ⟨i,hi,Nat.mem_primeFactors.mpr h⟩)

lemma Limitation.few_moderate (h : Limitation l B K) :
    ∃ C, ∀ A ≥ B, ∀ S : Finset ℕ, (∀ i ∈ S, Moderate l A i) → S.card ≤ C := by
  obtain ⟨M,hm⟩ := h.few_factors
  refine ⟨(l^11+1)^M,?_⟩
  intro A ha S hs
  let P := S.biUnion (fun i => (a i).primeFactors)
  have hp : P.card ≤ M := by
    apply hm A ha
    intro q hq
    obtain ⟨i,hi,hqi⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hqi
    exact ⟨hpr,i,hs i hi,hd⟩
  let f (x : ↥S) (p : ↥P) : Fin (l^11+1) :=
    ⟨(a x.val).factorization p.val,Nat.lt_succ_of_le (h.multiplicity ha (hs _ x.property) _)⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have hx := (hs x.val x.property).1
    have hy := (hs y.val y.property).1
    have hx' := (a_odd_and_ge_35 hx).2
    have hy' := (a_odd_and_ge_35 hy).2
    apply Subtype.ext
    apply a_injOn (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega))
    apply Nat.factorization_inj (show a x.val ≠ 0 by omega) (show a y.val ≠ 0 by omega)
    ext q
    by_cases hq : q ∈ P
    · exact congrArg Fin.val (congrFun hxy ⟨q,hq⟩)
    rw [factorization_off x.property hq,factorization_off y.property hq]
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe] at hc
  exact hc.trans (Nat.pow_le_pow_right (by omega) hp)


lemma Limitation.few_returns_at (h : Limitation l B K) :
    ∃ C, ∀ A ≥ B, ∀ Z, ((A^l)^l)^l ≤ Z → Z ≤ A^(l^11) →
      ∀ S : Finset ℕ, (∀ j ∈ S, ReturnAt Z j) → S.card ≤ C := by
  obtain ⟨C,hC⟩ := h.few_moderate
  refine ⟨C,?_⟩
  intro A ha Z hlo hhi S hs
  have hA := h.big.trans ha
  have hu := (h.ctrl A ha).1
  have hv := (h.ctrl _ (ha.trans hu)).1
  have hw := (h.ctrl _ ((ha.trans hu).trans hv)).1
  have hex (x : ↥S) := return_exit (by omega) (hs _ x.property)
  choose t ht using hex
  have hsep (x y : ↥S) (hlt : x.val < y.val) : t x ≠ t y := by
    have htx := (ht x).2.1
    have hx := (hs x.val x.property).2.2.2
    have hy := (hs y.val y.property).2.2.1
    rcases (show x.val+1 ≤ y.val from hlt).eq_or_lt with he | hl
    · rw [← he] at hy
      exact (hy.not_ge hx).elim
    intro he
    exact ((ht y).2.2 (x.val+2) (by omega) hl).not_ge hx
  have hinj : Function.Injective t := by
    intro x y he
    rcases lt_trichotomy x.val y.val with hl|hx|hg
    · exact (hsep x y hl he).elim
    · exact Subtype.ext hx
    exact (hsep y x hg he.symm).elim
  have him (i : ℕ) (hi : i ∈ Finset.univ.image t) : Moderate l A i := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨htx,h1,h2,h3⟩ := (ht x).1
    exact ⟨htx,h1.trans hhi,hlo.trans_lt h2,h1.trans
      (h2.le.trans (Nat.le_mul_of_pos_right _ (by omega))),fun _ => by omega⟩
  have hcnt := hC _ ha _ him
  rwa [Finset.card_image_of_injOn hinj.injOn,Finset.card_univ,Fintype.card_coe] at hcnt

def CountableAt (l A i : ℕ) : Prop :=
  Moderate l A i ∨ ∃ k ∈ Finset.Icc (l^3) (l^11), ReturnAt (A^k) i

lemma Limitation.few_charges (h : Limitation l B K) :
    ∃ C, ∀ A ≥ B, ∀ S : Finset ℕ, (∀ i ∈ S, CountableAt l A i) → S.card ≤ C := by
  classical
  obtain ⟨C,hC⟩ := h.few_moderate
  obtain ⟨R,hR⟩ := h.few_returns_at
  let T := Finset.Icc (l^3) (l^11)
  refine ⟨C + T.card*R,?_⟩
  intro A ha S hs
  have hA := h.big.trans ha
  let I := S.filter (Moderate l A)
  let J (k : ℕ) := S.filter (ReturnAt (A^k))
  have hb : I.card ≤ C := hC A ha I (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hg (k : ℕ) (hk : k ∈ T) : (J k).card ≤ R := by
    obtain ⟨hk',hk''⟩ := Finset.mem_Icc.mp hk
    apply hR A ha (A^k) _ (Nat.pow_le_pow_right (by omega) hk'')
    · exact fun _ hi => (Finset.mem_filter.mp hi).2
    simpa only [pow_succ l 2,pow_two,pow_mul] using Nat.pow_le_pow_right (by omega : 0 < A) hk'
  have hsub : S ⊆ I ∪ T.biUnion J := by
    intro i hi
    apply Finset.mem_union.mpr
    rcases hs i hi with hm|⟨k,hk,r⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨hi,hm⟩)
    exact Or.inr (Finset.mem_biUnion.mpr ⟨k,hk,Finset.mem_filter.mpr ⟨hi,r⟩⟩)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add hb (Finset.card_biUnion_le.trans ?_)))
  simpa using (Finset.sum_le_sum (s := T) (f := fun k => (J k).card) (g := fun _ => R) hg)


lemma power_slice {m y u v : ℕ} (ha : 1 ≤ A) (hy : A^u < y)
    (hh : m ≤ A^v) (hgt : y*A < m) : ∃ k ∈ Finset.Icc u v, y ≤ A^k ∧ A^k < m := by
  let P (k : ℕ) := y ≤ A^k
  have hym : y < m := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ ha) hgt
  have hex : ∃ k, P k := ⟨v,hym.le.trans hh⟩
  let k := Nat.find hex
  have hk : y ≤ A^k := Nat.find_spec hex
  have hku : u < k := lt_of_not_ge fun hle =>
    hy.not_ge (hk.trans (Nat.pow_le_pow_right ha hle))
  have hn : A^(k-1) < y := lt_of_not_ge (Nat.find_min hex (show k-1 < k by omega))
  refine ⟨k,Finset.mem_Icc.mpr ⟨hku.le,Nat.find_min' hex (hym.le.trans hh : P v)⟩,hk,?_⟩
  have hb := (Nat.mul_le_mul_right A hn.le).trans_lt hgt
  rwa [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ k)] at hb

lemma Limitation.charge_one (h : Limitation l B K) (ha : B ≤ A)
    (hlo : A^(l^4) ≤ X) (hhi : X ≤ A^(l^5))
    (hi : 2 ≤ i) (hx : X < a (i+1)) (hx' : a (i+1) ≤ X^2) :
    CountableAt l A i ∨ CountableAt l A (i+1) := by
  have hA := h.big.trans ha
  have hl := h.power
  have hap : 0 < A := by omega
  have hlp : 0 < l := by omega
  have h3 : l^3 ≤ l^11 := Nat.pow_le_pow_right hlp (by decide)
  have h34 : l^3 ≤ l^4 := Nat.pow_le_pow_right hlp (by decide)
  have h13 : l ≤ l^3 := Nat.le_self_pow (by decide) _
  let Y := A^(l^3)
  have hyx : Y ≤ X := (Nat.pow_le_pow_right hap h34).trans hlo
  have hv : A^l ≤ Y := Nat.pow_le_pow_right hap h13
  have hyv : Y = ((A^l)^l)^l := by simp only [Y,pow_succ l 2,pow_two,pow_mul]
  have hau := (h.ctrl _ ha).1
  have hxy : a (i+1) ≤ A^(l^11) := by
    have hle := Nat.pow_le_pow_left hhi 2
    rw [← pow_mul] at hle
    have hl' : l^5*2 ≤ l^11 := by
      calc
        _ ≤ l^5*l := Nat.mul_le_mul_left _ hl
        _ = l^6 := (pow_succ l 5).symm
        _ ≤ l^11 := Nat.pow_le_pow_right hlp (by decide)
    exact hx'.trans (hle.trans (Nat.pow_le_pow_right hap hl'))
  have hyi : Y < a i := by
    by_contra! hle
    obtain ⟨s,_,hp,hd,_⟩ := has_shared i hi
    have hg := (a_odd_and_ge_35 hi).2
    have hh := (h.ctrl Y (by omega)).2 i hi s hp hd
      ((Nat.le_of_dvd (by omega) hd).trans hle)
    have he : Y^l = A^(l^4) := by unfold Y; rw [← pow_mul,← pow_succ]
    exact hx.not_ge (hh.trans (he.le.trans hlo))
  have h1 : Y < a (i+1) := hyx.trans_lt hx
  have h2 : ((A^l)^l)^l < a (i+1) := hyv ▸ h1
  rcases le_or_gt (a (i+2)) Y with hle | hgt
  · exact Or.inl (Or.inr ⟨l^3,Finset.mem_Icc.mpr ⟨le_rfl,h3⟩,hi,hyi,h1,hle⟩)
  rcases le_or_gt (a (i+3)) Y with hle | hgt'
  · exact Or.inr (Or.inr ⟨l^3,Finset.mem_Icc.mpr ⟨le_rfl,h3⟩,
      by omega,h1,hgt,hle⟩)
  rcases le_or_gt (a (i+1)) (a (i+2)*A) with hle | hstep
  · exact Or.inr (Or.inl ⟨by omega,hxy,hyv ▸ hgt,hle,fun _ => hv.trans_lt hgt'⟩)
  obtain ⟨k,hk,hyk,hkm⟩ := power_slice hap hgt hxy hstep
  left
  rcases le_or_gt (a i) (A^k) with hle | hg
  · have hl' := hle.trans hkm.le
    exact Or.inl ⟨hi,hl'.trans hxy,h2,hl'.trans (Nat.le_mul_of_pos_right _ hap),
      fun _ => hv.trans_lt hgt⟩
  exact Or.inr ⟨k,hk,hi,hg,hkm,hyk⟩


theorem Limitation.few_terms (h : Limitation l B K) : ∃ C, FewPerSquare a C := by
  classical
  obtain ⟨C,hC⟩ := h.few_charges
  refine ⟨C+C,B^(l^4),?_⟩
  intro X hx S hs
  obtain ⟨A,ha,hax,hlo,hhi⟩ := root_cut h.power h.big (by decide : 1 ≤ 4) hx
  have hA := h.big.trans ha
  have hc (j : ℕ) (hj : j ∈ S) :
      CountableAt l A j ∨ (3 ≤ j ∧ CountableAt l A (j-1)) := by
    obtain ⟨h1,h2⟩ := hs j hj
    have h3 : 3 ≤ j := by
      by_contra! hle
      have he : a j ≤ 35 := by
        interval_cases j
        · exact (by decide : 34 ≤ 35)
        · exact (by decide : 34 ≤ 35)
        · exact le_rfl
      omega
    obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
    rcases h.charge_one ha hlo hhi (by omega : 2 ≤ i) h1 h2 with h0 | h0
    · exact Or.inr ⟨h3,h0⟩
    exact Or.inl h0
  let T := (S ∪ S.image (fun i => i-1)).filter (CountableAt l A)
  have ht := hC _ ha T (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hsub : S ⊆ T ∪ T.image Nat.succ := by
    intro j hj
    rcases hc j hj with h1 | ⟨hpos,h1⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hj,h1⟩)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨j-1,Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨j,hj,rfl⟩),h1⟩,by omega⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ht (Finset.card_image_le.trans ht)))

theorem many_or_few_terms (h : ¬Perm) :
    (∃ e : ℕ, 0 < e ∧ Unlimited e) ∨ ∃ C, FewPerSquare a C := by
  obtain ⟨l,hl,hu|⟨B,K,hh⟩⟩ := limitation_or_many h
  · exact Or.inl ⟨_,pow_pos (by omega : 0 < l) 11,hu⟩
  exact Or.inr hh.few_terms

#print axioms many_or_few_terms

