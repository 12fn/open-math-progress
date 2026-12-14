import Quantitative
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

lemma Regime.moderate (h : Regime l B) (ha : B ≤ A)
    (hm : Moderate l A i) (hq : q.Prime) (hd : q ∣ a i) :
    (A^l)^l < q ∧ q ≤ A^(l^11) ∧ q.Prime ∧ Departs A q := by
  obtain ⟨hi,hbound,hlarge,hstep,hnext⟩ := hm
  have hl := h.1
  have hA := h.2.1.trans ha
  obtain ⟨hu,hc⟩ := h.2.2.1 _ ha
  have hv := (h.2.2.1 _ (ha.trans hu)).1
  have hc' := (h.2.2.1 _ ((ha.trans hu).trans hv)).2
  have hmin (d : ℕ) (hp : d.Prime) (hd' : d ∣ a i) : (A^l)^l < d :=
    lt_of_not_ge fun hle => hlarge.not_ge (hc' _ hi _ hp hd' hle)
  have hg := (a_odd_and_ge_35 hi).2
  refine ⟨hmin q hq hd,(Nat.le_of_dvd (by omega) hd).trans hbound,hq,i,hi,hq,hd,?_⟩
  obtain ⟨c,he⟩ := hd
  by_cases he' : c = 1
  · rw [he',mul_one] at he
    obtain ⟨s,hs⟩ := has_shared i hi
    have hsq := (Nat.prime_dvd_prime_iff_eq hs.2.1 hq).mp (he ▸ hs.2.2.1)
    obtain ⟨d,hd'⟩ := hs.2.2.2
    rw [hsq] at hd'
    have hne : d ≠ 1 := by
      intro he1
      rw [he1,mul_one] at hd'
      exact a_ne_of_lt (by omega : 1 ≤ i) (Nat.lt_succ_self i) (he.trans hd'.symm)
    have hg' := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
    have hdpos : 0 < d := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at hd'; omega)
    have hge : A < d := by
      by_contra! hle
      have hdv : d.minFac ∣ a (i+1) := by
        rw [hd']; exact (Nat.minFac_dvd _).trans (dvd_mul_left _ _)
      exact (hnext (he.symm ▸ hq)).not_ge (hc _ (by omega : 2 ≤ i+1) _
        (Nat.minFac_prime hne) hdv ((Nat.minFac_le hdpos).trans hle))
    rw [hd']
    exact Nat.mul_lt_mul_of_pos_left hge hq.pos
  have hcd : c.minFac ∣ a i := by
    rw [he]; exact (Nat.minFac_dvd _).trans (dvd_mul_left _ _)
  have hcp : 0 < c := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at he; omega)
  have h2 : A^2 < c :=
    ((Nat.pow_le_pow_right (by omega : 0 < A) hl).trans hv).trans_lt
      ((hmin _ (Nat.minFac_prime he') hcd).trans_le (Nat.minFac_le hcp))
  apply Nat.lt_of_mul_lt_mul_right (a := A)
  rw [mul_assoc,← pow_two]
  exact (Nat.mul_lt_mul_of_pos_left h2 hq.pos).trans_le (he ▸ hstep)


noncomputable def modBudget (l A : ℕ) := (budget l A + 1)^(l^11)

lemma Regime.mod_bound (h : Regime l B) (ha : B ≤ A)
    (S : Finset ℕ) (hs : ∀ i ∈ S, Moderate l A i) : S.card ≤ modBudget l A := by
  classical
  let P := S.biUnion (fun i => (a i).primeFactors)
  have hl := h.1
  have hA := h.2.1.trans ha
  have hP (q : ℕ) (hq : q ∈ P) :
      (A^l)^l < q ∧ q ≤ A^(l^11) ∧ q.Prime ∧ Departs A q := by
    obtain ⟨i,hi,hqi⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hqi
    exact h.moderate ha (hs _ hi) hp hd
  have hle := h.depart_bound ha P hP
  apply le_trans _ ((factor_size P (l^11)).trans
    (Nat.pow_le_pow_left (show P.card + 1 ≤ budget l A+1 by omega) _))
  apply Finset.card_le_card_of_injOn a
  · intro i hi
    have hh := hs i hi
    have hpos := (a_odd_and_ge_35 hh.1).2
    apply word_of_bound P (by omega : 0 < A) (by decide : 0 < 1) (by omega)
    · intro s hsp hd
      have hm : s ∈ P := Finset.mem_biUnion.mpr
        ⟨i,hi,Nat.mem_primeFactors.mpr ⟨hsp,hd,by omega⟩⟩
      have ht := (h.2.2.1 _ ha).1
      rw [pow_one]
      exact ⟨hm,(ht.trans (h.2.2.1 _ (ha.trans ht)).1).trans_lt (hP s hm).1⟩
    rw [pow_one]; exact hh.2.1
  apply a_injOn.mono
  intro i hi
  exact Set.mem_Ici.mpr (le_trans (by decide) (hs _ hi).1)


lemma Regime.returns_at (h : Regime l B) (A : ℕ) (ha : B ≤ A)
    (Z : ℕ) (hlo : ((A^l)^l)^l ≤ Z) (hhi : Z ≤ A^(l^11))
    (S : Finset ℕ) (hs : ∀ j ∈ S, ReturnAt Z j) : S.card ≤ modBudget l A := by
  classical
  have hA := h.2.1.trans ha
  have hu := (h.2.2.1 A ha).1
  have hv := (h.2.2.1 _ (ha.trans hu)).1
  have hw := (h.2.2.1 _ ((ha.trans hu).trans hv)).1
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
  have hcnt := h.mod_bound ha _ him
  rwa [Finset.card_image_of_injOn hinj.injOn,Finset.card_univ,Fintype.card_coe] at hcnt


noncomputable def posBudget (l A : ℕ) :=
  modBudget l A + (Finset.Icc (l^3) (l^11)).card * modBudget l A

lemma Regime.charges (h : Regime l B) (ha : B ≤ A)
    (S : Finset ℕ) (hs : ∀ i ∈ S, CountableAt l A i) : S.card ≤ posBudget l A := by
  classical
  let T := Finset.Icc (l^3) (l^11)
  let C := modBudget l A
  let R := C
  have hA := h.2.1.trans ha
  let I := S.filter (Moderate l A)
  let J (k : ℕ) := S.filter (ReturnAt (A^k))
  have hb : I.card ≤ C := h.mod_bound ha I (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hg (k : ℕ) (hk : k ∈ T) : (J k).card ≤ R := by
    obtain ⟨hk',hk''⟩ := Finset.mem_Icc.mp hk
    apply h.returns_at A ha (A^k) _ (Nat.pow_le_pow_right (by omega) hk'')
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
  simpa [T,R,C] using (Finset.sum_le_sum (s := T) (f := fun k => (J k).card) (g := fun _ => R) hg)


lemma Regime.charge_one (h : Regime l B) (ha : B ≤ A)
    (hlo : A^(l^4) ≤ X) (hhi : X ≤ A^(l^5))
    (hi : 2 ≤ i) (hx : X < a (i+1)) (hx' : a (i+1) ≤ X^2) :
    CountableAt l A i ∨ CountableAt l A (i+1) := by
  have hA := h.2.1.trans ha
  have hl := h.1
  have hap : 0 < A := by omega
  have hlp : 0 < l := by omega
  have h3 : l^3 ≤ l^11 := Nat.pow_le_pow_right hlp (by decide)
  have h34 : l^3 ≤ l^4 := Nat.pow_le_pow_right hlp (by decide)
  have h13 : l ≤ l^3 := Nat.le_self_pow (by decide) _
  let Y := A^(l^3)
  have hyx : Y ≤ X := (Nat.pow_le_pow_right hap h34).trans hlo
  have hv : A^l ≤ Y := Nat.pow_le_pow_right hap h13
  have hyv : Y = ((A^l)^l)^l := by simp only [Y,pow_succ l 2,pow_two,pow_mul]
  have hau := (h.2.2.1 _ ha).1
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
    have hh := (h.2.2.1 Y (by omega)).2 i hi s hp hd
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


#print axioms Regime.charges
#print axioms Regime.charge_one
