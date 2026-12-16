import Uniform
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {N U V W A q r i j t e l B K : ℕ}

def Departs (A q : ℕ) : Prop := ∃ i ≥ 2, q.Prime ∧ q ∣ a i ∧ q*A < a (i+1)

lemma departure_record (ha : 35 ≤ A) (hau : A ≤ U) (huv : U ≤ V)
    (ctrl : Control A U) (han : A ≤ N) (hq : V < q)
    (hla : Departs N q) (hh : Hit A q) : Recorded A U V q := by
  obtain ⟨i,hi,hp,hd,hbig⟩ := hla
  obtain ⟨c,hc,hc',p,hpp,he⟩ := hh
  obtain ⟨k,hk,_,he'⟩ := saturated hi hp hd hpp
    (by rw [← he]; exact dvd_mul_right _ _)
    (by rw [← he]; exact (Nat.mul_le_mul_left q (hc.trans han)).trans_lt hbig)
  have hkc := he'.trans he.symm
  have hkt : V < a k := by
    rw [hkc]
    exact hq.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have hk3 : 3 ≤ k := by
    by_contra! hle'
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · have : a 1 = 34 := rfl
      omega
    · have : a 2 = 35 := rfl
      omega
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  obtain ⟨s,hj,hsp,hds,hds'⟩ := has_shared j (by omega)
  rw [hkc] at hds'
  have hjt : V < a j := by
    rcases hsp.dvd_mul.mp hds' with hsq | hsc
    · have hge := (a_odd_and_ge_35 hj).2
      have he' := (Nat.prime_dvd_prime_iff_eq hsp hp).mp hsq
      exact (hq.trans_le he'.symm.le).trans_le (Nat.le_of_dvd (by omega) hds)
    exact (hkt.not_ge ((ctrl j hj s hsp hds
      ((Nat.le_of_dvd (by omega) hsc).trans hc)).trans huv)).elim
  have hdm : c.minFac ∣ a (j+1) := by
    rw [hkc]; exact (Nat.minFac_dvd _).trans (dvd_mul_left _ _)
  have hv := ctrl (j+1) (by omega) _ (Nat.minFac_prime (by omega)) hdm
    ((Nat.minFac_le (by omega)).trans hc)
  exact ⟨hp,hq,j,hj,hjt,hkt,hv,c,hc,hc',hkc⟩

lemma depart_missing {α : Type} [Fintype α] (he : 0 < e)
    (ha : 35 ≤ A) (hau : A ≤ U) (huv : U ≤ V) (hctrl : Control A U)
    (f : α → ℕ) (hf : Function.Injective f)
    (hh : ∀ x, V < f x ∧ f x ≤ A^e ∧ (f x).Prime ∧ Departs A (f x))
    (hc : K + Nat.card (Records A U V) ≤ Fintype.card α) :
    ∃ S : Finset ℕ, K ≤ S.card ∧ ∀ q ∈ S, A < q ∧ q ≤ A^e ∧ q.Prime ∧ Desert e q := by
  classical
  let _ : Finite (Records A U V) := finite_records (hau.trans huv)
  let _ := Fintype.ofFinite (Records A U V)
  let s := Finset.univ.image f
  have hs : s.card = Fintype.card α := by
    rw [show s = _ from rfl,Finset.card_image_of_injOn hf.injOn,Finset.card_univ]
  have him (q : ℕ) (hq : q ∈ s) : V < q ∧ q ≤ A^e ∧ q.Prime ∧ Departs A q := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hq
    exact hh x
  have hbound : (s.filter (Hit A)).card ≤ Nat.card (Records A U V) := by
    let g (x : ↥(s.filter (Hit A))) : Records A U V :=
      let hx := Finset.mem_filter.mp x.property
      ⟨x.val,departure_record ha hau huv hctrl le_rfl (him x.val hx.1).1
         (him x.val hx.1).2.2.2 hx.2⟩
    have hg : Function.Injective g := fun _ _ heq => Subtype.ext (congrArg (fun z : Records A U V => z.val) heq)
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_le_card_of_injective g hg
  refine ⟨s.filter (fun q => ¬ Hit A q),?_,?_⟩
  · have := Finset.card_filter_add_card_filter_not (s := s) (Hit A)
    omega
  intro q hq
  obtain ⟨hq',hno⟩ := Finset.mem_filter.mp hq
  obtain ⟨hgt,hle,hp,_⟩ := him q hq'
  exact ⟨by omega,hle,hp,desert_of_no_hit he hle hno⟩

lemma Limitation.depart_capacity (h : Limitation l B K) (ha : B ≤ A)
    {α : Type} [Fintype α] (f : α → ℕ) (hf : Function.Injective f)
    (hh : ∀ x, (A^l)^l < f x ∧ f x ≤ A^(l^11) ∧ (f x).Prime ∧ Departs A (f x)) :
    Fintype.card α < K + nrec l A := by
  by_contra! hle
  obtain ⟨hu,hc⟩ := h.ctrl A ha
  have hv := (h.ctrl _ (ha.trans hu)).1
  have hl := h.power
  obtain ⟨S,hs,hm⟩ := depart_missing (pow_pos (by omega : 0 < l) 11)
    (h.big.trans ha) hu hv hc f hf hh hle
  exact h.scarce A ha S hs hm


def Moderate (l A i : ℕ) : Prop :=
  2 ≤ i ∧ a i ≤ A^(l^11) ∧ ((A^l)^l)^l < a (i+1) ∧ a i ≤ a (i+1)*A ∧
    ((a i).Prime → A^l < a (i+2))

lemma Limitation.moderate (h : Limitation l B K) (ha : B ≤ A)
    (hm : Moderate l A i) (hq : q.Prime) (hd : q ∣ a i) :
    (A^l)^l < q ∧ q ≤ A^(l^11) ∧ q.Prime ∧ Departs A q := by
  obtain ⟨hi,hbound,hlarge,hstep,hnext⟩ := hm
  have hl := h.power
  have hA := h.big.trans ha
  obtain ⟨hu,hc⟩ := h.ctrl _ ha
  have hv := (h.ctrl _ (ha.trans hu)).1
  have hc' := (h.ctrl _ ((ha.trans hu).trans hv)).2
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

theorem Limitation.few_factors (h : Limitation l B K) :
    ∃ C, ∀ A ≥ B, ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧
      ∃ i, Moderate l A i ∧ q ∣ a i) → S.card ≤ C := by
  obtain ⟨C,hC⟩ := h.uniform
  refine ⟨K+C,?_⟩
  intro A ha S hs
  have hm (x : ↥S) : (A^l)^l < x.val ∧ x.val ≤ A^(l^11) ∧ x.val.Prime ∧ Departs A x.val := by
    obtain ⟨hp,i,hi,hd⟩ := hs x.val x.property
    exact h.moderate ha hi hp hd
  have hc := h.depart_capacity ha (fun x : ↥S => x.val) Subtype.val_injective hm
  rw [Fintype.card_coe] at hc
  exact hc.le.trans (Nat.add_le_add_left (hC A) K)

#print axioms Limitation.few_factors

