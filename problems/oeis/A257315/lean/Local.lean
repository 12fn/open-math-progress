import Narrow
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {b d T C U V q c k m A n : ℕ} {H G : ℕ → ℕ}

lemma Ramp.iter_le (w : Ramp G H C) (A n : ℕ) : A ≤ H^[n] A := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (w.grows _)

lemma pow_iter (hp : ∀ U : ℕ, H U ^ d ≤ U^(d+1)) (A n : ℕ) :
    (H^[n] A)^(d^n) ≤ A^((d+1)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ' d,pow_mul,pow_succ (d+1),pow_mul A]
    have hh := Nat.pow_le_pow_left (hp (H^[n] A)) (d^n)
    rw [← pow_mul (H^[n] A) (d+1),mul_comm (d+1),pow_mul (H^[n] A)] at hh
    exact hh.trans (Nat.pow_le_pow_left ih _)

lemma small_ratio_aux (hd : 1 ≤ d) (n : ℕ) :
    (d+1)^n*d ≤ d^n*(d+(2^n-1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 1 ≤ 2^n := Nat.one_le_pow n _ (by decide)
    have he : 2^(n+1)-1 = 2*(2^n-1)+1 := by rw [pow_succ]; omega
    have hpoly : (d+(2^n-1))*(d+1) ≤ d*(d+(2^(n+1)-1)) := by
      rw [he]
      nlinarith [Nat.le_mul_of_pos_left (2^n-1) hd]
    rw [pow_succ (d+1),pow_succ d]
    calc
      _ = (d+1)^n*d*(d+1) := by ring
      _ ≤ d^n*(d+(2^n-1))*(d+1) := Nat.mul_le_mul_right _ ih
      _ = d^n*((d+(2^n-1))*(d+1)) := by ring
      _ ≤ d^n*(d*(d+(2^(n+1)-1))) := Nat.mul_le_mul_left _ hpoly
      _ = _ := by ring


lemma narrow_iter (hp : ∀ U : ℕ, H U ^ d ≤ U^(d+1)) (hA : 1 ≤ A)
    (hd : 1 ≤ d) (hdn : (2^n-1)*k ≤ d) : (H^[n] A)^k ≤ A^(k+1) := by
  have hrat : (d+1)^n*k ≤ (k+1)*d^n := by
    apply Nat.le_of_mul_le_mul_right _ hd
    calc
      _ = (d+1)^n*d*k := by ring
      _ ≤ d^n*(d+(2^n-1))*k := Nat.mul_le_mul_right _ (small_ratio_aux hd n)
      _ = d^n*(d*k+(2^n-1)*k) := by ring
      _ ≤ d^n*(d*k+d) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hdn _)
      _ = _ := by ring
  by_contra! hlt
  apply (Nat.pow_lt_pow_left hlt (pow_pos hd n).ne').not_ge
  rw [← pow_mul (H^[n] A),mul_comm k,pow_mul (H^[n] A),← pow_mul A]
  exact (Nat.pow_le_pow_left (pow_iter hp A n) k).trans
    (by rw [← pow_mul A]; exact Nat.pow_le_pow_right hA hrat)

lemma Ramp.sample_layers (w : Ramp G H C) (_hu : C ≤ U)
    (hmin : ∀ V ≥ U, m ≤ mass G H V) (n : ℕ) :
    ∃ S : Finset ℕ, n*m ≤ S.card ∧
      ∀ q ∈ S, U < q ∧ q ≤ H^[n] U ∧ Climbs G U q := by
  classical
  induction n with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨S,hs,h⟩ := ih
    let V := H^[n] U
    have huv : U ≤ V := w.iter_le U n
    let _ := Fintype.ofFinite (Layer G H V)
    let f (x : Layer G H V) := x.val
    let T := Finset.univ.image f
    have ht : T.card = mass G H V := by
      rw [show T = _ from rfl, Finset.card_image_of_injOn (show Function.Injective f from
        Subtype.val_injective).injOn,Finset.card_univ]
      exact Nat.card_eq_fintype_card.symm
    have hm (q : ℕ) (hq : q ∈ T) : V < q ∧ q ≤ H V ∧ Climbs G V q := by
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hq
      exact x.property
    have hdis : Disjoint S T :=
      Finset.disjoint_left.mpr fun q hq hq' => (hm q hq').1.not_ge (h q hq).2.1
    refine ⟨S ∪ T,?_,?_⟩
    · rw [Finset.card_union_of_disjoint hdis,ht,add_mul,one_mul]
      exact Nat.add_le_add hs (hmin V huv)
    intro q hq
    rw [Function.iterate_succ_apply']
    rcases Finset.mem_union.mp hq with hq|hq
    · exact ⟨(h q hq).1,(h q hq).2.1.trans (w.grows V),(h q hq).2.2⟩
    obtain ⟨h1,h2,h3⟩ := hm q hq
    exact ⟨huv.trans_lt h1,h2,h3.lower huv⟩

lemma Ramp.local_empty (w : Ramp G H C) (D n : ℕ) :
    ∃ A ≥ D, C ≤ A ∧ ∃ S : Finset ℕ, n ≤ S.card ∧
      ∀ q ∈ S, H A < q ∧ q ≤ H^[n+2] A ∧ Climbs G A q ∧ ¬Hit A q := by
  classical
  let P (m : ℕ) := ∃ V ≥ max C D, mass G H V = m
  have hex : ∃ m, P m := ⟨_,_,le_rfl,rfl⟩
  obtain ⟨A,ha,he⟩ := Nat.find_spec hex
  have hca : C ≤ A := by omega
  have hah := w.grows A
  have hmin (V : ℕ) (hv : H A ≤ V) : mass G H A ≤ mass G H V :=
    he.le.trans (Nat.find_min' hex ⟨V,by omega,rfl⟩)
  obtain ⟨S,hs,hq⟩ := w.sample_layers (hca.trans hah) hmin (n+1)
  have h := w.hit_bound hca S (fun q h => ⟨(hq q h).1,(hq q h).2.2.lower hah⟩)
  change (S.filter (Hit A)).card ≤ mass G H A at h
  refine ⟨A,by omega,hca,S.filter (fun q => ¬ Hit A q),?_,?_⟩
  · have hm : 0 < mass G H A := by
      let _ : Nonempty (Layer G H A) := w.layer_nonempty hca
      exact Nat.card_pos
    have hcard := Finset.card_filter_add_card_filter_not (s := S) (Hit A)
    rw [add_mul,one_mul] at hs
    have := Nat.le_mul_of_pos_right n hm
    omega
  intro q hmem
  obtain ⟨hmem,hn⟩ := Finset.mem_filter.mp hmem
  obtain ⟨hg,hb,hc⟩ := hq q hmem
  exact ⟨hg,by rw [Function.iterate_succ_apply]; exact hb,hc.lower hah,hn⟩

