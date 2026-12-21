import Space

namespace Q99
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

def Dual (r t : ℕ) (w : Word) := ∀ c, Allowed r t c → pair w (ev c) = 0

def syndrome (w : Word) (j : ℕ) := ∑ i, label w i * (site i)^j

lemma test_eq (w : Word) (c : Coef) :
    pair w (ev c) = ∑ j, tr (syndrome w j.val * c j) := by
  unfold pair
  simp only [ev,Finset.mul_sum]
  rw [Finset.sum_comm, tr_sum]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [syndrome,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change label w i * (c j * site i ^ j.val) = _
  rw [mul_comm (c j),←mul_assoc]

lemma zero_const (w : Word) : tr (syndrome w 0) = 0 := by
  rw [syndrome,tr_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [pow_zero]
  change form i (w i) 1 = 0
  rw [symmetric]
  exact (local_radical i 1).2 (Or.inr rfl) _

lemma flip (v : K) : v.v%2 ≠ 0 → (v+1).v%2 = 0 := by
  have m := K.bySweep (p:=fun u => (u.v%2 == 0) || ((u+1).v%2 == 0))
    (by decide +kernel) v
  simp only [Bool.or_eq_true,beq_iff_eq] at m
  exact m.resolve_left

lemma vanishing {r t : ℕ} {w : Word} (hd : Dual r t w) (j : J)
    (hj : j.val < r) : syndrome w j.val = 0 := by
  have test (v : K) (hv : j.val = 0 → v.v%2 = 0) :
      tr (syndrome w j.val * v) = 0 := by
    let c : Coef := fun k => if k = j then v else 0
    have hc : Allowed r t c := by
      constructor
      · by_cases e : (0:J) = j
        · simp only [c,if_pos e]
          exact hv (by rw [←e]; rfl)
        simp only [c, if_neg e]
        rfl
      intro k hk
      by_cases e : k = j
      · subst k
        rw [bits, if_neg hk, if_pos hj]
        simp only [c,if_pos rfl]; exact v.bound
      simp only [c,if_neg e,K.v_zero]
      exact Nat.two_pow_pos _
    have h := hd c hc
    rw [test_eq,Fintype.sum_eq_single j] at h
    · simpa only [c,if_pos rfl] using h
    intro k hk
    simp only [c, if_neg hk, mul_zero,tr_zero]
  apply tr_test
  intro v
  by_cases e : j.val = 0 → v.v%2 = 0
  · exact test v e
  push Not at e
  have hh := test (v+1) (fun _ => flip v e.2)
  rw [mul_add,mul_one,tr_add,e.1,zero_const,add_zero] at hh
  rw [e.1]
  exact hh

theorem pure {r t : ℕ} (hr : r ≤ 7) (w : Word) (hd : Dual r t w)
    (hw : weight w ≤ r) : label w = 0 := by
  let S := Finset.univ.filter (fun i => label w i ≠ 0)
  let bij := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let f := fun j : Fin S.card => site (bij j).val
  let v := fun j : Fin S.card => label w (bij j).val
  have inj : Function.Injective f := distinct.comp (Subtype.val_injective.comp bij.injective)
  have h : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero inj
    intro j
    have hj : j.val < r := lt_of_lt_of_le j.isLt hw
    let g : I → K := fun i => label w i * site i ^ j.val
    change (∑ k, g (bij k).val) = 0
    rw [Equiv.sum_comp bij (fun i : ↥S => g i.val)]
    refine (Finset.sum_finset_coe g S).trans ?_
    rw [
      Finset.sum_subset (Finset.subset_univ S)]
    · exact vanishing hd ⟨j.val,lt_of_lt_of_le hj hr⟩ hj
    intro i hi hn
    have z : label w i = 0 := by
      by_contra hz
      exact hn (Finset.mem_filter.mpr ⟨hi,hz⟩)
    exact (congrArg (fun z => z * site i ^ j.val) z).trans (zero_mul _)
  funext i
  by_contra hn
  have mi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
  obtain ⟨k,hk⟩ := bij.surjective ⟨i,mi⟩
  have hz := congrFun h k
  change label w (bij k).val = 0 at hz
  rw [hk] at hz
  exact hn hz

theorem outside {r t : ℕ} (ht : t ≤ 7) (w : Word) (hp : label w ≠ 0)
    (hw : weight w ≤ 8) : label w ∉ stab r t := by
  intro h
  obtain ⟨c,hc,he⟩ := (mem_iff ht _).1 h
  have hh : weight (ev c) ≤ 8 := by unfold weight; rw [he]; exact hw
  have H := no_short_check hc hh
  have e0 : ev 0 = 0 := by funext i; simp [ev]
  rw [H,e0,label_zero] at he
  exact hp he.symm

#print axioms pure
#print axioms outside
end Q99
