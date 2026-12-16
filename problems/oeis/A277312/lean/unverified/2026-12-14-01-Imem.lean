import Iheavy
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


open OMA.TotientPrimePairs

lemma shift_mem {p Y V : ℕ} (hp : p.Prime) (hY : p ≤ Y) (hv : V < p) :
    p ∈ shiftSift Y V (shiftPart V p) := by
  let d := shiftPart V p
  have hp1 : 0 < p-1 := by have := hp.one_lt; omega
  have hd : d ∣ p-1 := shift_dvd V p
  have hd' := Nat.pos_of_dvd_of_pos hd hp1
  obtain ⟨u,he⟩ := hd
  have h0 : 0 < u := by by_contra! h; have : u = 0 := (by omega); simp [this] at he; omega
  have heq : p = d*u+1 := by omega
  have hn : u-1 ∈ range (Y/d+1) := by
    have hu : u ≤ Y/d := (Nat.le_div_iff_mul_le hd').mpr (by rw [mul_comm]; omega)
    exact mem_range.mpr (by omega)
  have hc : (modulus (2*d) V).Coprime u := by
    apply Nat.coprime_of_dvd
    intro l hl hld hlu
    have hg := Nat.mem_primeFactors.mpr ⟨hl,hld,(modulus_sqfree _ _).ne_zero⟩
    rw [good_factors] at hg
    obtain ⟨_,hle,hnd⟩ := good_mem hg
    have hlf : l ∈ shiftFactors V p := mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hl,he.symm ▸ (hlu.trans (dvd_mul_left _ d)),hp1.ne'⟩,hle⟩
    exact hnd (dvd_mul_of_dvd_right (dvd_prod_of_mem id hlf) _)
  refine mem_image.mpr ⟨u-1,mem_filter.mpr ⟨hn,?_⟩,?_⟩
  · change (modulus (2*d) V).Coprime (linearPair 1 d 1 (d+1) (u-1))
    rw [linearPair,one_mul,← add_assoc,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel h0,← heq]
    exact hc.mul_right (coprime_big hp hv)
  · rw [Nat.sub_add_cancel h0]
    exact heq.symm

lemma shift_range {p Y R : ℕ} (hp : p.Prime) (hr : 20 ≤ R)
    (hy : sizeR (R-1) ≤ Y) (hw : (shiftFactors (levelR R) p).card ≤ 5*R) :
    shiftPart (levelR R) p ∈ Icc 1 (Y / levelR R^1000) := by
  let V := levelR R
  have hv := level_ge R
  have hp1 : 0 < p-1 := by have := hp.one_lt; omega
  refine mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (shift_dvd _ _) hp1,
    (Nat.le_div_iff_mul_le (by positivity : 0 < levelR R^1000)).mpr ?_⟩
  have hle : shiftPart V p ≤ V^(5*R) :=
    (prod_le_pow_card (shiftFactors V p) id V (fun l h => (mem_filter.mp h).2)).trans
      (Nat.pow_le_pow_right (show 0 < V by unfold V; omega) hw)
  refine (Nat.mul_le_mul_right _ hle).trans (le_trans ?_ hy)
  unfold V
  rw [← pow_add,level_prev (by omega),← pow_mul,sizeR]
  exact Nat.pow_le_pow_right (by have := level_ge (R-1); omega) (by unfold exponentR; omega)
#print axioms shift_mem

end OMA.A277312
