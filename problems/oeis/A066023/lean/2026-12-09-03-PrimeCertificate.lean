import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A066023Investigation

def residue (p n : ℕ) (i : Fin 7) : ℕ := ( -((- (n : ZMod p))^i.val)).val

/-- A prime factor with nontrivial base residue gives seven explicit residue classes. -/
lemma prime_root_residue {p n m : ℕ} (hp : p.Prime)
    (hnroot : p ∣ n^7+1) (hne : ¬ p ∣ n+1) (hmroot : p ∣ m^7+1) :
    ∃ i : Fin 7, m % p = residue p n i := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hnz := (ZMod.natCast_eq_zero_iff (n^7+1) p).mpr hnroot
  have hmz := (ZMod.natCast_eq_zero_iff (m^7+1) p).mpr hmroot
  push_cast at hnz hmz
  have hnP : (- (n : ZMod p))^7=1 := by linear_combination -hnz
  have hmP : (- (m : ZMod p))^7=1 := by linear_combination -hmz
  have hnNe : (- (n : ZMod p)) ≠ 1 := by
    intro he
    apply hne
    apply (ZMod.natCast_eq_zero_iff (n+1) p).mp
    push_cast
    linear_combination -he
  have hprim : IsPrimitiveRoot (- (n : ZMod p)) 7 :=
    isPrimitiveRoot_of_mem_nthRootsFinset (by norm_num)
      ((Polynomial.mem_nthRootsFinset (by norm_num) 1).2 hnP) hnNe
  obtain ⟨i,hi,he⟩ := hprim.eq_pow_of_pow_eq_one hmP
  refine ⟨⟨i,hi⟩,?_⟩
  have heq : (m : ZMod p) = -((- (n : ZMod p))^i) := by linear_combination he
  have hv := congrArg ZMod.val heq
  simpa [residue] using hv

lemma check_125 : ∀ i : Fin 7, ∀ q : Fin 257,
    let m := 7603*q.val + residue 7603 125 i
    125 < m → m < 125^3 → ¬ 125^7+1 ∣ m^7+1 := by
  decide +kernel

lemma no_interior_125 {m : ℕ} (hl : 125 < m) (hu : m < 125^3) :
    ¬ 125^7+1 ∣ m^7+1 := by
  intro hroot
  have hp : Nat.Prime 7603 := by norm_num
  have hdiv : 7603 ∣ 125^7+1 := by norm_num
  obtain ⟨i,hi⟩ := prime_root_residue hp hdiv (by norm_num) (hdiv.trans hroot)
  have hq : m/7603 < 257 := by omega
  have hm : m = 7603*(m/7603) + residue 7603 125 i := by omega
  have h := check_125 i ⟨m/7603,hq⟩
  change 125 < 7603*(m/7603) + residue 7603 125 i →
    7603*(m/7603) + residue 7603 125 i < 125^3 →
    ¬ 125^7+1 ∣ (7603*(m/7603) + residue 7603 125 i)^7+1 at h
  rw [← hm] at h
  exact h hl hu hroot

end A066023Investigation
#print axioms A066023Investigation.prime_root_residue
#print axioms A066023Investigation.no_interior_125
