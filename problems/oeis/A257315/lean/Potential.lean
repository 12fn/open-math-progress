import Bands
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}

noncomputable def height (x : ℕ) : ℝ := Real.log (Real.log (x : ℝ))

lemma height_mono (hx : 1 < x) (hxy : x ≤ y) : height x ≤ height y :=
  Real.log_le_log (Real.log_pos (by exact_mod_cast hx))
    (Real.log_le_log (by exact_mod_cast (show 0 < x by omega)) (by exact_mod_cast hxy))

lemma height_power (hx : 1 < x) (hk : 1 ≤ k) :
    height (x^k) = height x + Real.log k := by
  have hpos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast hx)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold height
  rw [Nat.cast_pow,Real.log_pow,Real.log_mul hk'.ne' hpos.ne',add_comm]

lemma height_gap (hx : 1 < x) (hy : 1 < y) (hl : 1 ≤ l)
    (hh : y^(l+1) ≤ x^l) :
    Real.log ((l:ℝ)+1) - Real.log (l:ℝ) ≤ height x - height y := by
  have hb := height_mono (one_lt_pow₀ hy (by omega : l+1 ≠ 0)) hh
  rw [height_power hy (by omega),height_power hx hl,Nat.cast_add,Nat.cast_one] at hb
  linarith

noncomputable def adjusted (i : ℕ) : ℕ :=
  if (a i).Prime ∧ a (i+1) < a i^2 then min (a (i-1)) (a (i+1)) else a i

noncomputable def gain (i : ℕ) : ℝ := max (height (adjusted (i+1)) - height (adjusted i)) 0
noncomputable def loss (i : ℕ) : ℝ := max (height (adjusted i) - height (adjusted (i+1))) 0


lemma gain_nonneg (i : ℕ) : 0 ≤ gain i := le_max_right _ _
lemma loss_nonneg (i : ℕ) : 0 ≤ loss i := le_max_right _ _

lemma height_change (i : ℕ) :
    height (adjusted (i+1)) - height (adjusted i) = gain i - loss i := by
  unfold gain loss
  rcases le_total (height (adjusted (i+1))) (height (adjusted i)) with h|h
  · rw [max_eq_right (by linarith : height (adjusted (i+1)) - height (adjusted i) ≤ 0),
      max_eq_left (by linarith : 0 ≤ height (adjusted i) - height (adjusted (i+1)))]
    ring
  rw [max_eq_left (by linarith : 0 ≤ height (adjusted (i+1)) - height (adjusted i)),
    max_eq_right (by linarith : height (adjusted i) - height (adjusted (i+1)) ≤ 0),sub_zero]

lemma prime_neighbors (hi : 3 ≤ i) (hp : (a i).Prime) :
    a i ∣ a (i-1) ∧ a i ∣ a (i+1) := by
  obtain ⟨s,_,hs,hd,hdi⟩ := has_shared (i-1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hdi
  obtain ⟨r,_,hr,hd',hdn⟩ := has_shared i (by omega)
  exact ⟨(Nat.prime_dvd_prime_iff_eq hs hp |>.mp hdi) ▸ hd,
    (Nat.prime_dvd_prime_iff_eq hr hp |>.mp hd') ▸ hdn⟩

lemma adjusted_bounds (hi : 3 ≤ i) : a i ≤ adjusted i ∧ adjusted i ≤ a i^2 := by
  unfold adjusted
  split
  · rename_i h
    obtain ⟨h1,h2⟩ := prime_neighbors hi h.1
    have hg := (a_odd_and_ge_35 (by omega : 2 ≤ i-1)).2
    have hg' := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
    exact ⟨le_min (Nat.le_of_dvd (by omega) h1) (Nat.le_of_dvd (by omega) h2),
      (min_le_right _ _).trans h.2.le⟩
  exact ⟨le_rfl,Nat.le_self_pow (by decide) _⟩

lemma adjusted_eq (h : ¬(a i).Prime) : adjusted i = a i := by simp [adjusted,h]

lemma adjusted_after : adjusted (i+1) ≤ a (i+1) ∨ adjusted (i+1) ≤ a i := by
  unfold adjusted
  split
  · exact Or.inr (by simp)
  exact Or.inl le_rfl


lemma adjusted_ge (hi : 3 ≤ i) : 1 < adjusted i :=
  (show 1 < a i from (show 1 < 35 by decide).trans_le
    (a_odd_and_ge_35 (by omega : 2 ≤ i)).2).trans_le (adjusted_bounds hi).1

lemma gain_spec (hi : 3 ≤ i) (hg : 0 < gain i) :
    adjusted i < a (i+1) ∧ adjusted (i+1) = a (i+1) ∧
      gain i = height (a (i+1)) - height (adjusted i) := by
  have hh : 0 < height (adjusted (i+1)) - height (adjusted i) :=
    (lt_max_iff.mp hg).resolve_right (lt_irrefl _)
  have hlt : adjusted i < adjusted (i+1) := by
    by_contra! hle
    exact (sub_pos.mp hh).not_ge (height_mono (adjusted_ge (by omega)) hle)
  have he := (adjusted_after (i := i)).resolve_right
    (fun h => hlt.not_ge (h.trans (adjusted_bounds hi).1))
  have heq := le_antisymm he (adjusted_bounds (by omega : 3 ≤ i+1)).1
  exact ⟨hlt.trans_eq heq,heq,by unfold gain; rw [max_eq_left hh.le,heq]⟩

lemma gain_prime (hi : 3 ≤ i) (hg : 0 < gain i)
    (hp : (a i).Prime) (hlo : a (i+1) < a i^2) :
    a (i-1) < a (i+1) ∧ gain i ≤ Real.log 2 := by
  obtain ⟨hlt,_,he⟩ := gain_spec hi hg
  have hqi := hp.one_lt
  have hle := (adjusted_bounds hi).1
  have hy := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  have hh := height_mono (by omega : 1 < a (i+1)) hlo.le
  rw [height_power hqi (by decide : 1 ≤ 2),Nat.cast_ofNat] at hh
  have := height_mono hqi hle
  unfold adjusted at hlt
  rw [if_pos ⟨hp,hlo⟩,min_lt_iff] at hlt
  exact ⟨hlt.resolve_right (lt_irrefl _),by linarith⟩

lemma gain_other (hi : 3 ≤ i) (hg : 0 < gain i)
    (ho : ¬((a i).Prime ∧ a (i+1) < a i^2)) :
    (a i).minFac^2 ≤ a (i+1) ∧
    gain i = height (a (i+1)) - height (a i) := by
  obtain ⟨hlt,_,he⟩ := gain_spec hi hg
  have hb : adjusted i = a i := by unfold adjusted; rw [if_neg ho]
  rw [hb] at he hlt
  refine ⟨?_,he⟩
  by_cases hp : (a i).Prime
  · rw [hp.minFac_eq]
    exact le_of_not_gt (fun h => ho ⟨hp,h⟩)
  have hh := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
  exact (Nat.minFac_sq_le_self (by omega : 0 < a i) hp).trans hlt.le


lemma total_on_prime (S : Finset ℕ) (hp : p.Prime) (hpY : p ≤ Y)
    (hh : ∀ i ∈ S, 3 ≤ i ∧ p ∣ a i ∧ a (i+1) ≤ Y ∧
      gain i = height (a (i+1)) - height (a i)) :
    ∑ i ∈ S, gain i ≤ height Y - height p := by
  classical
  induction S using Finset.strongInductionOn generalizing Y with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · rw [h,Finset.sum_empty]
      exact sub_nonneg.mpr (height_mono hp.one_lt hpY)
    let j := S.max' h
    have hj : j ∈ S := S.max'_mem h
    obtain ⟨hj3,hpj,hjY,hgain⟩ := hh j hj
    have ha := (a_odd_and_ge_35 (by omega : 2 ≤ j)).2
    have ha' := (a_odd_and_ge_35 (by omega : 2 ≤ j+1)).2
    have hsum := ih (S.erase j) (Finset.erase_ssubset hj)
      (Nat.le_of_dvd (by omega) hpj) (by
        intro i hi
        obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hi
        have hij := lt_of_le_of_ne (show i ≤ j from S.le_max' i hm) hne
        obtain ⟨hi3,hd,_,hg⟩ := hh i hm
        exact ⟨hi3,hd,later_ge (by omega) hij hp hd hpj,hg⟩)
    rw [← Finset.sum_erase_add _ _ hj,hgain]
    have := height_mono (by omega : 1 < a (j+1)) hjY
    linarith

lemma height_telescope (N : ℕ) :
    height (adjusted N) - height (adjusted 0) =
    ∑ i ∈ Finset.range N, gain i - ∑ i ∈ Finset.range N, loss i := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← height_change]
  exact (Finset.sum_range_sub (fun i => height (adjusted i)) N).symm

#print axioms total_on_prime
#print axioms height_telescope

