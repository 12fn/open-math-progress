import LocalGeometry
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem alternating_get (n i : ℕ) (hi : i<2*n) :
    ((List.replicate n [2,3]).flatten)[i]'(by simpa [Nat.mul_comm] using hi) = if i%2=0 then 2 else 3 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [List.replicate_succ]
    | succ i =>
      cases i with
      | zero => simp [List.replicate_succ]
      | succ i =>
        have hii : i<2*n := by omega
        simpa [List.replicate_succ,show (i+1+1)%2=i%2 by omega] using ih i hii

theorem side_get (n i : ℕ) (hi : i<2*n+1) :
    (side n)[i]'(by rw [length_side]; omega) = if i=0 ∨ i%2=1 then 2 else 3 := by
  cases i with
  | zero => simp [side]
  | succ i =>
    have hii : i<2*n := by omega
    simp only [side,List.getElem_cons_succ]
    rw [alternating_get n i hii]
    have hm : i%2<2 := Nat.mod_lt _ (by decide)
    simp only [Nat.succ_ne_zero,false_or]
    split_ifs <;> omega

def boundaryThree (n i : ℕ) : Prop :=
  (0 < i ∧ i ≤ 2*n ∧ i%2=0) ∨
  (2*n+1 < i ∧ i ≤ 4*n+3 ∧ i%2=1) ∨
  (4*n+4 < i ∧ i < 6*n+7 ∧ i%2=0)

instance (n i : ℕ) : Decidable (boundaryThree n i) := by unfold boundaryThree; infer_instance

theorem boundary_get (n i : ℕ) (hi : i<6*n+7) :
    (boundary n)[i]'(by rw [length_boundary]; exact hi) =
      if boundaryThree n i then 3 else 2 := by
  unfold boundary
  by_cases h1 : i<2*n+1
  · rw [List.getElem_append_left (by rw [List.length_append,length_side,length_side]; omega),
      List.getElem_append_left (by rw [length_side]; omega),side_get n i h1]
    by_cases h3 : boundaryThree n i <;> simp only [h3,if_true,if_false] <;>
      unfold boundaryThree at h3 <;> split_ifs <;> omega
  · by_cases h2 : i<4*n+4
    · rw [List.getElem_append_left (by rw [List.length_append,length_side,length_side]; omega),
        List.getElem_append_right (by rw [length_side]; omega)]
      simp only [length_side]
      rw [side_get (n+1) (i-(2*n+1)) (by omega)]
      by_cases h3 : boundaryThree n i <;> simp only [h3,if_true,if_false] <;>
        unfold boundaryThree at h3 <;> split_ifs <;> omega
    · rw [List.getElem_append_right (by rw [List.length_append,length_side,length_side]; omega)]
      simp only [List.length_append,length_side]
      rw [side_get (n+1) (i-(2*n+1+(2*(n+1)+1))) (by omega)]
      by_cases h3 : boundaryThree n i <;> simp only [h3,if_true,if_false] <;>
        unfold boundaryThree at h3 <;> split_ifs <;> omega

theorem boundary_mod_step (n i k : ℕ) (hi : i<6*n+7) (hk : k≤2) :
    (i+k)%(6*n+7) = if i+k<6*n+7 then i+k else i+k-(6*n+7) := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

theorem boundaryThree_no_adjacent (n i : ℕ) (hi : i<6*n+7) :
    boundaryThree n i → ¬ boundaryThree n ((i+1)%(6*n+7)) := by
  rw [boundary_mod_step n i 1 hi (by omega)]
  unfold boundaryThree
  split_ifs <;> omega

theorem boundaryThree_no_three_twos (n i : ℕ) (hn : 0<n) (hi : i<6*n+7) :
    ¬ boundaryThree n i → ¬ boundaryThree n ((i+1)%(6*n+7)) →
      boundaryThree n ((i+2)%(6*n+7)) := by
  rw [boundary_mod_step n i 1 hi (by omega),boundary_mod_step n i 2 hi (by omega)]
  unfold boundaryThree
  split_ifs <;> omega

theorem boundaryThree_reverse_no_adjacent (n i : ℕ) (hi : i<6*n+7) :
    boundaryThree n (6*n+6-i) → ¬ boundaryThree n (6*n+6-((i+1)%(6*n+7))) := by
  rw [boundary_mod_step n i 1 hi (by omega)]
  unfold boundaryThree
  split_ifs <;> omega

theorem boundaryThree_reverse_no_three_twos (n i : ℕ) (hn : 0<n) (hi : i<6*n+7) :
    ¬ boundaryThree n (6*n+6-i) → ¬ boundaryThree n (6*n+6-((i+1)%(6*n+7))) →
      boundaryThree n (6*n+6-((i+2)%(6*n+7))) := by
  rw [boundary_mod_step n i 1 hi (by omega),boundary_mod_step n i 2 hi (by omega)]
  unfold boundaryThree
  split_ifs <;> omega

theorem boundaryWord_get_degree {M : MapData} (d : Fin M.size) (i : ℕ)
    (hi : i<(outside M).card) : (boundaryWord M d)[i]! = degree M ((face M^i) d) := by
  rw [getElem!_pos _ _ (by rw [boundaryWord_length]; exact hi)]
  simp [boundaryWord]

theorem outside_pow_mod {M : MapData} {d : Fin M.size} (hd : d ∈ outside M) (i : ℕ) :
    (face M^(i%(outside M).card)) d=(face M^i) d := by
  apply (orbit_isCycleOn (face M) d).pow_apply_eq_pow_apply (self_mem_orbit _ _) |>.mpr
  have he : orbit (face M) d=outside M := orbit_eq_iff.mpr (mem_orbit.mp hd).symm
  simp only [Nat.ModEq,he,Nat.mod_mod]

theorem patch_boundary_coordinate {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M) :
    ∃ d ∈ outside M, (∀ i : ℕ, degree M ((face M^i) d) =
        if boundaryThree n (i%(6*n+7)) then 3 else 2) ∨
      (∀ i : ℕ, degree M ((face M^i) d) =
        if boundaryThree n (6*n+6-i%(6*n+7)) then 3 else 2) := by
  obtain ⟨d,hd,hw⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨d,hd,?_⟩
  have hL := outside_card_boundary h
  have hm (i : ℕ) : i%(6*n+7)<6*n+7 := Nat.mod_lt _ (by omega)
  have hg (i : ℕ) : degree M ((face M^i) d)=(boundaryWord M d)[i%(6*n+7)]! := by
    rw [← outside_pow_mod hd i,hL]
    exact (boundaryWord_get_degree d _ (by rw [hL]; exact hm i)).symm
  rcases hw with hw | hw
  · left
    intro i
    rw [hg,hw,getElem!_pos _ _ (by rw [length_boundary]; exact hm i)]
    exact boundary_get n _ (hm i)
  · right
    intro i
    rw [hg,hw,getElem!_pos _ _ (by rw [List.length_reverse,length_boundary]; exact hm i),
      List.getElem_reverse]
    simp only [length_boundary]
    rw [boundary_get]
    congr 2
    omega

theorem local_pattern_of_coordinates {M : MapData} (d₀ : Fin M.size)
    (hd₀ : d₀ ∈ outside M) (P : ℕ → Prop) [DecidablePred P]
    (hcoord : ∀ i, degree M ((face M^i) d₀) = if P i then 3 else 2)
    (hP : ∀ i, P i → ¬ P (i+1))
    (hQ : ∀ i, ¬ P i → ¬ P (i+1) → P (i+2)) :
    (∀ d ∈ outside M, degree M d=3 → degree M (face M d)=2) ∧
    (∀ d ∈ outside M, degree M d=2 → degree M (face M d)=2 →
      degree M (face M (face M d)) ≠ 2) := by
  have coord (d : Fin M.size) (hd : d ∈ outside M) :
      ∃ j, (face M^j) d₀=d :=
    ((mem_orbit.mp hd₀).symm.trans (mem_orbit.mp hd)).exists_nat_pow_eq
  constructor
  · intro d hd h3
    obtain ⟨j,rfl⟩ := coord d hd
    have hj : P j := by
      by_contra hj
      rw [hcoord,if_neg hj] at h3
      omega
    have hh := hcoord (j+1)
    rw [if_neg (hP j hj)] at hh
    simpa [pow_succ',Equiv.Perm.mul_apply] using hh
  · intro d hd h2 h2' heq
    obtain ⟨j,rfl⟩ := coord d hd
    have hj : ¬ P j := by
      intro hj
      rw [hcoord,if_pos hj] at h2
      omega
    have hj' : ¬ P (j+1) := by
      intro hj'
      have hh := hcoord (j+1)
      rw [if_pos hj'] at hh
      have ht : degree M ((face M^(j+1)) d₀)=2 := by
        simpa [pow_succ',Equiv.Perm.mul_apply] using h2'
      omega
    have hh := hcoord (j+2)
    rw [if_pos (hQ j hj hj')] at hh
    have ht : degree M ((face M^(j+2)) d₀)=2 := by
      simpa [show j+2=(j+1)+1 by omega,pow_succ',Equiv.Perm.mul_apply] using heq
    omega

theorem patch_boundary_pattern {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) :
    (∀ d ∈ outside M, degree M d=3 → degree M (face M d)=2) ∧
    (∀ d ∈ outside M, degree M d=2 → degree M (face M d)=2 →
      degree M (face M (face M d)) ≠ 2) ∧
    (∃ d ∈ outside M, degree M d=2) := by
  obtain ⟨d,hd,hc⟩ := patch_boundary_coordinate h
  rcases hc with hc | hc
  · have hp := local_pattern_of_coordinates d hd
      (fun i => boundaryThree n (i%(6*n+7))) hc
      (fun i => by
        simpa only [Nat.add_mod,Nat.mod_mod] using
          boundaryThree_no_adjacent n (i%(6*n+7)) (Nat.mod_lt _ (by omega)))
      (fun i => by
        simpa only [Nat.add_mod,Nat.mod_mod] using
          boundaryThree_no_three_twos n (i%(6*n+7)) hn (Nat.mod_lt _ (by omega)))
    refine ⟨hp.1,hp.2,d,hd,?_⟩
    have hh := hc 0
    simpa [boundaryThree] using hh
  · have hp := local_pattern_of_coordinates d hd
      (fun i => boundaryThree n (6*n+6-i%(6*n+7))) hc
      (fun i => by
        simpa only [Nat.add_mod,Nat.mod_mod] using
          boundaryThree_reverse_no_adjacent n (i%(6*n+7)) (Nat.mod_lt _ (by omega)))
      (fun i => by
        simpa only [Nat.add_mod,Nat.mod_mod] using
          boundaryThree_reverse_no_three_twos n (i%(6*n+7)) hn (Nat.mod_lt _ (by omega)))
    refine ⟨hp.1,hp.2,face M d,mem_orbit.mpr (mem_orbit.mp hd).apply_right,?_⟩
    have hh := hc 1
    have ht : ¬ boundaryThree n (6*n+6-1) := by unfold boundaryThree; omega
    simpa only [pow_one,Nat.mod_eq_of_lt (show 1<6*n+7 by omega),if_neg ht] using hh

end OMA.A198014Work
