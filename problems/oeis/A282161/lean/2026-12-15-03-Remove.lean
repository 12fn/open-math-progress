import Jacob
namespace A282161.Brun
open OMA.S_oeis_a282161 Finset
lemma avoid_list (s : Finset ℕ) (hs : ∀ p ∈ s, Inert p) (m n : ℕ) (hm : Root m) :
    ∃ i < (Rule.cutoff s.card)^2048, ∀ p ∈ s, ¬(m*(1+90*i)^4 ≡ 5*n [MOD p]) := by
  classical
  let f : Rule := {
    bad := fun p => if Inert p then banned m n p else ∅
    size := by
      intro p
      split
      · exact banned_count ‹_› hm n
      · simp
    small := by
      intro p r hr
      split at hr
      · exact mem_range.mp (mem_filter.mp hr).1
      · simp at hr }
  obtain ⟨i,hi,h⟩ := f.polynomial s (fun p hp => qualify (hs p hp))
  refine ⟨i,hi,?_⟩
  intro p hp he
  have hn := h p hp
  have hpin := hs p hp
  simp only [f,if_pos hpin] at hn
  have hc : i%p ≡ i [MOD p] := by simp [Nat.ModEq]
  exact hn (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hpin.1.pos),
    ((((hc.mul_left 90).add_left 1).pow 4).mul_left m).trans he⟩)
theorem avoid_test {n : ℕ} (s : Finset ℕ) (hs : ∀ p ∈ s, Inert p)
    (hn : cost (Rule.cutoff s.card) ≤ n) :
    ∃ t D k, Test n t D k ∧ ∀ p ∈ s, ¬p ∣ k := by
  obtain ⟨t,D,ht,hm,h9,hb⟩ := bounded_shifts n
  obtain ⟨i,hi,hp⟩ := avoid_list s hs _ n hm
  let c := 1+90*i
  have hc : c ≡ 1 [MOD 90] := by unfold c Nat.ModEq; omega
  have hpc : 0 < c := by unfold c; omega
  have hl : 8388608*c^4 ≤ n := by
    refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 4)) hn
    unfold c
    omega
  let m := 5*t^4+D^2
  have he : 5*(t*c)^4+(D*c^2)^2=m*c^4 := by unfold m; ring
  have hbd : m*c^4+27*(D*c^2)^2 < 5*n := by
    rw [show m*c^4+27*(D*c^2)^2=(5*t^4+28*D^2)*c^4 by unfold m; ring]
    have he' := Nat.mul_lt_mul_of_pos_right hb (pow_pos hpc 4)
    linarith
  have hmod : m*c^4 ≡ 5*n [MOD 9] := by
    have h := ((hc.of_dvd (by decide : 9 ∣ 90)).pow 4).mul_left m
    rw [one_pow,mul_one] at h
    exact h.trans h9
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' (by omega : m*c^4 ≤ 5*n)).mp hmod
  have heq : m*c^4+9*k=5*n := by omega
  refine ⟨t*c,D*c^2,k,⟨pair_scale ht hc,by rw [he,heq],by omega,by omega⟩,?_⟩
  intro p hps hd
  apply hp p hps
  change m*c^4 ≡ 5*n [MOD p]
  rw [← heq]
  simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd 9)).symm.add_left (m*c^4)

def candidates (n p : ℕ) : Prop := Inert p ∧ p^2 ≤ n ∧ ∃ t D k, Test n t D k ∧ p ∣ k

lemma increased {n : ℕ} (hh : Hard n) (ha : a n ≤ 1)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Inert p) (hn : cost (Rule.cutoff s.card) ≤ n) :
    ∃ p ∉ s, candidates n p := by
  obtain ⟨t,D,k,ht,he⟩ := avoid_test s hs hn
  obtain ⟨hp,heq,hb,hk⟩ := ht
  obtain ⟨p,hi,hd,hk'⟩ := obstruction hh ha hp heq hb hk
  exact ⟨p,fun h => he p h hd,hi,by omega,t,D,k,⟨hp,heq,hb,hk⟩,hd⟩

theorem candidate_count {n : ℕ} (hh : Hard n) (ha : a n ≤ 1) (j : ℕ)
    (hn : cost (Rule.cutoff j) ≤ n) : ∃ s : Finset ℕ, s.card = j+1 ∧ ∀ p ∈ s, candidates n p := by
  classical
  suffices aux : ∀ i ≤ j+1, ∃ s : Finset ℕ, s.card = i ∧ ∀ p ∈ s, candidates n p from
    aux _ le_rfl
  intro i
  induction i with
  | zero => exact fun _ => ⟨∅,by simp,by simp⟩
  | succ i ih =>
    intro hi
    obtain ⟨s,hs,hS⟩ := ih (by omega)
    have hl : cost (Rule.cutoff s.card) ≤ n := by
      refine le_trans ?_ hn
      unfold cost Rule.cutoff
      have h : s.card ≤ j := by omega
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.add_le_add_right h 10) _)) _)) _)
    obtain ⟨p,hp,hc⟩ := increased hh ha s (fun q hq => (hS q hq).1) hl
    exact ⟨insert p s,by rw [card_insert_of_notMem hp,hs],by rw [Finset.forall_mem_insert];exact ⟨hc,hS⟩⟩
end A282161.Brun
