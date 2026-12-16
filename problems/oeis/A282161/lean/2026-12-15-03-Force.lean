import Exponential

namespace A282161
open OMA.S_oeis_a282161

lemma bounded_shifts (r : ℕ) :
    ∃ t D : ℕ, Admissible t D ∧ Root (5*t^4+D^2) ∧
    (5*t^4+D^2) % 9 = (5*r) % 9 ∧ 5*t^4 + 28*D^2 < 5*8388608 := by
  rw [Nat.mul_mod 5 r]
  have h : r%9 < 9 := Nat.mod_lt _ (by decide)
  interval_cases r%9
  · exact ⟨1,7,⟨⟨0,by decide⟩,⟨3,by decide⟩,by decide,
      ⟨2,72,by decide⟩⟩,⟨7,by decide⟩,by decide⟩
  · exact ⟨35,1071,⟨⟨17,by decide⟩,⟨535,by decide⟩,by decide,
      ⟨10290,21000,by decide⟩⟩,⟨714207,by decide⟩,by decide⟩
  · exact ⟨15,629,⟨⟨7,by decide⟩,⟨314,by decide⟩,by decide,
      ⟨1000,7290,by decide⟩⟩,⟨521899,by decide⟩,by decide⟩
  · exact ⟨1,1,⟨⟨0,by decide⟩,⟨0,by decide⟩,by decide,
      ⟨8,18,by decide⟩⟩,⟨1,by decide⟩,by decide⟩
  · exact ⟨5,63,⟨⟨2,by decide⟩,⟨31,by decide⟩,by decide,
      ⟨120,750,by decide⟩⟩,⟨6529,by decide⟩,by decide⟩
  · exact ⟨21,103,⟨⟨10,by decide⟩,⟨51,by decide⟩,by decide,
      ⟨4802,5832,by decide⟩⟩,⟨305381,by decide⟩,by decide⟩
  · exact ⟨5,91,⟨⟨2,by decide⟩,⟨45,by decide⟩,by decide,
      ⟨90,1000,by decide⟩⟩,⟨6391,by decide⟩,by decide⟩
  · exact ⟨7,189,⟨⟨3,by decide⟩,⟨94,by decide⟩,by decide,
      ⟨168,2058,by decide⟩⟩,⟨20597,by decide⟩,by decide⟩
  · exact ⟨3,583,⟨⟨1,by decide⟩,⟨291,by decide⟩,by decide,
      ⟨2,5832,by decide⟩⟩,⟨189117,by decide⟩,by decide⟩

def threshold (h : ℕ) := 8388608 * (90*5^h-89)^4

theorem test_avoid {n : ℕ} (s : Finset ℕ) (hs : ∀ p ∈ s, Inert p)
    (hn : threshold s.card ≤ n) :
    ∃ t D k, Test n t D k ∧ ∀ p ∈ s, ¬p ∣ k := by
  obtain ⟨t,D,ht,hm,h9,hb⟩ := bounded_shifts n
  obtain ⟨i,hi,hp⟩ := finite_sieve s hs _ n hm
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

theorem new_pair {n : ℕ} (hh : Hard n) (ha : a n ≤ 1)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Inert p) (hn : threshold s.card ≤ n) :
    ∃ p r : ℕ, Inert p ∧ Inert r ∧ p ≠ r ∧ p ∉ s ∧ r ∉ s ∧
      ∃ t D k, Test n t D k ∧ p*r ∣ k := by
  obtain ⟨t,D,k,ht,he⟩ := test_avoid s hs hn
  obtain ⟨g,q,p,r,hk,_,hp,hr,hne,hd⟩ := must_be_blocked hh ha ht
  have hpr : p*r ∣ k := by rw [hk]; exact dvd_mul_of_dvd_right hd _
  exact ⟨p,r,hp,hr,hne,fun e => he p e ((dvd_mul_right _ _).trans hpr),
    fun e => he r e ((dvd_mul_left _ _).trans hpr),t,D,k,ht,hpr⟩

def Obstructing (n p : ℕ) : Prop :=
  Inert p ∧ ∃ t D k r, Test n t D k ∧ Inert r ∧ r ≠ p ∧ p*r ∣ k

lemma threshold_mono : Monotone threshold := by
  intro i j h
  unfold threshold
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)) _) _)

theorem many_obstructions {n : ℕ} (hh : Hard n) (ha : a n ≤ 1)
    (j : ℕ) (hn : threshold (2*j) ≤ n) :
    ∃ S : Finset ℕ, S.card=2*j+2 ∧ ∀ p ∈ S, Obstructing n p := by
  classical
  have extend (j : ℕ) (hn : threshold (2*j) ≤ n) (S : Finset ℕ) (hS : S.card=2*j) (h : ∀ p ∈ S, Obstructing n p) :
      ∃ T : Finset ℕ, T.card=2*j+2 ∧ ∀ p ∈ T, Obstructing n p := by
    obtain ⟨p,r,hp,hr,hpr,hpS,hrS,t,D,k,ht,hd⟩ :=
      new_pair hh ha S (fun q hq => (h q hq).1) (by rwa [hS])
    refine ⟨insert p (insert r S),?_,?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [hpr,hpS]),
          Finset.card_insert_of_notMem hrS,hS]
    intro q hq
    simp only [Finset.mem_insert] at hq
    rcases hq with rfl|rfl|hq
    · exact ⟨hp,t,D,k,r,ht,hr,hpr.symm,hd⟩
    · exact ⟨hr,t,D,k,p,ht,hp,hpr,by rwa [mul_comm]⟩
    · exact h q hq
  suffices aux : ∀ l : ℕ, threshold (2*l) ≤ n →
      ∃ S : Finset ℕ, S.card=2*l+2 ∧ ∀ p ∈ S, Obstructing n p from aux j hn
  intro l
  induction l with
  | zero => exact fun hl => extend 0 hl ∅ (by simp) (by simp)
  | succ l ih =>
    intro hl
    obtain ⟨S,hS,h⟩ := ih ((threshold_mono (by omega : 2*l ≤ 2*(l+1))).trans hl)
    exact extend _ hl S (by omega) h

end A282161
