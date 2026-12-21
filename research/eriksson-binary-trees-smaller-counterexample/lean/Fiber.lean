import Result

namespace Eriksson

/-- On the larger trees only Z, A and B can occur at equality,
now including the full endpoint d. -/
theorem endpoint {d : ℕ} (hd : 3 ≤ d) (s : Multiset V)
    (hc : ∀ a ∈ s, a ∈ Columns (family d))
    (hx : s.sum.2.1 = 0) (hk : s.sum.2.2.1 + s.sum.2.2.2 ≤ 4*d) :
    s.sum.2.2.2 ≤ 3*s.sum.2.2.1 ∧
      (s.sum.2.2.2 = 3*s.sum.2.2.1 → ∀ a ∈ s,
        a.2.1 = 0 ∧ a.2.2.2 = 3*a.2.2.1 ∧ (a.2.2.1 ≤ 1 ∨ a.2.2.1 = d)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.sum_cons, Prod.snd_add, Prod.fst_add] at hx hk ⊢
    specialize ih (fun b hb => hc b (by simp [hb])) (by omega) (by omega)
    obtain ⟨w,hw⟩ := hc a (by simp)
    subst a
    have ht : Delay (middle (2*d) (d-1)) (2*d-2) (d-1) := delayMiddle (by omega) _
    have h₁ : (col (family d) w).2.1 = 0 := by omega
    have h₂ : (col (family d) w).2.2.1 + (col (family d) w).2.2.2 ≤ 4*d := by omega
    have h := boundary hd (le_refl d) ht w h₁ h₂
    unfold family at *
    refine ⟨by omega, fun eq b hb => ?_⟩
    rcases Multiset.mem_cons.mp hb with rfl|hb
    · omega
    · exact ih.2 (by omega) b hb

lemma yMax (s : Multiset V) (h : ∀ a ∈ s, a.2.2.1 ≤ 1) :
    s.sum.2.2.1 ≤ s.card ∧ (s.sum.2.2.1 = s.card → ∀ a ∈ s, a.2.2.1 = 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.sum_cons, Prod.snd_add, Prod.fst_add, Multiset.card_cons]
    specialize ih (fun b hb => h b (by simp [hb]))
    have ha := h a (by simp)
    refine ⟨by omega, fun eq b hb => ?_⟩
    rcases Multiset.mem_cons.mp hb with rfl|hb
    · omega
    · exact ih.2 (by omega) b hb

lemma identified {t : Tree} {a b : V} (ha : a ∈ Columns t) (hb : b ∈ Columns t)
    (h : a.2 = b.2) : a = b := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  have he := (counts t u).1.trans (counts t v).1.symm
  simp only [total,h] at he
  exact Prod.ext (by omega) h

/-- Fiber after identification of equal columns. -/
def Fiber (t : Tree) (target : V) (s : Multiset V) :=
  (∀ a ∈ s, a ∈ Columns t) ∧ s.sum = target

theorem twoMonomials (d : ℕ) (hd : 3 ≤ d) :
    ∃ A B Z : V, A.2 = (0,1,3) ∧ B.2 = (0,d,3*d) ∧ Z.2 = (0,0,0) ∧
      ∀ s : Multiset V, Fiber (family d) (d • A) s ↔
        s = Multiset.replicate d A ∨ s = B ::ₘ Multiset.replicate (d-1) Z := by
  obtain ⟨a,ha⟩ := hasA (middle (2*d) (d-1))
  obtain ⟨b,hb⟩ := familyB d hd
  let z := solid false (family d)
  let A := col (family d) a
  let B := col (family d) b
  let Z := col (family d) z
  change A.2 = (0,1,3) at ha
  change B.2 = (0,d,3*d) at hb
  have hz : Z.2 = (0,0,0) := by simp [Z,z]
  have ma : A ∈ Columns (family d) := ⟨a,rfl⟩
  have mb : B ∈ Columns (family d) := ⟨b,rfl⟩
  have mz : Z ∈ Columns (family d) := ⟨z,rfl⟩
  have he : ∀ v ∈ Columns (family d), total v = edges (family d) := by
    rintro _ ⟨w,rfl⟩
    exact (counts _ w).1
  refine ⟨A,B,Z,ha,hb,hz,fun s => ?_⟩
  constructor
  · rintro ⟨hc,eq⟩
    have card : s.card = d := by
      have pos : 0 < edges (family d) := by simp [family, handle, edges]
      apply Nat.eq_of_mul_eq_mul_right pos
      have ht : total s.sum = s.card * edges (family d) := by
        clear eq
        induction s using Multiset.induction_on with
        | empty => simp [total]
        | cons u s ih =>
          specialize ih (fun v hv => hc v (by simp [hv]))
          rw [Multiset.sum_cons, total_add, he u (hc u (by simp)), ih,
            Multiset.card_cons, Nat.succ_mul, add_comm]
      rw [← ht,eq,total_smul,he A ma]
    have hsum : s.sum.2 = (0,d,3*d) := by
      rw [eq]
      change d • A.2 = _
      rw [ha]
      simp [Prod.smul_mk, mul_comm]
    have hx : s.sum.2.1 = 0 := by rw [hsum]
    have hy : s.sum.2.2.1 = d := by rw [hsum]
    have ht := (endpoint hd s hc hx (by rw [hsum]; simp; omega)).2 (by rw [hsum])
    by_cases hB : B ∈ s
    · right
      obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem hB
      apply congrArg (Multiset.cons B)
      rw [Multiset.eq_replicate]
      rw [Multiset.card_cons] at card
      refine ⟨by omega,fun u hu => ?_⟩
      have hu' : u ∈ B ::ₘ r := by simp [hu]
      have hv := ht u hu'
      have zero : u.2.2.1 = 0 := by
        obtain ⟨r',rfl⟩ := Multiset.exists_cons_of_mem hu
        simp only [Multiset.sum_cons,Prod.snd_add,Prod.fst_add,hb] at hy
        omega
      refine identified (hc u hu') mz ?_
      rw [hz]
      exact Prod.ext hv.1 (Prod.ext zero (by simp only; omega))
    · left
      have hle : ∀ u ∈ s, u.2.2.1 ≤ 1 := by
        intro u hu
        have hv := ht u hu
        rcases hv.2.2 with h|h
        · exact h
        · have hEq : u = B := by
            refine identified (hc u hu) mb ?_
            rw [hb]
            exact Prod.ext hv.1 (Prod.ext h (by simp only; omega))
          exact (hB (hEq ▸ hu)).elim
      rw [Multiset.eq_replicate]
      refine ⟨card,fun u hu => ?_⟩
      have one := (yMax s hle).2 (hy.trans card.symm) u hu
      have hv := ht u hu
      refine identified (hc u hu) ma ?_
      rw [ha]
      exact Prod.ext hv.1 (Prod.ext one (by simp only; omega))
  · rintro (rfl|rfl)
    · exact ⟨fun u hu => (Multiset.mem_replicate.mp hu).2.symm ▸ ma, Multiset.sum_replicate _ _⟩
    · constructor
      · intro u hu
        rcases Multiset.mem_cons.mp hu with rfl|hu
        · exact mb
        · exact (Multiset.mem_replicate.mp hu).2.symm ▸ mz
      · rw [Multiset.sum_cons,Multiset.sum_replicate]
        exact (relation hd ha hb hz (he A ma) (he B mb) (he Z mz)).symm

#print axioms twoMonomials
end Eriksson
