import Maximum
/-! Referee's restatement: Jin-Morgan hypotheses (3)-(5) written out, existence of the design included,
with positive definiteness, both positions 1-based as in the preprint. -/
noncomputable section
open Finset Centre
/-- Connected, the usual way: any two treatments are joined by a chain through blocks. -/
def ChainConnected {b k v : ℕ} (D : Layout b k v) :=
  ∀ s t : Fin v, Relation.ReflTransGen (fun a c => ∃ p i j, D p i = a ∧ D p j = c) s t

lemma chain_of_connected {b k v : ℕ} {D : Layout b k v} (h : Connected D) : ChainConnected D := by
  classical
  intro s t
  by_contra ne
  let r := Relation.ReflTransGen (fun a c => ∃ p i j, D p i = a ∧ D p j = c) s
  let g : Fin v → ℝ := fun a => if r a then 1 else 0
  obtain ⟨x,hx,e⟩ := h (fun a => (if a = s then 1 else 0) - (if a = t then 1 else 0))
    (by simp [sum_sub_distrib])
  have h1 := dualContrast D x g
  have rs : r s := Relation.ReflTransGen.refl
  have rt : ¬ r t := ne
  have l : ∑ a, contrast D x a * g a = 1 := by
    rw [e]; simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
    simp only [g, rs, rt, if_true, if_false, sub_zero]
  have z : ∑ p, ∑ i, x p i * g (D p i) = 0 := by
    apply sum_eq_zero; intro p _
    have c : ∀ i j, g (D p i) = g (D p j) := by
      intro i j
      have : r (D p i) ↔ r (D p j) :=
        ⟨fun h => h.tail ⟨p,i,j,rfl,rfl⟩, fun h => h.tail ⟨p,j,i,rfl,rfl⟩⟩
      simp only [g, this]
    rcases isEmpty_or_nonempty (Fin k) with hk | ⟨⟨i0⟩⟩
    · simp
    · simp_rw [fun i => c i i0]; rw [← sum_mul, hx p, zero_mul]
  linarith

theorem connected_of_chain {b k v : ℕ} {D : Layout b k v} (h : ChainConnected D) (hv : 0 < v) :
    Connected D := by
  classical
  -- each difference e_t - e_u is estimable, then combine linearly
  let u : Fin v := ⟨0,hv⟩
  have step : ∀ t, ∃ x : Weights b k, Balanced x ∧ contrast D x =
      fun a => (if a = t then (1:ℝ) else 0) - (if a = u then 1 else 0) := by
    intro t
    induction h u t with
    | refl => exact ⟨0, fun p => by simp, by funext a; simp [contrast,mass]⟩
    | @tail c d _ hcd ih =>
      obtain ⟨x,hx,ex⟩ := ih
      obtain ⟨p,i,j,hi,hj⟩ := hcd
      let y : Weights b k := fun q => if q = p then diff j i else 0
      refine ⟨x+y, ?_, ?_⟩
      · intro q
        have := diffSum j i
        by_cases q0 : q = p <;> simp [y, q0, sum_add_distrib, hx _, this]
      · rw [contrast_add, ex]
        funext a
        have m : contrast D y a = mass (D p) (diff j i) a := by
          unfold contrast
          rw [sum_eq_single_of_mem p (mem_univ _)]
          · simp [y]
          · intro q _ hq; simp [y, hq, mass]
        simp only [Pi.add_apply]
        rw [m, diffMass, hi, hj]
        simp only [eq_comm (a := a)]
        ring
  choose X hX eX using step
  intro m hm
  refine ⟨fun p i => ∑ t, m t * X t p i, ?_, ?_⟩
  · intro p; rw [sum_comm]; simp [← mul_sum, hX _ p]
  · funext a
    have : contrast D (fun p i => ∑ t, m t * X t p i) a = ∑ t, m t * contrast D (X t) a := by
      unfold contrast mass
      simp_rw [mul_sum]
      rw [sum_comm (s := (univ : Finset (Fin v)))]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm (s := (univ : Finset (Fin v)))]
      refine sum_congr rfl fun i _ => ?_
      split <;> simp
    rw [this]; simp_rw [eX]
    simp [mul_sub, sum_sub_distrib, hm]

/-- The conjecture in the preprint's own terms. -/
theorem referee_statement (b k v : ℕ) (hb : 2 ≤ b) (hk : 2 ≤ k) (hv : v = b*(k-1)+1)
    (ρ : ℕ → ℝ) (h0 : ρ 0 = 1) (h1 : ρ 1 < 1)
    (mono : ∀ h, 1 ≤ h → h+1 < k → ρ (h+1) ≤ ρ h) (_ : ∀ h, 1 ≤ h → h < k → 0 ≤ ρ h)
    (pd : ∀ z : Fin k → ℝ, z ≠ 0 → 0 < ∑ i : Fin k, ∑ j : Fin k, ρ (Nat.dist i j) * z i * z j) :
    ∃ (S : Layout b k v) (u : Fin v),
      (∀ p, S p ⟨(k+1)/2 - 1, by omega⟩ = u) ∧ ChainConnected S ∧
      ∀ D : Layout b k v, ChainConnected D →
        ∃ x : Weights b k, Balanced x ∧ contrast D x ∈ units v ∧
          ∀ y : Weights b k, Balanced y → contrast S y ∈ units v →
            ∑ p, ∑ i : Fin k, ∑ j : Fin k, ρ (Nat.dist i j) * y p i * y p j ≤
            ∑ p, ∑ i : Fin k, ∑ j : Fin k, ρ (Nat.dist i j) * x p i * x p j := by
  have size : b*k+1 = b+v := by
    obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1, by omega⟩
    subst hv; simp; ring
  have step : ∀ n, n+1 < k → ρ (n+1) ≤ ρ n := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl|hp
    · rw [h0]; exact h1.le
    · exact mono n hp hn
  have ord : ∀ a c : ℕ, a ≤ c → c < k → ρ c ≤ ρ a := by
    intro a c h
    induction c, h using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ n _ ih => intro hn; exact (step n hn).trans (ih (by omega))
  have psd : BlockPSD ρ k := by
    intro z
    by_cases hz : z = 0
    · subst hz; simp [Q]
    · exact (pd z hz).le
  have vpos : 0 < v := by omega
  let c : Fin b → Fin k := fun _ => ⟨(k+1)/2-1, by omega⟩
  obtain ⟨S,u,hs⟩ := starExists hk size c
  have mid : ∀ p, Middle (c p) := by intro p; unfold Middle c; simp only; omega
  obtain ⟨cs,top,win⟩ := jin_morgan_max hb hk size ord psd hs mid
  refine ⟨S,u,hs.1,chain_of_connected cs,?_⟩
  intro D hD
  obtain ⟨gr,le⟩ := win D (connected_of_chain hD vpos)
  obtain ⟨x,hx,hu,e⟩ := gr.1
  refine ⟨x,hx,hu,?_⟩
  intro y hy hy'
  have := (top.2 ⟨y,hy,hy',rfl⟩).trans (le.trans e.ge)
  exact this
#print axioms referee_statement
