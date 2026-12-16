import SideEntry
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {F G H₁ J₁ : ℕ → ℕ} {R₁ : ℕ}
variable {Q T : ℕ → ℕ} {P : ℕ → ℕ → Prop}

def DetailedPass (Q T : ℕ → ℕ) (A X Y R₁ n i : ℕ) : Prop :=
  RayPass Q (fun j => T (j+1)) A X Y (n+1) i ∧
  (∀ j < n, BirthTurn Q T A R₁ (i+1+j)) ∧
    ∀ j ≤ n, LastOption A R₁ (Q (i+1+j)) (Q (i+1+j+1)) (T (i+1+j+1))

lemma FirstRay.detailed (h : FirstRay Arrives Q T) (hnp : ¬Perm)
    (w : Ramp joint F C) (hc : C ≤ A)
    (hreg : PureRegion k b A X Y R₁) (hr : F^[n+2] X ≤ Y) :
    ∃ i, DetailedPass Q T A X Y R₁ n i := by
  have hp := h.path occurrences_arrives
  obtain ⟨i,hp'⟩ := hp.pass w hc hreg hr (h.early.trans hreg.base)
  have hu (j : ℕ) : Q (i+1+j) ≤ F^[j+1] X := by
    rw [show i+1+j = i+(j+1) by omega]
    exact hp.grows w (hc.trans hreg.lo) hp'.1 _
  have hy (j : ℕ) (hj : j ≤ n) : F (F^[j+1] X) ≤ Y := by
    have hmono : Monotone (fun t => F^[t] X) :=
      monotone_nat_of_le_succ fun t => by rw [Function.iterate_succ_apply']; exact w.grows _
    rw [← Function.iterate_succ_apply' F (j+1) X]
    exact (hmono (show j+1+1 ≤ n+2 by omega)).trans hr
  refine ⟨i,hp',fun j hj => ?_,fun j hj => ?_⟩
  · have he := hp'.2.2 j (by omega)
    have he' := hp'.2.2 (j+1) (by omega)
    exact h.turn hreg w hc (hp'.2.1 _ (by omega)) (hu j) (hy j hj.le) he.1 he'.1 he'.2
  exact (h.birth _).last_option hnp (hp'.2.2 j (by omega)).1 hreg w hc
    (hp'.2.1 _ (by omega)) (hu j) (hy j hj)

def CommonPass (k b n A X Y R₁ : ℕ) : Prop :=
  PureRegion k b A X Y R₁ ∧
  (∀ Q T, ChargePath Q T → Q 0 ≤ A → ∃ i, RayPass Q T A X Y (n+1) i) ∧
    ∀ Q T, FirstRay Arrives Q T → ∃ i, DetailedPass Q T A X Y R₁ n i

def CommonRegions (k : ℕ) : Prop :=
  ∃ b ≥ 3, ∀ n M, ∃ A ≥ M, ∃ X Y R₁, CommonPass k b n A X Y R₁

theorem RareFalls.common (hf : RareFalls k) (hs : SlowJoint) (hk : 4 ≤ k)
    (hnp : ¬Perm) : CommonRegions k := by
  obtain ⟨b,hb,hr⟩ := hf.regions hs hk
  refine ⟨b,hb,fun n M => ?_⟩
  obtain ⟨A,X,Y,R₁,C,F,ha,hc,hreg,w,hY⟩ := hr (n+2) M
  exact ⟨A,ha,X,Y,R₁,hreg,fun _ _ h h0 => h.pass w hc hreg hY h0,
    fun _ _ h => h.detailed hnp w hc hreg hY⟩

def ThreeRays (k : ℕ) : Prop :=
  ∃ Q T U₁ V₁ W₁ Z₁ : ℕ → ℕ, FirstRay Arrives Q T ∧ FirstRay Debut U₁ V₁ ∧ FinalRay W₁ Z₁ ∧
    ∃ b ≥ 3, ∀ n M, ∃ A ≥ M, ∃ X Y R₁, PureRegion k b A X Y R₁ ∧
      (∃ i, DetailedPass Q T A X Y R₁ n i) ∧
      (∃ i, RayPass U₁ (fun j => V₁ (j+1)) A X Y (n+1) i) ∧
      (∃ i, RayPass W₁ (fun j => Z₁ j+1) A X Y (n+1) i)

lemma CommonRegions.three (h : CommonRegions k) (hnp : ¬Perm) : ThreeRays k := by
  obtain ⟨l,B,hr⟩ := exists_regime hnp
  obtain ⟨Q,T,hf⟩ := occurrences_arrives.ray hnp hr
  obtain ⟨U₁,V₁,hd⟩ := occurrences_debut.ray hnp hr
  obtain ⟨W₁,Z₁,he⟩ := final_ray hnp
  obtain ⟨b,hb,h⟩ := h
  refine ⟨Q,T,U₁,V₁,W₁,Z₁,hf,hd,he,b,hb,fun n M => ?_⟩
  obtain ⟨A,ha,X,Y,R₁,hreg,hc,hp⟩ := h n (max M (W₁ 0))
  exact ⟨A,by omega,X,Y,R₁,hreg,hp _ _ hf,hc _ _ (hd.path occurrences_debut)
    (hd.early.trans hreg.base),hc _ _ he.path (by omega)⟩

#print axioms RareFalls.common
#print axioms CommonRegions.three

