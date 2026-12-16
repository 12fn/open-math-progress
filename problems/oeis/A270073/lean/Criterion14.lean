import Character
namespace FourSquareRefinement.Seven

theorem ofHit {n : ℕ} (hs : Squarefree n) (hn : 0<n)
    (hr : IsSquare (-14:ZMod n)) {x y : ℤ} (hx : 0<x)
    (hp : (n:ℤ)=2*x^2-y^2) (h : Hit ((x+2*y:ℤ):ZMod 7)) : Good n := by
  obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hbound,hd,he⟩ :=
    reducedOfRoot (D := 14) hn (by decide) (by simpa)
  have cases := smallForms ha hb hab hac hbound hd (by decide)
  norm_num at cases
  rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact False.elim (principalExcludes (u:=u) (v:=v) hs hx hp (by linarith) h)
  · exact ofInt (|u|+|v|) (2*|v|) (|u|-|v|) (-|v|) (2*|v|) (by positivity)
      (by rw [he]; ring_nf; simp [sq_abs]) (by ring)
  · exact ofInt u u (u+v) (2*v) (u+2*v) (mul_self_nonneg _) (by rw [he]; ring) (by ring)

lemma hitSquare {z : ZMod 7} (h : Hit z) : IsSquare z := by
  rcases h with h|h|h <;> rw [h]
  · exact ⟨1,by decide⟩
  · exact ⟨3,by decide⟩
  · exact ⟨2,by decide⟩

lemma twoHits {p : ℕ} {x y : ℤ} (he : (p:ℤ)=2*x^2-y^2)
    (h₁ : Hit ((x+2*y:ℤ):ZMod 7)) (h₂ : Hit ((x-2*y:ℤ):ZMod 7)) :
    IsSquare (p:ZMod 7) := by
  have hp := congrArg (fun z : ℤ => (z:ZMod 7)) he
  push_cast at hp h₁ h₂
  have hh : ∀ a b : ZMod 7, Hit (a+2*b) → Hit (a-2*b) → Hit (2*a^2-b^2) := by
    unfold Hit; decide
  rw [hp]
  exact hitSquare (hh _ _ h₁ h₂)

theorem ofPrimeHits {p : ℕ} (hp : p.Prime) (h₈ : p%8=7) (hl : 7<p)
    {x y : ℤ} (hx : 0<x) (he : (p:ℤ)=2*x^2-y^2)
    (h₁ : Hit ((x+2*y:ℤ):ZMod 7)) (h₂ : Hit ((x-2*y:ℤ):ZMod 7)) : Good p := by
  have : Fact p.Prime := ⟨hp⟩
  have hs := (reciprocity (q:=p) (by omega) (by omega)).mpr (twoHits he h₁ h₂)
  have ht : IsSquare (2:ZMod p) := (ZMod.exists_sq_eq_two_iff (by omega)).mpr (.inr h₈)
  have hr : IsSquare (-14:ZMod p) := by rw [show (-14:ZMod p)=2*(-7) by ring]; exact ht.mul hs
  exact ofHit hp.squarefree hp.pos hr hx he h₁

def Restriction (n : ℕ) : Prop :=
  (n.Prime → n%8=7 → ∃ x y : ℤ, 0<x ∧ (n:ℤ)=2*x^2-y^2) ∧
  ∀ x y : ℤ, 0<x → (n:ℤ)=2*x^2-y^2 → Hit ((x+2*y:ℤ):ZMod 7) →
    ¬IsSquare (-14:ZMod n) ∧ (n.Prime → n%8=7 → ¬Hit ((x-2*y:ℤ):ZMod 7))

lemma failure {n : ℕ} (hs : Squarefree n) (hl : 7<n) (hf : ¬Good n) : Restriction n := by
  constructor
  · intro hp h₈
    have : Fact n.Prime := ⟨hp⟩
    exact pellTwo hp.pos ((ZMod.exists_sq_eq_two_iff (by omega)).mpr (.inr h₈))
  intro x y hx he h₁
  exact ⟨fun hr => hf (ofHit hs (by omega) hr hx he h₁),
    fun hp h₈ h₂ => hf (ofPrimeHits hp h₈ hl hx he h₁ h₂)⟩

end FourSquareRefinement.Seven
