import Products14
namespace FourSquareRefinement
lemma castForm {n : ℕ} {a b c u v : ℤ} (h : (n:ℤ) = a*u^2+2*b*u*v+c*v^2) (m : ℕ) :
    (n : ZMod m) = (a:ZMod m)*u^2+2*b*u*v+c*v^2 := by
  have ht := congrArg (fun x : ℤ => (x : ZMod m)) h
  push_cast at ht
  exact ht

lemma cases26 {a b c : ℤ} (ha : 0 < a) (hb : 0 ≤ b) (hab : 2*b ≤ a)
    (hac : a ≤ c) (hbound : 3*a^2 ≤ 4*26) (hd : a*c = 26+b^2) :
    (a=1 ∧ b=0 ∧ c=26) ∨ (a=2 ∧ b=0 ∧ c=13) ∨
    (a=3 ∧ b=1 ∧ c=9) ∨ (a=5 ∧ b=2 ∧ c=6) := by
  have ha' : a ≤ 5 := by nlinarith
  have hb' : b ≤ 2 := by omega
  interval_cases a <;> interval_cases b <;> norm_num at hd ⊢ <;> omega

def Forms26 (n : ℕ) :=
  (∃ u v : ℤ, (n:ℤ)=2*u^2+13*v^2) ∨ (∃ u v : ℤ, (n:ℤ)=5*u^2+4*u*v+6*v^2)

lemma ofRoot26 {n : ℕ} (hn : 0 < n) (h : IsSquare (-26 : ZMod n))
    (hs : (n:ZMod 8)=5 ∨ (n:ZMod 8)=7) : Forms26 n := by
  obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hbound,hd,he⟩ :=
    reducedOfRoot (D := 26) hn (by decide) (by simpa)
  rw [castForm he 8] at hs
  rcases cases26 ha hb hab hac hbound hd with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have hc : ∀ i j : ZMod 8, let z := 1*i^2+2*0*i*j+26*j^2
                              ¬(z=5 ∨ z=7) := by decide +kernel
    push_cast at hs
    exact (hc u v hs).elim
  · exact .inl ⟨u,v,by rw [he];ring⟩
  · have hc : ∀ i j : ZMod 8, let z := 3*i^2+2*1*i*j+9*j^2
                              ¬(z=5 ∨ z=7) := by decide +kernel
    push_cast at hs
    exact (hc u v hs).elim
  · exact .inr ⟨u,v,by rw [he];ring⟩

end FourSquareRefinement
