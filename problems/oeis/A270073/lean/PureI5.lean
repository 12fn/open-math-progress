import Pure5
namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}
variable {x y i r s : ℤ}

def obstruction (q : ℕ) (f : Spin) (x y : ℤ) :=
  bad q f ∧ (q:ℤ) ∣ Sector.left f x y

lemma local_test [Fact q.Prime] (hq : q%4=1) (h : f.Produces g v) (hn : v.N=n)
    (hs : Squarefree n) (hxy : i*x+j*y=1) :
    ∃ k : ℕ, ¬obstruction q (f.addMul g k (-1)) x y := by
  by_cases h' : (v.x:ZMod q)=0 ∧ (v.y:ZMod q)=0 ∧ (v.N:ZMod q)=0
  · have hz := unit_z hn hs h'.1 h'.2.1 h'.2.2
    rw [← h.2.2.2.1,Z] at hz
    push_cast at hz
    by_contra! he
    have ht (k : ℕ) : ((k:ZMod q)*f.c-g.c)^2*y-((k:ZMod q)*f.a-g.a)^2*x=0 := by
      have hd := (he k).2
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Sector.left] at hd
      simpa [addMul,sub_eq_add_neg] using hd
    have h₀ : (g.c:ZMod q)^2*y-(g.a:ZMod q)^2*x=0 := by simpa using ht 0
    have h₂ := Circle.two_ne (Fact.out : q.Prime) (by omega)
    obtain ⟨hx,hy⟩ := polar_two h₂ hz h₀ (by simpa using ht 1) (by simpa using ht 2)
    have heq := congrArg (fun t : ℤ => (t:ZMod q)) hxy
    simp [hx,hy] at heq
  obtain ⟨k,hk⟩ := choice hq h h'
  exact ⟨k,fun he => hk he.1⟩

lemma test_congr {a b : ℕ} (he : a ≡ b [MOD q]) :
    obstruction q (f.addMul g a (-1)) x y ↔ obstruction q (f.addMul g b (-1)) x y := by
  have hq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  simp only [obstruction,bad,A,C,pivot,← ZMod.intCast_zmod_eq_zero_iff_dvd,
    Sector.left,addMul]
  push_cast
  rw [hq]

end FourSquareRefinement.Avoid
