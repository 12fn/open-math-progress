import ParityEntry
namespace FourSquareRefinement.Blade

variable {D n : ℕ} {b : Bool} {d p f : Spin} {r s : ℤ}

lemma clearFour (hD : simpleD D) {H : ℤ} (h : H%8=4) :
    RNorm D H ↔ ∃ M l : ℤ, M^2+D*l^2=H := by
  constructor
  · intro hr
    obtain ⟨x,y,hx⟩ := hr
    have hd : 0<(D:ℚ) := by
      have : 0<D := by unfold simpleD at hD; omega
      positivity
    have hh : (0:ℤ)≤H := by
      have : (0:ℚ)≤H := hx ▸ (by positivity : (0:ℚ)≤x^2+D*y^2)
      exact_mod_cast this
    obtain ⟨N,hN,ho⟩ : ∃ N : ℕ, H=4*N ∧ N%2=1 := ⟨H.toNat/4,by omega⟩
    rw [hN] at hx ⊢
    push_cast at hx
    exact (clearNorm hD ho).mp ⟨x/2,y/2,by linear_combination hx/4⟩
  rintro ⟨M,l,he⟩
  exact ⟨M,l,by exact_mod_cast he⟩

def exchanged (n : ℕ) (b : Bool) (p d : Spin) :=
  RNorm ((-(2*lengthD d) : ℤ):ℚ) ((-sg b*target n p d:ℤ):ℚ)

theorem tableTest (hD : simpleD D) (hcost : cost d=(D:ℤ))
    (hf : 0<wt f) (hd : Dir b f d) (hp : On b r s f p)
    (hn : sg b*r^2+6*s^2=(n:ℤ)) (h₈ : n%8=7) :
    exchanged n b p d ↔ ∃ M l : ℤ, M^2+cost d*l^2=target n p d := by
  have hdd : metric b d d=0 := by simpa using On.metricEq hf hd.hom
  have hdp : metric b d p=0 := by simpa using On.polarEq hf hd.hom hp
  have hpp := (On.metricEq hf hp).trans hn
  have hc : cost d%8=3 := by unfold simpleD at hD; omega
  have h4 := entryFour hc hdp (by omega)
  rw [exchanged,← entryEq hf hd hp hn,Int.cast_neg,← rationalTest hdd (hd.pos hf) hd.1 hdp,hcost]
  push_cast
  exact clearFour hD h4

end FourSquareRefinement.Blade
#print axioms FourSquareRefinement.Blade.tableTest
