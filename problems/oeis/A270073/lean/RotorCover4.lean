import RotorTest4
namespace FourSquareRefinement.Rotor
open Quaternion
variable {p n m : ℕ}
variable {w v t a b : ℍ[ℤ]} {s r : ℤ}

def run (n : ℕ) (s : ℤ) (v a : ℍ[ℤ]) := reduce n (s*normSq a) (a*v)

lemma norm_input (hv : normSq v=(n:ℤ)*s) (a : ℍ[ℤ]) :
    normSq (a*v)=(n:ℤ)*(s*normSq a) := by rw [map_mul,hv]; ring

lemma run_end (hs : 0<s) (hv : normSq v=(n:ℤ)*s) (ha : small n a) :
    Terminal n (s*normSq a) (run n s v a) :=
  finish (mul_pos hs ha.1) (norm_input hv a)

theorem cover (hf : Squarefree n) (hs : 0<s) (hv : normSq v=(n:ℤ)*s)
    (hw : normSq w=n) :
    ∃ a e : ℍ[ℤ], small n a ∧ normSq e=(run n s v a).1 ∧
      (run n s v a).2*star e=(run n s v a).1 • w := by
  obtain ⟨a,b,ha,hb,_⟩ := pull hf hw hv
  obtain ⟨e,hee,hef⟩ := extraction (Nat.pos_of_ne_zero hf.ne_zero) hw
    (mul_pos hs ha.1) (norm_input hv a) hb
  exact ⟨a,e,ha,hee,hef⟩

def search (n : ℕ) (s : ℤ) (v : ℍ[ℤ]) := ∃ a : ℍ[ℤ], small n a ∧ test (run n s v a)

theorem criterion (hf : Squarefree n) (hs : 0<s) (hv : normSq v=(n:ℤ)*s) :
    Good n ↔ search n s v := by
  constructor
  · intro h
    obtain ⟨w,hw,h₁⟩ := from_good h
    obtain ⟨a,b,ha,hb,_⟩ := pull hf hw hv
    exact ⟨a,ha,test_of (Nat.pos_of_ne_zero hf.ne_zero) hw
      (mul_pos hs ha.1) (norm_input hv a) hb h₁⟩
  rintro ⟨a,ha,ht⟩
  exact test_good (run_end hs hv ha) ht


end FourSquareRefinement.Rotor
