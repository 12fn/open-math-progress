import PolarLink5
namespace FourSquareRefinement.Clifford
open Spin Point
variable {v u : Point} {f g : Spin}

lemma fourth_small {x : ℤ} (h : x^4<16) : -1≤x ∧ x≤1 := by
  have h' : x^2<4 := by nlinarith
  constructor <;> nlinarith

lemma low_table (hp : 0<f.K) (h : f.K≤10) :
    f.K=1 ∨ f.K=2 ∨ f.K=4 ∨ f.K=5 ∨ f.K=8 ∨ f.K=10 := by
  obtain ⟨a,b,c,d⟩ := f
  simp only [K] at hp h ⊢
  have ha := pow_nonneg (sq_nonneg a) 2
  have hb := pow_nonneg (sq_nonneg b) 2
  have hc := pow_nonneg (sq_nonneg c) 2
  have hd := pow_nonneg (sq_nonneg d) 2
  have h₁ := sq_nonneg (a*b-c*d)
  have h₂ := sq_nonneg (a*b+c*d)
  rw [← pow_mul,show 2*2=(4:ℕ) by rfl] at ha hb hc hd
  obtain ⟨al,au⟩ := fourth_small (x:=a) (by linarith)
  obtain ⟨bl,bu⟩ := fourth_small (x:=b) (by linarith)
  obtain ⟨cl,cu⟩ := fourth_small (x:=c) (by linarith)
  obtain ⟨dl,du⟩ := fourth_small (x:=d) (by linarith)
  clear ha hb hc hd h₁ h₂
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    revert hp h <;> decide

end FourSquareRefinement.Clifford
