import FixedBasis
namespace FourSquareRefinement.Cornacchia

def sign (p q : Point) (a b : ℤ) :=
  0 ≤ (p.comb q a b).x*(p.comb q a b).y

lemma signNeg (p q : Point) (a b : ℤ) (h : sign p q a b) : sign p q (-a) (-b) := by
  simp only [sign,Point.comb] at *
  linarith

def Small (n : ℕ) (f : Spin) : Prop :=
  0 < f.H ∧ 3*f.H^2 ≤ 32*(n:ℤ) ∧ 0 < f.K ∧ f.K ≤ 12*(n:ℤ) ∧ ¬3 ∣ f.K

def Test (n : ℕ) (p q : Point) : Prop :=
  5 ≤ p.N*q.N-(p.dot q)^2 ∧
  ∃ d N h : ℤ, Class n p.N (p.dot q) q.N d N h ∧
    let st := run n p.N (p.dot q) d N h
    Fits n p.N (p.dot q) q.N st ∧ sign p q st.1 st.2

def Search (n : ℕ) :=
  ∃ f : Spin, Small n f ∧ ∀ p q : Point, f.Fixed p q → Test n p q

variable {n : ℕ} {f : Spin} {p q : Point}

lemma smallBound (hl : 64<n) (hf : Small n f) (hb : f.Fixed p q) :
    0 < p.N*q.N-(p.dot q)^2 ∧ ¬3 ∣ p.N*q.N-(p.dot q)^2 ∧ p.N < n := by
  obtain ⟨_,_,hK,hK',hu⟩ := hf
  have hd := hb.det
  have hn : (64:ℤ)<n := by omega
  have h₁ : p.N*q.N-(p.dot q)^2 ≤ 12*(n:ℤ) := by omega
  exact ⟨by omega,by omega,by nlinarith [hb.bound]⟩

lemma test_iff (hs : Squarefree n) (hl : 64<n) (hf : Small n f) (hb : f.Fixed p q) :
    Test n p q ↔ 5 ≤ p.N*q.N-(p.dot q)^2 ∧
      ∃ a b : ℤ, (p.comb q a b).N=n ∧ sign p q a b := by
  unfold Test
  refine and_congr_right (fun hD => ?_)
  rw [← detects hs hb.pos (smallBound hl hf hb).2.2 hD (sign p q) (signNeg p q)]
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  rw [Point.norm_comb]
  exact and_congr (by unfold F; constructor <;> intro h <;> linarith) Iff.rfl

end FourSquareRefinement.Cornacchia
