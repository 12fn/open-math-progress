import TwoRoots
namespace FourSquareRefinement.Cornacchia

variable {n : ℕ} [Fact n.Prime]

def tryRoot (p q : Point) (r : ZMod n) :=
  let st := run n p.N (p.dot q) 1 n (residueOf p.N (p.dot q) r)
  Fits n p.N (p.dot q) q.N st ∧ sign p q st.1 st.2

def PairTest (n : ℕ) [Fact n.Prime] (p q : Point) :=
  let D := p.N*q.N-(p.dot q)^2
  let z := -(D:ZMod n)
  let s := z^((n+1)/4)
  5 ≤ D ∧ s^2=z ∧ (tryRoot p q s ∨ tryRoot p q (-s))

lemma primeTest (ho : n%4=3) (hl : 64<n) {f : Spin} {p q : Point}
    (hf : Small n f) (hb : f.Fixed p q) : Test n p q ↔ PairTest n p q := by
  unfold Test PairTest
  dsimp only
  apply and_congr_right
  intro _
  exact classesTwo ho hb.pos (smallBound hl hf hb).2.2 (fun d N h =>
      let st := run n p.N (p.dot q) d N h
      Fits n p.N (p.dot q) q.N st ∧ sign p q st.1 st.2)

theorem primeSearch (ho : n%4=3) (hl : 64<n) :
    Good n ↔ Basic n ∨ ∃ f : Spin, Small n f ∧ ∀ p q : Point, f.Fixed p q → PairTest n p q := by
  have hp : Nat.Prime n := Fact.out
  rw [exactSearch hp.squarefree hl]
  refine or_congr_right (exists_congr (fun f => and_congr_right (fun hf =>
    forall_congr' (fun p => forall_congr' (fun q => ?_)))))
  exact forall_congr' (fun hb => primeTest ho hl hf hb)

end FourSquareRefinement.Cornacchia
#print axioms FourSquareRefinement.Cornacchia.primeSearch
