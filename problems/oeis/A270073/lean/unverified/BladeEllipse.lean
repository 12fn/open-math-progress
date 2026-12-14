import BladeCost
namespace FourSquareRefinement.Blade

def sector (b : Bool) (A l : ℤ) := if b then A^2 ≤ l^2 else l^2 ≤ A^2
def hit (n : ℕ) (b : Bool) (q : Spin) :=
  ∃ l : ℤ, cost q+l^2=2*(n:ℤ) ∧ sector b q.a l
def target (n : ℕ) (p d : Spin) := cost d*(2*(n:ℤ)-cost p)+inner p d^2
def ellipse (n : ℕ) (b : Bool) (p d : Spin) :=
  ∃ M l : ℤ, M^2+cost d*l^2=target n p d ∧ cost d ∣ M-inner p d ∧
    sector b (cost d*p.a+(M-inner p d)*d.a) (cost d*l)

variable {n : ℕ} {p d : Spin} {b : Bool} {k l : ℤ}

lemma squareTest (hd : 0 < cost d) :
    cost (step p d k)+l^2=2*(n:ℤ) ↔
    (inner p d+cost d*k)^2+cost d*l^2=target n p d := by
  rw [costStep,target]
  constructor
  · intro h; linear_combination cost d*h
  intro h
  apply mul_left_cancel₀ hd.ne'
  linear_combination h

lemma sectorScale (b : Bool) (x y : ℤ) {c : ℤ} (hc : 0 < c) :
    sector b (c*x) (c*y) ↔ sector b x y := by
  cases b <;> simp only [sector,Bool.false_eq_true,if_false,if_true,mul_pow,
    mul_le_mul_iff_right₀ (sq_pos_of_pos hc)]

lemma ellipseIff (hd : 0 < cost d) :
    ellipse n b p d ↔ ∃ k, hit n b (step p d k) := by
  constructor
  · rintro ⟨M,l,he,⟨k,hk⟩,hs⟩
    refine ⟨k,l,(squareTest hd).mpr (by rw [← show M=inner p d+cost d*k by linarith,he]),?_⟩
    rw [hk,show cost d*p.a+cost d*k*d.a=cost d*(step p d k).a by
      simp [step,Spin.addMul]; ring,sectorScale _ _ _ hd] at hs
    exact hs
  rintro ⟨k,l,he,hs⟩
  refine ⟨inner p d+cost d*k,l,(squareTest hd).mp he,⟨k,by ring⟩,?_⟩
  rw [show cost d*p.a+(inner p d+cost d*k-inner p d)*d.a=cost d*(step p d k).a by
    simp [step,Spin.addMul]; ring,sectorScale _ _ _ hd]
  exact hs

lemma hitReady (h : hit n b p) : Frame.Ready n (frame p) b := by
  obtain ⟨l,he,hs⟩ := h
  refine ⟨p.a,p.d,p.b,p.c,l,rfl,rfl,rfl,rfl,?_,hs⟩
  simp only [Frame.C,frame]
  unfold cost at he
  linear_combination 4*he

lemma fromReady {q : Frame} (h : Frame.Ready n q b) :
    ∃ p, q=frame p ∧ hit n b p := by
  obtain ⟨a,t,z,w,l,ha,ht,hz,hw,he,hs⟩ := h
  refine ⟨⟨a,z,w,t⟩,?_,l,?_,hs⟩
  · cases q
    simp only [frame,Frame.mk.injEq] at *
    exact ⟨ha,hz,hw,ht⟩
  simp only [Frame.C,ha,hz,hw] at he
  simp only [cost]
  linarith

end FourSquareRefinement.Blade
