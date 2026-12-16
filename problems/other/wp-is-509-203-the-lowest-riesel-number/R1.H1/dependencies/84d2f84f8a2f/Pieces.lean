import TuneRows
namespace RieselBatch

abbrev Piece := ℕ × ℕ × ℕ × ℕ

def Ordered (k n D : ℕ) : ℕ → List Piece → Prop
  | _, [] => True
  | j, (p,w,x,y)::ps =>
    j ≤ p ∧ p+w ≤ D ∧ fast k n x w = y ∧ Ordered k n D (p+w) ps

def skipPieces (k n D : ℕ) : ℕ → ℕ → List Piece → ℕ
  | j, z, [] => wide k n z (D-j)
  | j, z, (p,w,x,y)::ps =>
    if wide k n z (p-j) = x then skipPieces k n D (p+w) y ps else 1

theorem ordered_cons {k n D j p B i l ps}
    (hc : SpinChain k n B l i)
    (he : j ≤ p ∧ p+i*B ≤ D) (ht : Ordered k n D (p+i*B) ps) :
    Ordered k n D j ((p,i*B,scaled k n (atIndex l 0),scaled k n (atIndex l i))::ps) :=
  ⟨he.1,he.2,hc,ht⟩

theorem skipPieces_ok {k n D j z ps} (hm : 3 ≤ k*2^n) (h : Ordered k n D j ps)
    (hz : skipPieces k n D j z ps = 0) : wide k n z (D-j) = 0 := by
  induction ps generalizing j z with
  | nil => exact hz
  | cons r ps ih =>
    rcases r with ⟨p,w,x,y⟩
    rw [Ordered] at h
    obtain ⟨hp,hw,hs,ht⟩ := h
    rw [skipPieces] at hz
    split at hz
    next he =>
      have hr := ih ht hz
      rw [wide_eq _ _ _ _ hm] at he hr ⊢
      rw [show D-j=p-j+w+(D-(p+w)) by omega,fast_add,fast_add,he,hs,hr]
    next => contradiction

end RieselBatch
#print axioms RieselBatch.ordered_cons
#print axioms RieselBatch.skipPieces_ok
