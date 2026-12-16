import PieceSum
namespace RieselBatch

def gapSteps (D : ℕ) : ℕ → List Piece → ℕ
  | j, [] => D-j
  | j, (p,w,_,_)::ps => p-j + gapSteps D (p+w) ps

def certifiedSteps : List Piece → ℕ
  | [] => 0
  | (_,w,_,_)::ps => w + certifiedSteps ps

theorem steps_partition {k n D j ps} (h : Ordered k n D j ps) :
    gapSteps D j ps + certifiedSteps ps = D-j := by
  induction ps generalizing j with
  | nil => simp [gapSteps,certifiedSteps]
  | cons r ps ih =>
    rcases r with ⟨p,w,x,y⟩
    rw [Ordered] at h
    obtain ⟨hp,hw,_,ht⟩ := h
    have := ih ht
    rw [gapSteps,certifiedSteps]
    omega

def gapCount : List TaskRow → List (List Piece) → ℕ
  | (k,n,_,j,_)::rs, ps::rest => gapSteps (tuned k n) j ps + gapCount rs rest
  | _, _ => 0

def prefixRemainder : List TaskRow → ℕ
  | [] => 0
  | (k,n,_,j,_)::rs => (tuned k n - j) + prefixRemainder rs

theorem gapCount_eq {rs groups} (h : Linked rs groups) :
    gapCount rs groups + (groups.map certifiedSteps).sum = prefixRemainder rs := by
  induction rs generalizing groups with
  | nil =>
    cases groups with
    | nil => rfl
    | cons p ps => simp [Linked] at h
  | cons r rs ih =>
    rcases r with ⟨k,n,u,j,y⟩
    cases groups with
    | nil => simp [Linked] at h
    | cons ps rest =>
      rw [Linked] at h
      have hh := steps_partition h.1
      have ht := ih h.2
      rw [gapCount,List.map_cons,List.sum_cons,prefixRemainder]
      omega

end RieselBatch
#print axioms RieselBatch.steps_partition
#print axioms RieselBatch.gapCount_eq
