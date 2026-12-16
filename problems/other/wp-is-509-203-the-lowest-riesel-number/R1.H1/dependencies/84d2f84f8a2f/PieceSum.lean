import Pieces
namespace RieselBatch

def Linked : List TaskRow → List (List Piece) → Prop
  | [], [] => True
  | (k,n,_,j,_)::rs, ps::rest => Ordered k n (tuned k n) j ps ∧ Linked rs rest
  | _, _ => False

def gapSum : List TaskRow → List (List Piece) → ℕ
  | [], [] => 0
  | (k,n,_,j,y)::rs, ps::rest =>
    skipPieces k n (tuned k n) j (origin k n j y) ps + gapSum rs rest
  | _, _ => 1

theorem gapSum_ok {rs : List TaskRow} {groups : List (List Piece)}
    (ha : ∀ r ∈ rs, QuarterReady r) (hl : Linked rs groups) (hz : gapSum rs groups = 0) :
    tunedSum rs = 0 := by
  induction rs generalizing groups with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨k,n,u,j,y⟩
    cases groups with
    | nil => simp [gapSum] at hz
    | cons ps rest =>
      rw [Linked] at hl
      rw [gapSum,Nat.add_eq_zero_iff] at hz
      obtain ⟨_,hk,hn,_⟩ := ha _ List.mem_cons_self
      have hp : 2^2 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by omega)
      have hm : 3 ≤ k*2^n := le_trans (by omega : 3 ≤ 2^n) (Nat.le_mul_of_pos_left _ hk.1)
      rw [tunedSum,Nat.add_eq_zero_iff]
      exact ⟨skipPieces_ok hm hl.1 hz.1,
        ih (fun r hr => ha _ (List.mem_cons_of_mem _ hr)) hl.2 hz.2⟩

end RieselBatch
#print axioms RieselBatch.gapSum_ok
