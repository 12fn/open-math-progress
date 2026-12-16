import FifthOk
namespace RieselBatch

def shiftSeed (k n y : ℕ) :=
  advance k n ((1 <<< n)-1) ((k <<< n)-1) (depth n-finalDepth n) y

def suggested (k n : ℕ) :=
  let m := (k <<< n)-1
  advance k n ((1 <<< n)-1) m (n-2-finalDepth n) (ladder m 3 k 19).1

abbrev TaskRow := ℕ × ℕ × ℕ × ℕ × ℕ

def ReadyFor (r : TaskRow) : Prop :=
  let (k,n,u,j,y) := r
  Reach k n j y ∧ (1 ≤ k ∧ k < 509203) ∧ 732000 ≤ n ∧ (k*2^(n%2))%3 = 2 ∧
    (u^3 < k*2^(n%3) ∧ k*2^(n%3) < (u+1)^3) ∧ j ≤ finalDepth n

def leftSum : List TaskRow → ℕ
  | [] => 0
  | (k,n,_,j,y)::rs => wide k n y (finalDepth n-j) + leftSum rs

theorem ready_cons {k n u j y} {rs : List TaskRow}
    (h : Reach k n j y)
    (e : (1 ≤ k ∧ k < 509203) ∧ 732000 ≤ n ∧ (k*2^(n%2))%3 = 2 ∧
         (u^3 < k*2^(n%3) ∧ k*2^(n%3) < (u+1)^3) ∧ j ≤ finalDepth n)
    (hr : ∀ r ∈ rs, ReadyFor r) : ∀ r ∈ (k,n,u,j,y)::rs, ReadyFor r := by
  intro r hm
  rcases List.mem_cons.mp hm with rfl|h'
  · exact ⟨h,e⟩
  · exact hr _ h'

theorem leftSum_ok {rs : List TaskRow} (ha : ∀ r ∈ rs, ReadyFor r)
    (h : leftSum rs = 0) : ∀ k ∈ rs.map Prod.fst, Success k := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rcases r with ⟨k,n,u,j,y⟩
    rw [leftSum,Nat.add_eq_zero_iff] at h
    obtain ⟨hr,hk,hn,hm,hc,hj⟩ := ha _ (List.mem_cons_self)
    exact extend (final_end k n u j y hr ⟨hk,hn,hm,hc,hj,h.1⟩)
      (ih (fun r he => ha r (List.mem_cons_of_mem _ he)) h.2)

end RieselBatch
#print axioms RieselBatch.leftSum_ok
#print axioms RieselBatch.ready_cons
