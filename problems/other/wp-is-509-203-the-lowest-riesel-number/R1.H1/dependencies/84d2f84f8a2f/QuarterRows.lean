import DescOk
namespace RieselBatch

theorem shorter {k n j y} (i : ℕ) (h : Reach k n j y) (hi : i ≤ j) : Reach k n i y := by
  obtain ⟨s,hs⟩ := h
  exact ⟨fast k n s (j-i), by rw [← fast_add,Nat.sub_add_cancel hi,hs]⟩

def quarterSeed (k n : ℕ) := scaled k n (trim k n (canonical k n))

def QuarterReady (r : TaskRow) : Prop :=
  let (k,n,u,j,y) := r
  Reach k n j y ∧ (1 ≤ k ∧ k < 509203) ∧ (100000 ≤ n ∧ n ≤ 24000000) ∧ (k*2^(n%2))%3 = 2 ∧
    (u^3 < k*2^(n%3) ∧ k*2^(n%3) < (u+1)^3) ∧ j ≤ quarter n

def quarterSum : List TaskRow → ℕ
  | [] => 0
  | (k,n,_,j,y)::rs => wide k n y (quarter n-j) + quarterSum rs

theorem quarter_cons {k n u j y} {rs : List TaskRow}
    (h : Reach k n j y)
    (e : (1 ≤ k ∧ k < 509203) ∧ (100000 ≤ n ∧ n ≤ 24000000) ∧ (k*2^(n%2))%3 = 2 ∧
         (u^3 < k*2^(n%3) ∧ k*2^(n%3) < (u+1)^3) ∧ j ≤ quarter n)
    (hr : ∀ r ∈ rs, QuarterReady r) : ∀ r ∈ (k,n,u,j,y)::rs, QuarterReady r := by
  intro r hm
  rcases List.mem_cons.mp hm with rfl|h'
  · exact ⟨h,e⟩
  · exact hr _ h'

theorem quarterSum_ok {rs : List TaskRow} (ha : ∀ r ∈ rs, QuarterReady r)
    (h : quarterSum rs = 0) : ∀ k ∈ rs.map Prod.fst, Success k := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rcases r with ⟨k,n,u,j,y⟩
    rw [quarterSum,Nat.add_eq_zero_iff] at h
    obtain ⟨hr,hk,hn,hm,hc,hj⟩ := ha _ (List.mem_cons_self)
    exact extend (quarter_end k n u j y hr ⟨hk,hn,hm,hc,hj,h.1⟩)
      (ih (fun r he => ha r (List.mem_cons_of_mem _ he)) h.2)

end RieselBatch
#print axioms RieselBatch.quarterSum_ok
#print axioms RieselBatch.quarter_cons
#print axioms RieselBatch.shorter
