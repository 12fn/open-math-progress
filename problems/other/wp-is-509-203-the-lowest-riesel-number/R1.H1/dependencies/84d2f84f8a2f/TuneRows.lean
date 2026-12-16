import TuneOk
namespace RieselBatch

def tunedReady (r : TaskRow) : Bool :=
  let (k,n,_,j,_) := r
  fits k n && decide (j ≤ tuned k n)

def origin (k n j y : ℕ) :=
  if j = 0 then scaled k n (tuneStart k n (canonical k n)) else y

def tunedSum : List TaskRow → ℕ
  | [] => 0
  | (k,n,_,j,y)::rs =>
    wide k n (origin k n j y) (tuned k n-j) + tunedSum rs

theorem origin_ok {k n j y} (h : Reach k n j y) :
    Reach k n j (origin k n j y) := by
  by_cases hj : j=0
  · subst j
    exact reach_start
  · simpa only [origin,if_neg hj] using h

theorem tunedSum_ok {rs : List TaskRow} (ha : ∀ r ∈ rs, QuarterReady r)
    (he : rs.all tunedReady = true) (h : tunedSum rs = 0) :
    ∀ k ∈ rs.map Prod.fst, Success k := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rcases r with ⟨k,n,u,j,y⟩
    rw [tunedSum,Nat.add_eq_zero_iff] at h
    obtain ⟨hr,hk,_,hm,hc,_⟩ := ha _ (List.mem_cons_self)
    simp only [List.all_cons,tunedReady,Bool.and_eq_true,decide_eq_true_eq] at he
    exact extend (tuned_end k n u j _ (origin_ok hr) ⟨hk,he.1.1,hm,hc,he.1.2,h.1⟩)
      (ih (fun r he => ha r (List.mem_cons_of_mem _ he)) he.2 h.2)

end RieselBatch
#print axioms RieselBatch.tunedSum_ok
#print axioms RieselBatch.origin_ok
