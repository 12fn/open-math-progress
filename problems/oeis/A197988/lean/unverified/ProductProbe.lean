import Basic
#print Finset.sum_product
#check Finset.sum_product
#check Finset.sum_product'
example (n : ℕ) (f : ℕ×ℕ → ℕ) : (∑ t ∈ (Finset.range n).product (Finset.range n), f t)=∑a∈Finset.range n,∑b∈Finset.range n,f (a,b) := by
  exact Finset.sum_product _ _ _
example (n : ℕ) : (∑ a ∈ (Finset.range n).product ((Finset.range n).product (Finset.range n)), if (a.1+a.2.1+a.2.2)%3=1 then 1 else 0)= ∑a∈Finset.range n,∑b∈Finset.range n,∑c∈Finset.range n,if (a+b+c)%3=1 then 1 else 0 := by
  rw [Finset.sum_product (Finset.range n) ((Finset.range n).product (Finset.range n)) (fun a => if (a.1+a.2.1+a.2.2)%3=1 then (1:ℕ) else 0)]
  apply Finset.sum_congr rfl
  intro a ha
  exact Finset.sum_product _ _ _
