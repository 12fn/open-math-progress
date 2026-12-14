import Basic
#print List.count_cons
#print List.count_singleton
#check beq_iff_eq
#check beq_eq_decide_eq
#check List.reverse_flatten
#check List.flatten_reverse
example (a b : ℕ) : ([(a,b)] : List (ℕ×ℕ)).count (2,2) = if a=2 ∧ b=2 then 1 else 0 := by
  by_cases ha : a=2 <;> by_cases hb : b=2 <;> simp [ha,hb,eq_comm,List.count_cons,List.count_singleton]
