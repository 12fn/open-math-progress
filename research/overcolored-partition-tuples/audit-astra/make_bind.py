# Output only the row statements and proof invocations, for review as Lean source.
# One row per special case, using the simplified signed exponents in (1.2).
rows=[(5,2,2),(4,4,5),(1,2,2),(3,1,6),(4,1,5),(5,3,2),(4,5,5),(1,3,2),(4,1,9)]
for i,(r,s,k) in enumerate(rows,1):
    a,b,c=-2*s*k,(3*s-2*r)*k,(r-s)*k
    lhs='y'+''.join(f' * F {d}^{-j}' for d,j in zip([1,2,4],[a,b,c]) if j<0)
    rhs=' * '.join(f'F {d}^{j}' for d,j in zip([1,2,4],[a,b,c]) if j>0) or '1'
    arg=f'{r} {s} {k}'
    print(f"""theorem check{i} (y : Z) :
    ({lhs} = {rhs} ↔ y = OC.B {arg}) ∧
    ({lhs} = {rhs} → Both y {'10 15' if i<=5 else '20 5'}) := by
  have he : {lhs} = {rhs} ↔ y = OC.B {arg} := by
    rw [← identify, cancel {min(2*r*k,3*s*k)} {min(r*k,s*k)}]
    ring_nf
  refine ⟨he,fun h => ?_⟩
  rw [he.mp h]
  exact {'I' if i<=5 else 'II'} {arg} (by simp [OC.{'first' if i<=5 else 'second'}])
""")
for i in range(1,10):
    print(f'#print axioms check{i}')
print('end\nend Audit')
