import sys,networkx as nx,sympy as sp
from pathlib import Path
n=int(sys.argv[1])
H=nx.read_edgelist('cert/odd%d.edges'%n,nodetype=int)
vs=list(nx.bfs_tree(H,0))
B=4*sp.Matrix(nx.to_numpy_array(H,nodelist=vs,dtype=int)).inv()
assert all(abs(x)<16 and x.is_Integer for x in B)
p=Path('lean/Witness.lean')
with p.open('w') as f:
 print(Path('lean/base').read_text(),file=f)
 print(f'abbrev V := Fin {n}\n-- Original labels in breadth-first order\n-- {vs}',file=f)
 print('def rows : List (List V) := [',',\n'.join(str(sorted(vs.index(j) for j in H[i])) for i in vs),']',file=f)
 print('def G : Graph %d := fun i => rows.getD i.val []'%n,file=f)
 print('def packed : List ℕ := [',',\n'.join(str(sum((int(B[i,j])+16)*32**j for j in range(n))) for i in range(n)),']',file=f)
 print('''def cert (i j : V) : ℤ := Int.ofNat ((packed.getD i.val 0 / 32^j.val) %% 32) - 16
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
theorem valid : Chemical G := by
  apply chemical
  have h : ∀ i ∈ List.finRange %d, LocalOK G i := by decide +kernel
  exact fun i => h i (List.mem_finRange i)
theorem insulated : Ipso G := by
  apply ipso G cert valid
  have h : ∀ i ∈ List.finRange %d, RowOK G cert i := by decide +kernel
  exact fun i => h i (List.mem_finRange i)

theorem answer : ∃ n : ℕ, Odd n ∧ ∃ g : Graph n, Chemical g ∧ Ipso g :=
  ⟨%d, ⟨%d, rfl⟩, G, valid, insulated⟩
#print axioms answer
end OddChemical'''%(n,n,n,n//2),file=f)
