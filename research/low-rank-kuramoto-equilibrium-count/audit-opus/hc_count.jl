# Independent homotopy count. For generic complex K of rank <= r and generic b:
#  (1) polyhedral/monodromy solve, (2) interval certification of distinct simple solutions.
# Upper-bound evidence: all binom(2n-2,n-1) paths from a generic symmetric K to a rank-r K.
# Usage: julia hc_count.jl n r seed
using HomotopyContinuation, LinearAlgebra, Random
n,r,seed = parse.(Int, ARGS[1:3]); Random.seed!(seed)
@var z[1:n-1] k[1:n,1:n] b[1:n-1]
Z = [z; 1]
sym(i,j) = i<j ? k[i,j] : k[j,i]
# clear the denominators only by z_i^-1 style Laurent terms: use y = 1/z as extra unknowns
@var y[1:n-1]; Y=[y;1]
F = System([[z[i]*y[i]-1 for i in 1:n-1];
  [sum(sym(i,j)*(Z[i]*Y[j]-Z[j]*Y[i]) for j in 1:n if j!=i) - b[i] for i in 1:n-1]];
  variables=[z;y], parameters=[[k[i,j] for i in 1:n for j in i+1:n]; b])
par(K,b)=[[K[i,j] for i in 1:n for j in i+1:n]; b]
function lowrank(r); V=randn(ComplexF64,n,r); V*transpose(V); end
C(n,r)=sum(binomial(n,p)*sum(binomial(p-1,j)*binomial(n-p-1,j) for j in 0:r-1) for p in 1:n-1)
full=binomial(2n-2,n-1)
# start: generic K, start pair found by choosing z and solving linearly for b, then monodromy
K0=lowrank(n); z0=randn(ComplexF64,n-1); Z0=[z0;1]; Y0=1 ./ Z0
b0=[sum(K0[i,j]*(Z0[i]*Y0[j]-Z0[j]*Y0[i]) for j in 1:n) for i in 1:n-1]
t=@elapsed M=monodromy_solve(F,[[z0;1 ./ z0]],par(K0,b0);target_solutions_count=full,show_progress=false,seed=UInt32(seed),timeout=3000.0)
println("n=$n r=$r generic K: monodromy ",nsolutions(M)," of ",full," t=",round(t))
K1=lowrank(r); b1=randn(ComplexF64,n-1); p1=par(K1,b1)
t=@elapsed R=solve(F,solutions(M);start_parameters=par(K0,b0),target_parameters=p1,show_progress=false,seed=UInt32(seed))
S=solutions(R;only_nonsingular=true)
println("  paths ",length(path_results(R)),": finite nonsingular ",length(S),", singular ",nsingular(R),", at infinity ",nat_infinity(R),", failed ",nfailed(R)," t=",round(t))
t=@elapsed c=certify(F,S,p1;show_progress=false)
println("  certified distinct: ",ndistinct_certified(c),"  formula ",C(n,r),"  ",ndistinct_certified(c)==C(n,r) ? "OK" : "DIFF"," t=",round(t)); flush(stdout)
