# mutation tests in copies of the replay folder
set -u
S=$(cd "$(dirname "$0")/.." && pwd)  # expects a replay/ copy of the page here
t(){ name=$1; cmd=$2; mode=${3:-all}; d=$S/mut/w; rm -rf $d; mkdir $d; cp $S/replay/*.py $S/replay/*.hpp $S/replay/*.cpp $S/replay/scope $S/replay/quad.txt $S/replay/sample $S/replay/run.sh $d; cp -r $S/replay/data $S/replay/base $d; cd $d; eval "$cmd"
 v=$(timeout 300 python3 -B verify.py > v.log 2>&1; echo $?); c=$(timeout 200 python3 -B checks.py > c.log 2>&1; echo $?); k=$(timeout 200 python3 -B crosscheck.py > k.log 2>&1; echo $?)
 same=$(cmp -s v.log $S/replay/verification.log && echo same || echo differs)
 echo "$name | verify exit $v (log $same) | checks $c | crosscheck $k | $(grep -h Error v.log c.log k.log | cut -c1-90 | tr '\n' ';')"; cd $S; }
P="python3 $S/mut/pert.py"
t "none (control)" ":"
t "F entry node 26 slab 3 +2^-8" "$P data/3.txt 26 0 312"
t "F entry node 26 slab 3 +2^-20" "$P data/3.txt 26 0 300"
t "F entry node 26 slab 3 +2^-45" "$P data/3.txt 26 0 275"
t "quartic coeff node 26 slab 3 +2^-10" "$P data/3.txt 26 16 310"
t "quartic coeff node 26 slab 5 +2^-10" "$P data/5.txt 26 16 310"
t "delete a row slab 2" "sed -i 26d data/2.txt"
t "swap two rows slab 2" "sed -i '26{h;d};27{G}' data/2.txt"
t "delete slab file 4" "rm data/4.txt"
t "drop slab 4 from verify loop" "sed -i 's/for i in range(6):scan(i)/for i in (0,1,2,3,5):scan(i)/' verify.py"
t "shorten slab 4 to 0.46" "sed -i 's/Q(47,100)/Q(46,100)/' scan.py"
t "sign of whole quartic" "sed -i 's/W=\[hor(c,x)+fuzz(err) for c in coeff\[16:\]\]/W=[-(hor(c,x)+fuzz(err)) for c in coeff[16:]]/' enclose.py"
t "sign of B" "sed -i 's#contract(W,U,V)/2#-contract(W,U,V)/2#' pieces.py"
t "sign of C" "sed -i 's#contract(W,V,V)/8#-contract(W,V,V)/8#' pieces.py"
t "sign h0 term in E" "sed -i 's/T(W,x,y,y,z)+h\*/T(W,x,y,y,z)-h*/' relations.py"
t "sign of theta-dot weight" "sed -i 's/d=sign\*((mp/d=-sign*((mp/' pieces.py"
t "sign of reversal in M" "sed -i 's/a\*(-R\[i\]\*R\[j\])/a*(R[i]*R[j])/' enclose.py"
