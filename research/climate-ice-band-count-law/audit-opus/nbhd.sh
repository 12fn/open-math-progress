# total equilibria near Q*, against 2R/(|dQ| + V cos(pi/8)|alpha|) and the ceiling C/|alpha|. Three merged grids; union by re-scan.
sed 's/g\[c++\]=lo+(hi-lo)\*i\/n;/{g[c++]=lo+(hi-lo)*i\/n;g[c++]=T0-1.2+2.4*i\/n;g[c++]=T0-.25+.5*i\/n;}/; s/sizeof(R)\*(2\*tot+10)/sizeof(R)*(4*tot+10)/' census.c > census2.c
gcc -O3 -fopenmp -march=native -ffast-math -fno-finite-math-only -o census2 census2.c -lm
for t in "0.05 0" "-0.05 0" "0.1 0" "-0.1 0" "0.2 0" "-0.2 0" "0.4 0" "-0.4 0" "0.8 0" "0 0.0005" "0 0.001" "0 -0.002" "0 0.005" "0.1 0.001" "-0.1 0.001"; do set -- $t
 q=$(python3 -c "print(repr(297.39119482385025+$1))"); p=$(python3 -c "from math import *;print(round(2*18.2193732/(abs($1)+113.6426112*cos(pi/8)*abs($2)),2), 'C/|a|=%.2f'%(0.1735309/abs($2)) if $2 else '')")
 DEC=4.5 ./census2 $q -39.0158 150000 -1 $2 > tmp.txt; echo "dQ,alpha=$t pred $p | $(grep TOTAL tmp.txt) $(grep -o 'maxN [0-9]*' tmp.txt)"
 echo "   N>0 with count != (1,1): $(grep maxN tmp.txt | tr ' ' '\n' | grep '^[0-9]*:' | awk -F'[:,]' '$1>0 && ($2!=1||$3!=1)' | tr '\n' ' ')"; done; rm tmp.txt
