#!/bin/bash
# NUMERICAL illustration of the unboundedness theorem: lam=1 mu=4 nu=1 Ko=1 co=ce=0, Ke=1/h, b=h^-3. usage: family.sh ENUM_BINARY
for a in "0.1 10 1000 40 30" "0.05 20 8000 70 40" "0.02 50 125000 140 40" "0.01 100 1000000 230 45" "0.005 200 8000000 400 50"; do set -- "$1" $a ${1:+}
  $1 1 4 1 $2 $4 1 $3 0 0 $5 $6 any | awk -v h=$2 'NR==1||$2<m{m=$2;r=$0} NR>1&&!d&&$2>=p{d=1;st=pr} {p=$2;pr=$0} END{split(st,x," ");printf "h=%s first stop (S F s t T) %s | least %s | loss %.1f%%\n",h,st,r,100*(x[2]/m-1)}'
done
