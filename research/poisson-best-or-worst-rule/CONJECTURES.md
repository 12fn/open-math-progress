# Signed differences of the switch delay

For $l\ge3$ let $d_l=\tau_l-(2l+1)$ and $C_k(l)=(-1)^k\Delta^k d_l=\sum_{j=0}^k(-1)^j\binom kj d_{l+j}$.

**Proved.** For every $k$, $C_k(l)>0$ for all sufficiently large $l$, and $C_k$ has at least one negative entry. For $k=0,1,2,3$ the negative entries are exactly those with $3\le l\le B_k$, where $B_0=7$, $B_1=14$, $B_2=20$ and $B_3=25$.

**A tempting pattern that fails.** For $k\le15$, on the tested range $3\le l\le203-k$, the negative entries form a single interval. This does not continue. At $k=16$ the certified cells in `switches.txt` give $`C_{16}(29)<0`$, $C_{16}(l)>0$ for $30\le l\le34$, and $`C_{16}(35)<0`$. The smallest of these magnitudes is above $4\cdot10^{-16}$ and the error is below $2^{16}\cdot10^{-32}$.

**Observed, not proved.** On $3\le l\le700-k$ the number of blocks of consecutive negative entries is 1 for $k\le15$, 2 for $16\le k\le24$, 3 for $25\le k\le43$ and 4 for $44\le k\le60$. No conjecture is made.
