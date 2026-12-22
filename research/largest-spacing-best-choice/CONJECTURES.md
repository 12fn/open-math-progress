# Further patterns, all unproven here

These are observations beyond the theorem, with no claim of novelty. In particular, some finite-rule properties might already appear in the inaccessible part of Lin's paper. Write $p_n$ for the spacing value, $v_n$ for the independent value, $h_n=p_n-v_n$, and $t_m$ for the fraction of the remaining stick at which to take a record with $m$ later draws. Write $D^2a_j=a_j-2a_{j+1}+a_{j+2}$.

Run `python check.py certificate.json` for every range below. The integer table in `checked.txt` gives the values and differences at scale $10^{15}$, with each value rounded to nearest and the differences taken after rounding. The cut integers in `certificate.json` are at scale $10^{24}$ with proved errors at most $10^{-17}$ in the fractions. The checker compares differences with strict margins covering these errors. To regenerate proposals run `python -B generate.py > trial.json` then `python check.py trial.json`.

## 1. Unproven shape of the advantage

I conjecture $`h_{n+1}<h_n`$ for every $n\ge3$, with $D^2h_n>0$ for every $n\ge5$. The first inequality holds for $3\le n\le13$, the second for $5\le n\le12$. The peak among these horizons is at 3, with $h_2=0.25$, $h_3$ about 0.26808844, $h_4$ about 0.26099376 and $h_{14}$ about 0.17113858. The steady shrinking of the decrements after the first few terms, together with the positive advantage tending to zero, motivates this conjecture.

Revealing the minimum compares the values at successive horizons, but gives no comparison of the **cost** of withholding that information in the two different games. The coupling bounds each advantage separately, with no control of its first difference. An attempt to simplify the spacing recursion by taking the first future exceedance broke down when the later fractional cut rose above the outside record. The full recursion fixes the computation but entails a changing set of polynomial pieces. I found no sign comparison there across horizons.

## 2. Unproven convexity of values and cuts

I conjecture $D^2p_n>0$ for $n\ge2$, $D^2v_n>0$ for $n\ge1$, and $D^2t_m>0$ for $m\ge1$. Certified ranges are $2\le n\le12$, $1\le n\le12$ and $1\le m\le11$, respectively. All three sequences show consistently shrinking drops across the indicated ranges. The spacing sequence starts with equal values at 1 and 2, which explains the restriction on its starting index.

The minimum argument orders spacing values and cuts but the shift of the outside record depends on the realized minimum and the dimension. Iterating that comparison did not bound the difference of the losses. In the independent gain integral the factor $u^{n-1}$ is convex as a sequence in $n$, but the sum of positive gains acquires a new term with each horizon. The terms from changing the upper index do not have the required pointwise sign. The finite checks above are the evidence for these statements.

## 3. The true size of the advantage

The proof gives $p_n-v=O(\log n/\sqrt n)$. Numerics suggest that the real order is $(\log n)^2/n$, with a constant near 0.25 to 0.28. In a floating-point grid program run on our other machine, $n(p_n-v)/(\log n)^2$ stays between 0.254 and 0.255 from $n=1600$ to $n=12800$. These values are not certified, and we have no proof of a matching bound in either direction.

The initial count-based spacing computation was discarded. Its outputs provide no evidence for any conjecture. Strict advantage and strict decrease of the spacing value after two, and strict decrease of the cuts, are proved in §7 of the paper.
