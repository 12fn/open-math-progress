# DONE

The requested tightening and documented free-table correction are complete. The interval is strictly inside the earlier one and the computations cover every filled cell of both archived free tables. The paper argument also explains how to detect the errors from small residues. The uncertainty about bibliographic priority has no bearing on these proofs.

**Best lead for further precision.** Use successive even cyclic widths in the trace ratio. For even $w\ge4$, the same proof gives
```math
\left(\frac{\rho(B_{w+2})}{\rho(B_w)}\right)^{1/8}
\le \eta \le \rho(B_{w+2})^{1/(4(w+2))}.
```
Indeed apply the power comparisons of §3 with the positive Perron vectors and use the even moments of orders w and w+2. The finite verification cost is the main obstacle. To move to 24 and 26 under the same memory cap, use an exact packed-limb verifier or block the disjointness transforms. The current verifier expands the full vector to Python integers. The producer would need wider intermediates or a more conservative scaling rule, and vectors would need to be chunked again. No width-26 calculation is claimed.

**Harder follow-up.** Can one give explicit constants $C,c>0$ bounding the width of the above interval by $C\exp(-cw)$ for all even $w\ge 4$ on this lattice? A possible starting point is an explicit boundary-influence estimate for the change in free energy upon closing a strip. A bound on correlations needs an argument controlling this particular ratio of partition functions. I have not proved such an error estimate.
