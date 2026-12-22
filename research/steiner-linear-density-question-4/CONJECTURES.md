# Patterns and evidence

## Proved

* **Endpoints help strictly.** The exact ordered-word certificates and lifting theorem give $`0.29439<\alpha<0.29448`$. The supplied cyclic formula gives $5/18$. The gap exceeds $14951/900000$.
* **No asymptotic split by residue.** The positive bin construction works for every sufficiently large $v\equiv1,3\pmod6$. The only pair-count congruences needed in the proof are divisibility of the number of pairs by three and even point degrees.
* **Bin approximation.** With $a_m$ as in [the proof](proof.md), $|a_m-m\alpha|\le1$ and $`a_{2m}-2a_m\in\{-1,0,1\}`$. These are all-resolution theorems.
* **Continuous characterization.** The maximum essential lower bound on the range of three pairwise independent uniform points in the unit interval equals the same $\alpha$. This follows from the construction, compactness and binning.

## Empirical only

* For $m=4,8,16,32,64,128$, $a_m$ equals the nearest integer to $m\alpha$. Evidence is the verified prefix $1,2,5,9,19,38$ and the independent numerical enclosure, which fixes the nearest integers. At $m=2$ rounding gives 1 and $a_2=0$. There is insufficient evidence for an eventual rounding law.
* In the searches, keeping track of the relative order of the offsets within bins gave much closer bounds at moderate grid size than using only the labels. The checked ordered bounds have width $0.00009$ with at most 204 bins. The general dyadic error estimate uses intervals of width $2/m$. No enhanced convergence rate for the offset method is claimed.

## Open here

No particular rational or algebraic simplification is supported by these data. No finite-order formula for $L(v)$ or matching finite-order error estimate from below is proved. None of these issues affects the exact series or the all-orders convergence theorem.

