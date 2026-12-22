# A stronger ordering question

The requested fixed-feature theorem is proved. I have one further conjecture.

**Conjecture.** For each integer $m\ge2$, let
$L_m=\lceil\binom m{\lfloor m/2\rfloor}/2\rceil$. There is a single
ordered list of $L_m$ permutations of $[m]$ such that, for **every**
$1\le h\le L_m$ and $`1\le j<m`$, the sets of the first $j$ and last $j$
entries in the first $h$ permutations together have exactly
$\min(2h,\binom mj)$ distinct values. The order of the features must
stay the same for all $h$. The theorem in [proof.md](proof.md) allows
different lists for different $h$.

## Evidence

The following are all tested sizes. For each $m$, every prefix from one
through the displayed $L_m$ and every rank from one through $m-1$ passed.
The verifier also counts the two constant labels.

| $m$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| $L_m$ | 1 | 2 | 3 | 5 | 10 | 18 | 35 | 63 | 126 | 231 | 462 |

Run `python3 -B check.py --table` and `python3 -B mutate.py`. The evidence
is in `certs/nested.txt` for 8 and 9 and `certs/extra.txt` for the other
sizes. `bash reproduce.sh` regenerates and verifies the witnesses, with
the searches run under the requested memory scope. The separate lists in
`certs/matching.txt` establish fixed-count cases only.

I find the pattern plausible because it survives both middle parities, odd
level sizes, and multiple changes of the limiting rank in the same list.
The descending computations also give a specific way to look for the
required order. The evidence is finite and the general case remains uncertain.

## Approaches and limits

* The proof's fractional weights and uncrossing yield a matching for one
  value of $t=2h$. As $h$ increases, the number of free starts changes,
  and eventually the starting rank changes. There is no extension property
  in Tutte's conclusion. Fixing earlier paths in place also breaks the
  symmetry used for the odd cuts.
* Direct swap search optimizes distinct sets at the two prefix lengths
  bracketing each half-width. It succeeded at 8 and 9. At 10, unrestricted
  swaps and then swaps within halves plus exchanges of whole rows with
  fixed complementary top pairs stalled short of the target. A failed
  heuristic run supplies no exclusion.
* I then ordered the disjoint top pairs and tried downward matchings. At
  odd central width I initially shuffled the extra pair with all others.
  This could introduce the repeated top set too early. The verifier detected
  this at $m=7$. I kept that pair last. At each lower rank $j$, match the
  first $\binom mj$ slots (two slots per feature) bijectively to the
  $j$-sets by containment, then fill the other slots arbitrarily. Such
  matchings suffice because those first slots contain each set exactly once.
  At odd widths the last needed slot falls in the next feature, as desired.
  The full-level Hall count in the proof does not apply to this restricted
  prefix of upper sets. Even coverage of each lower set by the prefix
  requires control of which upper sets appear early. Random retries found
  suitable choices for the tested extra sizes. I have no general rule
  guaranteeing all of these Hall inequalities together.
