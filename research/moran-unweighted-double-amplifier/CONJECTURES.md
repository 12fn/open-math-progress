# Beyond the certified results

**All universal statements below are unproved.** Write $G_\ell$ for a
hub with one leaf and two paths to separate triangles, with $\ell$
internal vertices on each path. Write $P_\ell$ for the graph after
removing the leaf. For either graph let $B,D$ denote the derivative
at 1 of the fixation advantage over the complete graph of that graph's
order, under Bd and dB respectively. A strictly positive pair suffices
for simultaneous amplification on a graph-dependent right neighborhood.

## Evidence and reproduction

From the project root run `python3 -I -B survey/test.py`. It checks
the certificates, the full [data table](survey/results.tsv), the
order comparisons and a mutation. The exact ranges are every integer
0 through 120 for both families and 150, 180, 200, 240, 300 additionally
for $G$. For the table below and the data file, multiply each endpoint
by $10^{-9}$. Endpoints enclose the derivative **differences**. See [proof.md](proof.md) for the enclosure
argument and [README.md](README.md) for regeneration commands.

| Family | $\ell$ | $10^9 B$ | $10^9 D$ |
|---|---:|---:|---:|
| $G$ | 46 | [844041, 844043] | [−7105, −7101] |
| $G$ | 47 | [817352, 817355] | [14788, 14791] |
| $G$ | 60 | [565367, 565371] | [195263, 195267] |
| $G$ | 89 | [308602, 308608] | [304156, 304165] |
| $G$ | 90 | [303318, 303325] | [305110, 305119] |
| $G$ | 103 | [246175, 246177] | [310461, 310464] |
| $G$ | 104 | [242519, 242522] | [310456, 310459] |
| $G$ | 120 | [194306, 194317] | [305589, 305604] |
| $G$ | 200 | [88424, 88450] | [246942, 246982] |
| $G$ | 300 | [47882, 47941] | [188999, 189086] |
| $P$ | 3 | [862687, 862688] | [−4132060, −4132059] |
| $P$ | 4 | [−1009426, −1009425] | [−1097610, −1097609] |
| $P$ | 5 | [−2202018, −2202017] | [946199, 946200] |
| $P$ | 60 | [−2053828, −2053825] | [2952345, 2952349] |
| $P$ | 120 | [−1175730, −1175719] | [1722971, 1722986] |

## 1. Eventual simultaneous amplification in this family — unproved

I conjecture $B(G_\ell)>0$ for every integer $\ell\ge0$,
$`D(G_\ell)<0`$ for $0\le\ell\le46$ and $D(G_\ell)>0$ for
all $\ell\ge47$. Both advantages appear
to tend to zero. The last five widely separated tests all give both
signs positive, even as each advantage decreases.

I tried the finite quadratic barriers and the meeting-time reduction
at the end of [proof.md](proof.md). The former need new coefficients
as the domain grows. The latter eliminates all the ordinary vertices
from the sign test, but their effect on the walks survives. For instance
the Bd sign requires $\tau_o+2\tau_t>9\tau_p$. The normalization of
the weighted sum of all remeeting quantities does not compare these
terms. No length-uniform bound on the signed combination was obtained.

## 2. Shape of the advantage curves — unproved

For all nonnegative integer lengths I conjecture that $B(G_\ell)$
decreases strictly and $D(G_\ell)$ increases strictly up to its unique
maximum at 103, then decreases strictly. I conjecture $B>D$ through
89 and $D>B$ from 90 on. On the entire ordered sample all these
comparisons hold with disjoint enclosures for the compared values.
In particular the dB peak is resolved even between 103 and 104.

The first pair of bounds there overlapped. Reducing the slack in the
two linear solves separated the intervals. This settles the numerical
ambiguity, but the resulting inequalities compare only the tested
lengths. The meeting-time identity gives no direct comparison of
adjacent domains because adding two vertices changes the transition
equations at both path ends. I have no proof of the required finite
difference signs outside the checked range.

## 3. Leaf removal — unproved

I conjecture that on $P_\ell$, $B$ is positive through 3, negative from
4, strictly decreasing through 12 and strictly increasing thereafter.
I expect $D$ to be negative through 4, positive from 5, strictly
increasing through 15 and strictly decreasing thereafter. Thus this
control family should never have both slopes positive. I also expect
$B(G_\ell)>B(P_\ell)$ and $`D(G_\ell)<D(P_\ell)`$ at every length.

Every one of these comparisons holds throughout the full common
sample 0 to 120. The long stretch after both extrema and the opposite
signs of the two leaf effects give the evidence. Direct comparison of
the sampled tables works length by length. In the meeting-time method
one loses the exceptional central vertices on deleting the leaf and
changes the degree and jump rates at the hub, as well as the baseline
order. I did not obtain a comparison of the two resulting meeting
times. A small auxiliary search with chords and other attachments
did not give a well-supported rule for arbitrary attachments.

There is no extrapolation here to a minimum graph order, a common
interval for growing graphs or a conjectured exact fitness cutoff.
The methods did not compute the fixation curves far from neutrality.
