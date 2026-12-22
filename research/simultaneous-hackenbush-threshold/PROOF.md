# No finite Left-win threshold in simultaneous Hackenbush

**Result (hand proof).** Four edges give a forced draw at ordinary value $3/4$.
For every integer $h\ge1$, a tree of ordinary value $h$ has optimal extended-normal
expectation at most $2^{1-2h}-1$ and optimal expected score at most $-3h$.
Even with only one edge at the ground, arbitrarily large values fail to force a win.
Under that extra restriction, value at least 1 does ensure a strictly positive
expectation under either convention, and draws approach 1 from below.

## 1. Statement and conventions (citations)

Melissa Amber Huggan, [*Studies in Alternating and Simultaneous Combinatorial Game Theory*](https://dalspace.library.dal.ca/items/b16b7de5-7b24-4a35-939f-c75f0b7e7955),
Dalhousie PhD, 2019, [Conjecture 7.1.11, printed p. 128](https://dalspace.library.dal.ca/bitstreams/15c40c7f-9457-4678-ae90-d81f0e0fbe1c/download#page=137)
(typography normalized).

> Let $G$ be a hackenbush tree. If the CGT value of $G$ is greater than $2/3$, then $o_S(G)$ is a Left win.

The same claim appears earlier in Huggan, Nowakowski and Ottaway,
[*Simultaneous Combinatorial Game Theory*, Conjecture 1, p. 26](https://arxiv.org/pdf/1810.02870#page=26).

* **Board and turn.** Thesis pp. 79–80 (Definition 6.0.2), 122 (§7.1) and 150
  (Definition A.0.7). We use finite red-blue trees, with one designated ground
  vertex. Its degree is unrestricted. One board is played throughout. Each round
  Left chooses one blue edge and Right one red edge independently on the current
  board. Delete both and keep only the component of the ground. An edge chosen
  above the other cut is still a legal choice. There is no replacement move.
  A position is terminal exactly when at least one color is absent. Green edges
  are allowed in the general ruleset but are unnecessary here.
* **Extended normal play.** The symbol $o_S$ occurs in §6.3.1, pp. 93–94.
  Blue only, neither color, and red only mean Left win, draw, and Right win,
  respectively, with payoffs $+1,0,-1$ to Left (Definition 6.3.1). Write $N$
  for the optimal expectation. Page 94 distinguishes $N=1$ (forced win)
  from $`0<N<1`$. Page 96 cautions that expectation zero alone need not mean a draw.
* **Scoring play.** The conjecture occurs in §7.1.3, following Definition 7.1.8
  on p. 126. The terminal payoff is surviving blue count minus surviving red
  count. Its sign gives the terminal outcome $o_{SS}$ (Definitions 6.3.18 and
  6.3.21, pp. 111 and 113). Write $S$ for the optimal expected score.
* **Optimal play.** For either payoff, use continuation values as matrix entries,
  Left maximizing over row mixtures and Right minimizing over column mixtures
  (Definitions 6.1.5–7 and Theorem 6.1.8, pp. 86–87, then Definitions 6.3.1
  and 6.3.18). Branches meeting the same root do not get independent turns.
  The thesis discusses sums separately on pp. 88–92. No conjunctive sum is
  stipulated in the conjecture. In particular §4 uses one board with one root,
  as on thesis p. 122 ("rooted at a single vertex") and in Definition A.0.7,
  which puts no condition on the degree of the root.

**Hand observation.** A forced terminal win is the same event under the two
payoffs. In a finite game $N=1$ holds exactly when Left can force that event.
Indeed, every column must have value 1 against an optimal mixture, so each
row in its support has entries 1 against all columns. Apply this recursively.
Conversely a forced win gives 1. A forced win also gives $S\ge1$.
We report both expectations separately.

## 2. Ordinary values (citations and hand calculation)

Write $v$ for normal **alternating** play. We use ordinary number addition on
independent branches, and the simplest-dyadic rule (thesis §2.4, pp. 12–13,
especially the paragraph after Theorem 2.4.6). Choose the integer nearest zero
strictly between the option sets if possible, otherwise the dyadic of smallest
denominator strictly between them. For the ordinary ordinal sum see Carvalho,
Huggan, Nowakowski and Pereira dos Santos, [*Ordinal Sums, Clockwise Hackenbush,
and Domino Shave*, §1.2, p. 4](https://zenodo.org/records/10939654), Colon
Principle. It permits replacing the game **above** a fixed edge by its canonical
value in alternating play. We never do that in simultaneous play.

For clarity, all these red-blue positions are numbers. Induct on edges.
Compare any blue cut and red cut. On disjoint branches the common double cut
is strictly above the blue option and strictly below the red option by
induction on the two followers. If the blue cut is lower on the same path,
it is still available after the red cut and leads to the blue option, so the
blue option is smaller. If red is lower, its cut after blue leads to the red
option and gives the same inequality. This proves separation in every case,
with the empty case immediate.

Let $B(X)$ put one new blue edge below the root of $X$, grounding its lower
end. For dyadic $y=v(X)\ge-1$ we need only

```math
v(B(X))=F(y)=
\begin{cases}
1+y/2 & -1\le y\le0,\\
1+y & y\ge0 .
\end{cases}
```

**Hand proof.** Use the canonical form of $y$ above the edge. The base cut is
a Left option to 0. At 0 the answer is 1, at $-1$ the options are $0\mid1$,
and each positive integer gives the preceding answer plus 1 by simplicity.
For a noninteger of denominator $2^q$ in lowest terms, the canonical neighbors
are $y\pm2^{-q}$. Their images by induction lie in the same linear piece,
possibly at its endpoints. Since the numerator of $y$ is odd, they are
consecutive multiples of **twice** the transformed step, that is of $2^{-q}$
on the lower piece and of $2^{1-q}$ on the upper piece. Their midpoint is
therefore simplest, and the extra
Left option 0 does not change it. This proves the formula. A red bottom
edge always gives a negative value since Right can cut it to 0.

## 3. The fork and infinitely many draws (hand proof)

A twig means a blue edge with just one red edge above it. The smallest example
has the following shape. Letters label edges.

```text
               z
               | R tip
       u       w
        \ R   / B
         \   /
           v
           | B trunk
           g (ground)
```

Equivalently the edge list is $gv$ blue, $vu$ red, $vw$ blue, $wz$ red,
with $g$ grounded. In alternating play the blue options give 0 and $1/2$.
Removing the tip gives a blue trunk below a cancelling blue and red pair,
worth 1. Removing the direct red gives a blue trunk below a twig, worth
$3/2$. Hence $`v=\{0,1/2\mid1,3/2\}=3/4`$.

Here is the complete simultaneous matrix, identical for both payoffs.

| Left cut | Right cuts tip | Right cuts direct red |
|---|---:|---:|
| Trunk | 0 | 0 |
| Upper blue | 0 | 1 |

Cutting the trunk empties the tree. Cutting the upper blue against the tip
leaves one blue-red stalk whose only joint move empties it. Against the direct
red it leaves the blue trunk alone. Thus Left can ensure a draw by the trunk
and Right by the tip, giving $N=S=0$.

For each $j\ge0$ put $2j+1$ twigs and $j+1$ direct red leaves at the top of
one blue trunk. This has $5j+4$ edges. Each twig is worth $1/2$, so the
branches above the trunk total $-1/2$ and $F(-1/2)=3/4$.

Right cuts any surviving tip while one exists. A trunk cut always empties
the board. Otherwise each round removes one upper blue and at most two tips,
with no direct red lost. When the tips are gone at least $j+1$ rounds have
passed. There are at most $j$ upper blues left and $j+1$ direct reds.
Right uses the direct reds while Left spends the upper blues. A red is still
available when only the trunk can be cut. Thus Right forces the empty board
against every Left strategy. The trunk gives Left the same guarantee.

## 4. No threshold even for positive expectation (hand proof)

Take **one ground vertex** and attach $2n$ twigs and $n-h$ direct red
leaves to it, where $h\ge1$ is an integer and $n=2^{32h}$. All outer vertices
are distinct. This connected acyclic graph of height two has
$v=2n/2-(n-h)=h$. There is no extra trunk.

Right chooses a uniformly random surviving tip each round, freshly and
independently of Left's current choice, until no tips remain. Then Right
uses direct reds. Call a round in the tip phase a *single* if just one tip
disappears. Left either cuts a bare blue edge (a single for sure) or cuts a
tipped blue edge (a single exactly when Right selects that same twig).
With $m$ tips left the conditional probability of a single is at least $1/m$,
even given the history and Left's current choice.

Let $T$ count rounds in that phase and $C$ count singles. The phase cannot
stop with a tip still present, since its blue edge is also present. Counting
tips gives $2T-C=2n$. There are now $2n-T$ bare blues and $n-h$ reds.
They cancel in pairs until one side runs out, so the final score and
extended-normal payoff are exactly

```math
D=h-C/2,\qquad \operatorname{sgn}(D).
```

For $i=n,n-1,\ldots,1$ consider the first round starting with a tip count
in $`\{2i,2i-1\}`$. Every pair is visited since each decrement is 1 or 2.
Let $I_i$ indicate a single in that round. Conditional on all history before
it, its success probability is at least $1/(2i)$. Thus $C\ge\sum_i I_i$
and, writing $H_n=\sum_{i=1}^n 1/i$,

```math
\mathbb E C\ge H_n/2,\qquad
\mathbb E 2^{-C}\le \prod_{i=1}^n(1-1/(4i))\le 2^{-H_n/4}.
```

Indeed the conditional mean of $2^{-I_i}$ is at most $1-1/(4i)$.
Multiply by the product for previously visited pairs and take expectations,
one pair at a time. This needs no independence between indicators.
The last inequality uses $1-x\le e^{-x}\le2^{-x}$ for $x\ge0$.

Each block $`2^{a-1}<i\le2^a`$ contributes at least $1/2$ to $H_n$, so
$H_n\ge16h$. Against any Left strategy we get

```math
\mathbb E D\le h-H_n/4\le-3h,\qquad
\Pr(D\ge0)=\Pr(C\le2h)\le2^{2h}\mathbb E2^{-C}\le2^{-2h}.
```

The sign payoff is $-1$ outside that event and at most 1 inside. Hence
$S\le-3h$ and $N\le2^{1-2h}-1$. These are bounds from a legal Right
strategy. They imply no finite threshold for a forced win or even for
either positive expectation. They do not assert a forced Right win.

**If the branches were separate boards.** One could instead call the branches
at the ground the components of a sum in which both players move in every
component (continued conjunctive sum, thesis pp. 91–92). Left still would not
win. Each twig scores 0 and each direct red leaf $-1$, in total $-(n-h)$. But
the extended-normal outcome would then be a draw, so the bound $2^{1-2h}-1$
belongs to the reading with one board. The fork of §3 and all of §5 with a
single trunk do not depend on this.

## 5. What changes with a single trunk? (hand proof)

**Forced wins.** Give one blue trunk $k\ge2$ twigs and one direct red.
Then $v=F(k/2-1)=k/2$. Right plays uniform tips as in §4. As long as
every earlier upper blue cut was matched by the tip of the same twig, all
remaining upper blues still have tips. At $m$ twigs, Left either cuts the
trunk and draws immediately or faces probability $1/m$ of another match.
With no twigs the trunk and direct red draw. Backward induction therefore
gives draw probability at least $1/k!$ against every Left strategy.
Left cannot force a win at any proposed threshold. Right is not observing
Left's choice.

**Positive expectations.** First, for any red-blue tree with $v\ge1$,
Left can ensure a strictly positive probability of a terminal win. At a
nonterminal node consider any particular red cut. In alternating play it
leaves a number strictly greater than 1. This number must have a blue
option of value at least 1. Otherwise the integer 1 lies strictly between
its options and simplicity would give a value at most 1. That blue edge
survived the red cut, so it was legal before it. Choosing it simultaneously
gives the same result as cutting red then blue, since only connectivity
to the ground matters.

Thus for every column some row leads to another position of value at least
1. Left can mix uniformly over **all** blue edges. By induction on the
number of edges this gives a positive win probability against each column,
hence a positive lower bound against every mixture by finiteness. The
terminal base case is blue only. This argument also rules out a sure
nonloss strategy for Right in §4, despite the negative expectations.

If every ground edge is blue, every nonempty surviving board has a blue
edge. Left can never lose. The positive win probability now implies both
$N>0$ and $S>0$. In particular this applies to a degree-one root with
$v\ge1$, since a red trunk would give a negative value.

**Sharpness.** Let $C_d$ consist of a path of $d\ge1$ blue edges upwards
from the ground, with one direct red leaf at each of the $d$ new vertices.
The first case is a twig. Above the bottom blue of $C_{d+1}$ sit one red
and $C_d$. Thus $v(C_1)=1/2$ and
$v(C_{d+1})=F(v(C_d)-1)=(1+v(C_d))/2$, giving $1-2^{-d}$.
Right cuts the highest red. A cut of blue number $i$ from the ground
then leaves exactly $C_{i-1}$, with $C_0$ empty. This forces a draw.
Left can cut the bottom blue immediately. The four-edge fork is $C_2$.
So 1 is the sharp cutoff for **positive expectation** with a single trunk,
including equality. It is also sharp for positive win probability on
general trees.

## 6. Exact values on the twig family (hand proof)

The following recurrence gives a second way to check the examples and
makes the mixed strategies explicit. At a common vertex put $k$ tipped
twigs, $b$ bare blue leaves and $r$ direct reds. That vertex is either the
ground or the top of a single blue trunk. Set $s=k+b-r$. Let $f(x)$ be
$x$ for ground scoring and $\max(0,1+x)$ for trunk scoring. For extended
normal take the sign of the corresponding function. These are nondecreasing.

Define a random round count $T_0=0$, $T_1=1$ and for $k\ge2$ use the law

```math
T_k\ \sim\
\begin{cases}
1+T_{k-1} & \text{with probability }1/k,\\
1+T_{k-2} & \text{with probability }(k-1)/k .
\end{cases}
```

The minimax payoff is $\mathbb E f(s-T_k)$. While tips remain, an optimal
pair of strategies is uniform choice of a tipped blue by Left and uniform
choice of a tip by Right.

To prove this, first note $T_{k-1}\le_{\rm st}T_k\le_{\rm st}1+T_{k-1}$,
where stochastic order means ordering expectations of all increasing
functions. The case $k=1$ is immediate. For larger $k$ each mixture
component lies between the stated bounds by the preceding inequalities
at $k-1$.

Induct on board size. With no tips, the ground case cancels blue and red
leaves. With a trunk, Left can spend bare blues until one side runs out,
cutting the trunk if reds remain. A trunk cut earlier gives zero.
The resulting optimal payoff in each case is $f(s)$. With tips, both
uniform choices give the displayed law because matching cuts remove one
tip, distinct cuts remove two, and either way $s$ decreases by one.
Against the opponent's uniform choice every individual action of the
prescribed kind gives this same continuation expectation by induction.

* If Left instead cuts a bare blue, the payoff against a uniform tip is
  $\mathbb E f(s-1-T_{k-1})$, no larger by the upper stochastic bound.
  Cutting a trunk gives zero, also no larger in the trunk case.
* If Right instead cuts a direct red, Left's uniform tipped cut leaves
  $s$ unchanged and $k-1$ tips. The payoff $\mathbb E f(s-T_{k-1})$
  is no smaller by the lower stochastic bound.

Thus neither player improves by deviating. In particular for the trunk
with $k$ twigs and one direct red, $N=1-1/k!$ for $k\ge1$, since $T_k=k$
only if every round matches, of probability $1/k!$.

## 7. Independent checks (exact computation outside Lean)

Run `python3 -I check.py` and `python3 -I distribution.py`. Outputs are
in [check.out](check.out) and [distribution.out](distribution.out).
The preceding arguments do not depend on these runs.

* [check.py](check.py) generates edges with a fresh child and any earlier
  vertex as parent, in both colors. Every rooted tree admits such a labeling
  by ordering parents before children. Recursive sorted lists of colored
  branches identify isomorphism classes, since equal lists pair off equal
  rooted subtrees. For each cut or cut pair, a fresh traversal from vertex
  0 discards disconnected edges. All ordinary options and all simultaneous
  move pairs are evaluated recursively with exact fractions. Memoization
  merges only identical rooted colored shapes. Missing ordinary bounds use
  sentinels beyond the possible option values (on $m$ edges the value lies
  in $[-m,m]$ by induction and simplicity).
* At each matrix, the program tries pure actions and uniform mixtures
  of actions having the same sorted payoffs. It verifies the best lower
  bound against **every column** equals the best upper bound against
  **every row**, separately for each convention. It aborts on any gap.
  Completeness of this candidate list for other games is unnecessary.
* The counts for 0 through 4 edges are 1, 2, 7, 26, 107. No smaller tree
  violates the conjecture. Among the 37 four-edge trees above $2/3$,
  two lack a forced win. Only the fork has $N\le0$ or $S\le0$. The other
  exception is two twigs at the ground, with $v=1$ and $N=S=1/2$.
  The program also checks §3 for $j=0,\ldots,5$, §5 for $d=1,\ldots,7$
  and the one-direct-red trunk through $k=8$.
* [distribution.py](distribution.py) stores $k!\Pr(T_k=t)$ as integers.
  In §6 the corresponding weights from levels $k-1,k-2$ are multiplied
  by 1 and $(k-1)^2$ before shifting $t$ by one. It checks totals and
  family predictions through $k=152$, and compares both payoffs with
  full play for $0\le k\le9$, $0\le r\le6$, $b=0$ in both geometries
  (140 boards), plus the two larger ground examples below.

| Ground twigs | Direct reds | Ordinary | Extended normal | Scoring |
|---:|---:|---:|---:|---:|
|16|7|1| $6218551/1722040320$ | $-491/45045$ |
|18|8|1| $-72426404861/3161666027520$ | $-61739/1531530$ |

The first row separates the signs of the two expectations. The second
gives a small instance of the reversal in §4. Within the family of §4 with
$h=1$ these are the first sizes at which the expected score and the
extended-normal expectation are negative: the referee computed all smaller
members. The referee also checked every tree with at most eight edges. None of
them has ordinary value at least 1 and a nonpositive expectation. The size
$n=2^{32h}$ in §4 is only what the simple estimate needs.

The [README](README.md) gives the credits and the limits of the search.
