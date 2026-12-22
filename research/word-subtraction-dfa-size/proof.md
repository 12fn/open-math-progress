# Exponential DFA size for word subtraction, even over one letter

## Theorem

Fix any nonempty finite alphabet and choose a letter $a$. For every integer
$n\ge1$ there is a set $S_n$ of 122 positive powers of $a$ with

```math
\ell_n=\max_{s\in S_n}|s|=\max(240,200n-18),
\qquad
T_n=\sum_{s\in S_n}|s|=600n+11571.
```

The minimum number of DFA states for $L_{\mathcal N}(S_n)$ is exactly
$`41+200n\,2^n`$. In particular **both polynomial bounds in Problem 2.1 fail
for every fixed alphabet**, including a binary one.

The negative answers have precedents, including a closely related
counter construction. See [PRIOR.md](PRIOR.md) for attribution.
The proof here is self-contained.

We use the game and acceptance conventions of Inoue and Inazu,
[*Word Subtraction Games*, version of November 27, 2026](https://arxiv.org/pdf/2611.09157v2),
Proposition 1.2 and Definitions 1.5 and 2.1.
Only the inputs $a^h$, $h\ge0$, will be needed for the lower bound.
Writing $M$ for the set of move lengths, let $L(h)=1$ mean that
$a^h$ is losing. A deletion from $a^h$ leaves exactly $a^{h-s}$ for
some $s\in M$ with $s\le h$. Consequently

```math
L(h)=1\quad\Longleftrightarrow\quad
\text{there is no }s\in M\text{ with }s\le h\text{ and }L(h-s)=1.\qquad\text{(1)}
```

This starts with $L(0)=1$ and determines every bit by induction.
Acceptance is the complement of $L$. We will use (1) to evaluate NOR
gates. A gate is true precisely when all its inputs are false.

## 1. The subtraction set

One block consists of the heap sizes $200t$ through $200t+199$.
Within every block reserve the three **anchors** $`H=\{0,1,4\}`$ and the
eight **gates** in the table. Write $U$ for the union of these eleven
offsets. A gate letter with subscript $t$ denotes the losing bit at
that gate in block $t$. In the table, an input $(x,d)$ to offset $y$
means to include the move length $200d+y-x$. Its intended effect is
to read offset $x$ in block $t-d$.

| Gate | $y$ | Inputs $(x,d)$ | Lengths |
|---|---:|---|---|
| $A$ | 40 | $(0,1)$ | $240$ |
| $B$ | 69 | $(40,0),(88,n)$ | $29,200n-19$ |
| $P$ | 88 | $(69,0)$ | $19$ |
| $C$ | 94 | $(88,0),(156,1)$ | $6,138$ |
| $E$ | 132 | $(188,n)$ | $200n-56$ |
| $D$ | 156 | $(94,0),(132,0)$ | $62,24$ |
| $G$ | 170 | $(88,0),(156,1),(188,n)$ | $82,214,200n-18$ |
| $X$ | 188 | $(156,0),(170,0)$ | $32,18$ |

Also include the base lengths

```math
F=\{0,\ldots,199\}\setminus\{(v-u)\bmod 200:u,v\in U\}.
```

This defines $M=M_n$ and $`S_n=\{a^s:s\in M_n\}`$. All lengths are
positive, including at $n=1$. The role of $F$ is to make every offset
outside $U$ winning while leaving all computations inside $U$ alone.

### Fixed finite verification

The following facts concern only the displayed constants.

1. $F$ has 108 elements summing to 10800. Every $r\in[0,199]\setminus U$
   has $r-h\in F$ for some anchor $h\le r$.
2. For each table input from $x$ to $y$, the only ordered pair
   $(u,v)\in U^2$ satisfying $v-u\equiv y-x\pmod{200}$ is $(x,y)$.
   The fourteen input residues are distinct.
3. The only $r\in U$ with $(r+1)\bmod 200\in U$ is 0.

Here is reproducible exhaustive arithmetic for these small facts.
All remainders lie between 0 and 199. The full table, including the
list $F$, is in [the certificate](certificates/layout.json).
[check_layout.py](check_layout.py) verifies it from scratch.
The Lean proof checks the needed finite predicates in the kernel.

```text
for d = 0,...,199:
    R[d] = [(u,v) for u in U for v in U if (v-u) mod 200 = d]
F = {d in 0,...,199 with R[d] empty}
check (size(F), sum(F)) = (108,10800)
for r = 0,...,199 outside U:
    check at least one of r, r-1, r-4 belongs to F
for each table input x -> y:
    check R[(y-x) mod 200] = [(x,y)]
check the 14 residues so used are distinct
check R[1] = [(0,1)]
```

The table residues lie outside $F$ by definition. Thus all lengths
are distinct for every $n$, and adding the displayed lengths to $F$
gives the claimed cardinality, maximum and total.

## 2. Why the gates work from heap zero

We prove by strong induction on the heap size that every losing position
has offset in $U$ and every anchor is losing. For an offset outside
$U$, fact 1 gives a positive move to an earlier anchor in the **same**
block, which is losing by induction. For an anchor, a move to a losing
position would start and end at offsets in $U$. No member of $F$ can do
this. By fact 2 a table length can do this only from its designated gate
$y$ to its designated input $x$, and no $y$ is an anchor. This proves
both assertions, also in the first block.

At any gate the same argument excludes every move to a losing
position except its own listed inputs. Subtracting a listed length
leaves exactly $200(t-d)+x$. Since $`0\le x<200`$, the move is legal
exactly when $t\ge d$. We can therefore assign the value zero to
a reference to a negative block, simply recording absence of that
option. All zero-delay inputs have smaller offsets. By (1) each gate
computes the NOR of its inputs, with no initial data to choose.

## 3. A serial binary counter

The anchor at 0 is always true, so $A_t=[t=0]$. The next two gates
give $P_t=\neg B_t=A_t\lor P_{t-n}$. Hence by induction $P_t=[n\mid t]$.
Here $P_t$ denotes the pulse at offset 88.

Let $I_t=X_{t-n}$ be the old bit and $K_t=P_t\lor D_{t-1}$ the
incoming carry. The table gives

```math
C_t=\neg K_t,\qquad E_t=\neg I_t,\qquad
D_t=K_t\land I_t,\qquad G_t=\neg(K_t\lor I_t),\qquad
X_t=\neg(D_t\lor G_t).
```

Thus $X_t$ is the exclusive OR of $I_t,K_t$. As integers,

```math
X_t+2D_t=I_t+K_t.\qquad\text{(2)}
```

Group times into frames of $n$ blocks. At $t=rn$ the carry is 1.
For $t=rn+i$ with $`0<i<n`$ it is $D_{t-1}$. Define

```math
V_r=\sum_{i=0}^{n-1}2^i I_{rn+i}.
```

All inputs of the first frame are absent, so $V_0=0$.
The outputs of frame $r$ are exactly the inputs of frame $r+1$.
Multiplying (2) by $2^i$ and summing over the frame cancels
the interior carries, giving

```math
V_{r+1}+2^n D_{rn+n-1}=V_r+1.
```

Since $`0\le V_r<2^n`$, induction gives $V_r=r\bmod 2^n$. This
also works for $n=1$ when there are no interior carries.

Already the $2^n$ prefixes $a^{200rn}$ for $`0\le r<2^n`$ are pairwise
distinguishable. Appending $200i+132$ copies of $a$ gives acceptance
bit $1-E_{rn+i}=I_{rn+i}$. The continuations therefore read the
binary digits of $r$. Equal DFA states would give identical answers
on all these continuations. This proves the two negative answers
without needing any period theorem.

## 4. Exact period and minimum state count

Put $m=200n2^n$. Suppose $L(k)=L(k+d)$ for all $k\ge h$, for
some $d>0$. Far enough along the sequence, shifting the consecutive
anchors 0 and 1 by $d$ must give two consecutive losing positions.
By support and fact 3, $d=200s$. Shifting a sufficiently late pulse
by $s$ blocks gives another pulse, so $s=nq$. Shifting a sufficiently
late frame by $q$ frames preserves the bits at offset 132 and thus
$V_r=V_{r+q}$. This forces $2^n\mid q$, so $m\mid d$. The bit at
heap 40 is true only in the first block among heaps of that residue.
As $200\mid d$, we must have $h\ge41$.

Conversely, shifting time $t$ by $n2^n$ preserves the frame inputs by
the formula for $V_r$ and uniqueness of binary digits. It preserves
the pulse. Within each frame it preserves the carries, by induction
starting with carry 1. It therefore preserves $C,E,D,G,X$ and also
$B=\neg P$. All other offsets have constant bits except 40, whose bit
is false from the second block onward. Hence $L(k)=L(k+m)$ for all
$k\ge41$. The least eventual period is $m$, and the least starting
index for any positive period is 41.

If the states after $i$ and $j$ copies of $a$ agree, $`i<j`$, appending
arbitrarily many copies gives a period $j-i$ starting at $i$.
Thus $i\ge41$ and $j\ge41+m$. The states at lengths $0$ through
$40+m$ are all distinct. The matching DFA uses
these lengths as states, starts at 0, increments on $a$, and goes from
$40+m$ to 41 on $a$. Every other letter resets the state to 0. Accept at states $k$ with $L(k)=0$. The repetition
just proved verifies its answers on powers of $a$. For an arbitrary
word only the final run of $a$'s matters. No move can cross a different
letter, and deleting the entire run leaves a terminal position.
Induction on the run length therefore justifies the reset.

## 5. Growth

Each length parameter is bounded above by a constant times $n$ for
$n\ge1$. Thus any fixed real polynomial on either parameter is bounded
in absolute value by $C n^k$ for some $C>0$ and integer $k\ge0$.
This is eventually smaller than $2^n$, for example because the ratio
of successive terms of $n^k/2^n$ tends to $1/2$. This handles even
different, nonmonotone candidate polynomials for the two parameters.
The witness uses just one chosen letter of the fixed alphabet
throughout. The lower bound therefore applies without a change of
alphabet or a coding overhead.

[The separate seed argument](seed.md) verifies the route suggested
in the scout notes. The proof above is independent of it.
