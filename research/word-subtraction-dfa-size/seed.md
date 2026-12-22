# The proposed seed reduction works

This is an independent second proof of the two negative answers over a
binary alphabet. It also explains the seed convention and fills in the
period argument needed here. The [unary proof](proof.md) is stronger
and is the one formalized in Lean.

## 1. Realizing an arbitrary seed

Use the convention of Miklós and Post, [arXiv:2312.02426, Definition 3
and §6](https://arxiv.org/pdf/2312.02426), also
[published in *International Journal of Game Theory*](https://doi.org/10.1007/s00182-024-00911-5).
Here a 1 is a **win**. Let $A$ be a nonempty finite set of positive
integers, $k=\max A$. Specify $w(-k),\ldots,w(-1)$, padding a short
seed on the **left** by ones. For $r\ge0$ put

$$
w(r)=[\exists m\in A:\ w(r-m)=0].
$$

On three distinct letters take the following ordinary suffix rules.

* Include $cb^i$ for $0\le i<k$ with $w(i-k)=1$.
* For each $m\in A$ include $b^j a^{m-j}$ for $0\le j<m$.

For $0\le i<k$, the word $cb^i$ cannot match a suffix rule ending in $a$,
and its only possible rule containing $c$ is the whole word.
That move, when present, wins by reaching the empty word.
So the bits on these prefixes are the prescribed bits.

For $r\ge0$ the next prefixes are $cb^{k-1}a^{r+1}$. The rules
containing $c$ cannot apply. For each $m\in A$ there is exactly one
matching length-$m$ rule, with $j=\max(0,m-r-1)$. There are enough
$b$'s since $m\le k$. The remaining prefix is exactly the one indexed
by $r-m$, even at $r=0,m=k$, when it is $c$. Induction proves that
the win bit is $w(r)$. There is no change to normal play.

Encode $a,b,c$ by $00,01,10$ respectively, and encode every move by
concatenation. A matching move on an encoded word has even length
and so begins at a block boundary. By injectivity and equal block
length, the options are exactly the encodings of the old options.
Induction on word length proves preservation of outcomes, including
for the empty word. The maximum move length becomes $2k$, and the
sum is at most

$$
k(k+1)+2\sum_{m\in A}m^2.
$$

After the encoded prefix $cb^{k-1}$, repeatedly feeding the two-bit
code of $a$ iterates one function on the states of a DFA. Among the
first $Q+1$ visited states of a $Q$-state DFA two coincide. All
subsequent outputs then repeat with some positive period at most
$Q$. Discarding the output before the first code of $a$ makes no
difference to this eventual-period bound.

## 2. The long seeded periods

We give details for the construction of Miklós–Post, Lemma 6.1 and
Theorem 6.2, so the argument needs no assumption about the indexing
of a printed sum, the omitted boundary cases of the grid, or an
asymptotic estimate for arithmetic progressions. In this section $b$
is an integer.

Take $n\ge1$, $b=4n-1$, $A=\{n,nb,n(b+1)\}$ and $k=4n^2$.
The short seed is the concatenation, in increasing $j$, of
$0^j1^{b-j}$ for $1\le j<n$. After left padding to length $k$ it is

$$
\prod_{j=0}^{n-1}\big(1^{n-j}0^j1^{3n}\big)\qquad\text{(1)}
$$

where the product denotes concatenation. Indeed, the number of ones after the
$j$th zero-run and before the next is $3n+n-j-1=b-j$, and the
final tail has length $3n$. For $n=1$ the short seed is empty.
Read (1) as $4n$ rows of $n$ bits. In column $i$, numbered from zero,
the first group of $n$ bits in chunk $j$ contributes a zero exactly
when $j\ge n-i$. The other three rows in that chunk contribute ones.
Thus the column seed is $1^{4(n-i)}(0111)^i$. All moves are multiples
of $n$, so each column follows its own game with steps $1,b,b+1$.

### A cyclic word for column $i$

Fix $0\le i<n$, put $\beta=4i+1$, $d=(b-\beta)/2\ge1$ and
$Z=110(1110)^i$. The cyclic repetition of $Z$ obeys the rule for
$1,\beta,\beta+1$. Indeed $|Z|=\beta+2$, so the three bits consulted
are the preceding bit and the next two bits. Zeros are separated by
two or three ones. Each zero sees three ones, and each one sees a zero.

Cut $Z^{2i+1}$ into alternating rows $E_j,O_j$ for $0\le j\le i$.
Every even row has length $\beta+1$, every odd row has length
$\beta-1$ except $O_i$, of length $\beta$. These lengths sum to
$(2i+1)(\beta+2)$. Reading from the start of $Z$ with zero-based
indices, $E_j$ starts at $2j\beta\equiv-4j\pmod{\beta+2}$. Thus

$$
\begin{aligned}
E_j&=(1110)^j11(0111)^{i-j},\\
O_j&=0(1110)^j11(0111)^{i-j-1}0 &&(j<i),\\
O_i&=0(1110)^i .
\end{aligned}
$$

In particular each even row starts and ends in at least two ones,
and each odd row starts and ends in zero. Prepend $(11)^d$ to every
even row and $(01)^d$ to every odd row. Read the rows cyclically to
obtain $Y$. Its length is $2(i+1)b+1$. The first extended row is
$1^{2d+2}(0111)^i=1^{4(n-i)}(0111)^i$, exactly the whole column seed.

### Checking all positions of the extended word

Keep the old columns numbered from 0, and give the added columns
indices $-2d,\ldots,-1$. If the preceding row has extended length
$b+e$, the two long predecessors for column $c$ have coordinates
$c+e,c+e-1$ relative to that row's old column zero. This follows by
subtracting $b,b+1$ from the distance $b+e+c$. The same coordinate
formula held before extension with $\beta$ in place of $b$.

* In an odd row $e=1$. For $c\ge0$ the long predecessors are
  unchanged even-row entries $c+1,c$. The immediate predecessor
  for $c=0$ is still a one. For $c<0$ both long predecessors are
  ones, including at $c=-1$. Alternation starting with zero after
  the preceding even row therefore gives the required values.
* In an even row $e=-1$ after a short odd row, and $e=0$ after
  the last odd row. At $c=-2d$ the immediate predecessor is zero.
  At $c=1-2d$ one of the two long predecessors is the initial
  added zero of the odd row. From $c=2-2d$ through $c=0$, the
  two coordinates are consecutive within the alternating added
  part through old column zero of that odd row. One is zero.
  At $c=1$ one coordinate is again old column zero. Thus all these
  even-row entries are correctly one.
* For $2\le c\le\beta$ in an even row the old immediate predecessor
  is unchanged. Both long predecessors have nonnegative coordinates.
  They are unchanged entries of the preceding odd row except that
  at $c=\beta$ the larger coordinate is one past its last entry.
  This reads the beginning of the current even row, which is one
  both before and after extension.

This proves the recurrence everywhere, including the cyclic join
and the case $i=0$. To see minimality, in the cyclic word the zeros
spaced by exactly two positions form a group of $d+1$ zeros at the
beginning of each extended odd row (including its old initial zero).
These are the only such nonsingleton groups. All other consecutive
zeros in cyclic order have at least two ones between them, by the
row formulas. The group starts are therefore intrinsic. Their cyclic
gaps are $2b$ except for one gap of $2b+1$ following the final odd
row. Even for a single group this singles out one start. Any
periodic shift must fix it, hence is a multiple of $|Y|$.
Since the initial row supplies the whole seed, the subsequent
column is a tail of this repetition, with the same least period
$2(i+1)b+1$. Any eventual period of a repetition is a cyclic shift
preserving the word, as all residues occur arbitrarily late.

### Combining the columns

If the full sequence has eventual period $p>0$, then $np$ is also
an eventual period. Restricting the latter shift to each column
shows that $p$ is a period there, eventually. Hence $p$ is divisible
by all $u_j=2jb+1$ for $1\le j\le n$.

Let $D=\mathrm{lcm}(u_1,\ldots,u_n)$. For each prime dividing
the product, choose $j$ at which its valuation in $u_j$ is maximal.
For $h\ne j$ its power in $u_h$ also divides $u_j$, hence divides
$2b(h-j)$. It is coprime to $2b$, so that power divides $|h-j|$.
Summing valuations except at $j$ gives at most the valuation in
$(j-1)!(n-j)!$, which divides $(n-1)!$ by the binomial formula.
Thus $\prod_h u_h$ divides $D(n-1)!$ and

$$
p\ge D\ge \frac{\prod_h(2hb+1)}{(n-1)!}\ge n(2b)^n .
$$

Section 1 therefore gives binary word games requiring at least
$n(2b)^n$ states, with maximum length $2k$ and total length at most
$k(k+1)+6k^2$ for $k=4n^2$. Both sizes are polynomially bounded in $n$.
This proves the desired negative answers by the suggested route.
It does not treat these seeded sequences as ordinary unary games.

For a small reproducible illustration [check_seed.py](check_seed.py)
checks the [three columns for $n=3$](certificates/seed.json) by cyclic
recurrence and all possible shifts. It then plays the binary suffix
game directly through at least one cycle of each column. The argument
for all $n$ above does not use that example.
