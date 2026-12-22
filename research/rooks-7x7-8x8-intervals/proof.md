# Equal frequencies of rook attacks starting at zero

Let a position be any subset of the squares of an ordinary $n\times n$
board, with one rook on each selected square. Count attacks only on
vacancies. From a vacancy, each of the four axial rays contributes one
attack if it contains a rook. Indeed, its nearest rook attacks the vacancy
and blocks all farther ones. There are no restrictions on attacks on
occupied squares.

Write $N_i$ for the number of vacancies receiving exactly $i$ attacks.
Call the position balanced for $[0,b]$ if
$N_0=\cdots=N_b=t>0$ and no vacancy receives more than $b$ attacks.

**Theorem.** For $n=7$ there is no balanced position for any $b\ge1$.
For $n=8$ and $b\ge1$ the only possible endpoint is $b=2$, and
then the minimum number of rooks is 16. In fact, for every $n$, even
$N_0=N_1=N_2=N_3>0$ by itself is impossible.

This settles seven question marks in [Friedman's November 2011 tables](https://erich-friedman.github.io/mathmagic/1111.html). The minimum for the illustrated cell is included separately below.
The argument needs no computer enumeration.

## Counting by lines

A line (row or column) is active if it contains a rook. Let $r,c$ be
the numbers of empty rows and empty columns, and set $u=n-r, v=n-c$.
The active rectangle is the Cartesian product of the active row and
column sets. Its lines need not be consecutive.

* A vacancy has no attacks exactly when both lines are empty. Their
  intersections are automatically vacant, so $N_0=rc$.
* The $M=uc+rv$ intersections with just one active line are also
  vacant. Each has one or two attacks. Call these squares mixed.
* A vacancy in the active rectangle has at least one horizontal and one
  vertical attack. Consequently every single attack is on a mixed
  square and every triple attack is in the active rectangle.

Here a single, double or triple attack denotes a vacancy of that count.
All $k$ rooks are in the active rectangle. Counting its occupied
squares and its distinct vacancies gives
```math
\max(u,v)\le k,\qquad k+N_3\le uv,\qquad N_1\le M\le N_1+N_2.\qquad\text{(1)}
```
The first inequality holds since each active line needs a rook.
When $N_0,N_1>0$, there is a rook somewhere and there is at least one
empty line of each kind. Thus $1\le r,c\le n-1$. For balance,
partitioning the board gives
```math
t=rc,\qquad k=n^2-(b+1)rc.\qquad\text{(2)}
```

## No four equally frequent counts starting at zero

Assume just $N_0=N_1=N_2=N_3=t>0$. Then
```math
n(r+c)=M+2rc\le4rc\le(r+c)^2,
```
where the last inequality is $(r-c)^2\ge0$. Dividing by $r+c>0$
gives $n\le r+c$, so $u\le c$ and $v\le r$. This leaves
$uv\le rc=t$ places for all $t$ triple attacks **and** the rooks.
By (1), $k\le0$, contradicting $N_1>0$. This handles every
$b\ge3$, even without using the restriction on larger counts.

## Endpoint 1

We may transpose and take $r\le c$ throughout the remaining cases.
For $b=1$, (1) forces $M=t$ since $N_2=0$. Hence
```math
n(r+c)=3rc,\qquad n/r+n/c=3.
```
Since $`1<n/c\le n/r`$, we have $`n/2<r\le 2n/3`$.
At 7 the only integer is $r=4$, giving $c=28/5$.
At 8 the only integer is $r=5$, giving $c=40/7$.
Neither is integral.

## Endpoint 2

Here $n/r+n/c\le4$ by (1), so $r>n/3$ since $`c<n`$.
Also $`3r^2\le3rc<n^2`$ by (2) and $k>0$.
We will use
```math
N_1\ \ge\ c\max(0,2u-k)+r\max(0,2v-k).\qquad\text{(3)}
```
Indeed, if $s$ active rows have just one rook, counting by row gives
$k\ge s+2(u-s)$. Each such row supplies a single attack in each empty
column. The analogous single attacks in empty rows are disjoint from
these. This proves (3) for any position.

**Seven.** The bounds on $r$ leave 3 or 4. If $r=4$, then
$`k\le49-3\cdot16=1<u=3`$. If $r=3$, the inequality
$7/3+7/c\le4$ gives $c\ge5$, while $`9c<49`$ gives $c\le5$.
Then $t=15, k=4, u=4, v=2$. Each active row has exactly one rook,
so (3) gives $N_1\ge20>15$. This finishes the seven question marks.

**Eight, lower bound for the adjacent cell.** Suppose $`k<16`$.
Then $`16<rc\le21`$ by (2), and again $r=3$ or 4.
For $r=4$ this forces $c=5$, giving $u=4,v=3,k=4$. Equation
(3) gives $N_1\ge5\cdot4+4\cdot2=28>20$.
For $r=3$ we need $c=6$ or 7. At 7 we get $`k=1<u=5`$.
At 6 we get $t=18$ and $k=10=uv$. Every intersection of the five
active rows and two active columns is occupied.

Let $x$ count empty columns strictly between the extreme active
columns, and $y$ count empty rows strictly between the extreme active
rows. In a full active rectangle, a mixed vacancy sees two rooks exactly
when its empty line is internal in this sense. No vacancy has two active
lines. Thus
```math
N_2=5x+2y=18,\qquad 0\le x\le6,\quad 0\le y\le3.
```
The possible values of $18-2y$ are 18, 16, 14 and 12, none divisible
by 5. This excludes the last smaller possibility.

**Eight, attainment.** Use the position credited to GS in
[Friedman's rook table](https://erich-friedman.github.io/mathmagic/1111.html).
In one-based indexing, fill the product of rows and columns
$`\{2,3,6,7\}`$ with rooks. This uses 16 rooks. There are 16 unattacked
vacancies and 32 mixed vacancies. Two internal empty columns and two
internal empty rows give $4\cdot2+2\cdot4=16$ double attacks. The
other 16 mixed vacancies see a single rook each. This proves attainment
and completes the theorem.

## Convention on zero frequency

The positive frequency condition matters. If frequency zero were allowed,
all bins in the interval would have to be empty in that case. No other
attack counts are allowed, so there would be no vacancies. Conversely a
completely filled board has frequency zero for every count. This accounts
for exactly the additional possibility under that convention.

**Only feasible count for 8×8 [0,2].** Conversely, r ≤ 4 and 8/r + 8/c ≤ 4 force rc ≥ 16, so k = 64 − 3rc ≤ 16; with the lower bound above, 16 is the only feasible rook count.
