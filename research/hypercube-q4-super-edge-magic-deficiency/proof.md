# Three isolated vertices suffice for the four-cube

**Theorem.** The super edge-magic deficiency of the four-dimensional hypercube is
```math
\boxed{\mu_s(Q_4)=3}.
```

This answers the case $n=4$ of [Ichishima and Oshima, Problem 5, p. 68](https://media.neliti.com/media/publications/92563-EN-on-the-super-edge-magic-deficiency-and-a.pdf#page=10).
Their lower bound specializes to 3. We give a direct proof
of both inequalities. The vertex labels and the idea for the lower bound
come from the supplied shortlist, item 4 (unpublished note).

## Translating the condition

Number the cube vertices from 0 to 15 by their four-bit words. An edge
changes exactly one bit. Each of the four directions has eight edges, one
for each choice of the other three bits. Thus there are 32 edges. The cube
is triangle-free since each edge changes the parity of the number of ones.

Adjoin $d$ isolated vertices, giving $p=16+d$ vertices in total. By the
[definition on pp. 60–61](https://media.neliti.com/media/publications/92563-EN-on-the-super-edge-magic-deficiency-and-a.pdf#page=2),
a super edge-magic labeling uses $1,\ldots,p$ on the vertices and
$p+1,\ldots,p+32$ on the edges, each exactly once. There must be a
constant $k$ such that every edge $uv$ satisfies
```math
f(u)+f(v)+g(uv)=k,
```
where $f$ and $g$ denote the vertex and edge labels. Hence the 32
endpoint sums must be exactly the consecutive integers from
$k-(p+32)$ to $k-(p+1)$. Conversely, given vertex labels with these
sums, setting $g(uv)=k-f(u)-f(v)$ gives the required edge labels.
The deficiency is the least feasible $d$, or infinity if none exists.

## Necessity

Suppose $d\le 2$. Distinct positive endpoint labels at most 18 give
sums between $1+2=3$ and $17+18=35$. A block of 32 consecutive
integers inside this interval starts at 3 or 4. In the latter case,
replace each cube label $x$ by $19-x$. This preserves positivity and
injectivity and sends each sum $t$ to $38-t$, so the block
$[4,35]$ becomes $[3,34]$. Only the cube labels are needed from here on.

In particular all sums 3 through 7 occur. Sum 3 forces an edge with
labels 1 and 2. We show successively that the vertex labeled 1 has
neighbors labeled $j$ for every $j=2,3,4,5,6$. Given the assertion
through $j-1$, consider an edge of sum $j+1$. If neither endpoint
has label 1, both labels lie between 2 and $j-1$. By injectivity and
the preceding steps both endpoints are neighbors of the vertex labeled 1, forming
a triangle. Thus the edge must have labels 1 and $j$.
This forces five different neighbors at a vertex of degree four, a
contradiction. It follows that $d\ge3$.

## Sufficiency

Take $d=3$. Assign these labels to the cube in numerical order.

| Vertex | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| Label | 1 | 3 | 6 | 5 | 12 | 2 | 14 | 4 |
| **Vertex** | **8** | **9** | **10** | **11** | **12** | **13** | **14** | **15** |
| Label | 15 | 9 | 16 | 18 | 13 | 8 | 19 | 11 |

Give the isolates labels 7, 10 and 17. Together these are exactly 1
through 19. For a direction of bit weight $w$, the next table lists
$f(v)+f(v+w)$ in increasing order of $v$ among words with that bit zero.

| $w$ | 1st | 2nd | 3rd | 4th | 5th | 6th | 7th | 8th |
|---|---|---|---|---|---|---|---|---|
| 1 | 4 | 11 | 14 | 18 | 24 | 34 | 21 | 30 |
| 2 | 7 | 8 | 26 | 6 | 31 | 27 | 32 | 19 |
| 4 | 13 | 5 | 20 | 9 | 28 | 17 | 35 | 29 |
| 8 | 16 | 12 | 22 | 23 | 25 | 10 | 33 | 15 |

Every integer from 4 to 35 occurs once. Subtracting each entry from
55 therefore assigns the edges exactly 20 through 51, with common
valence 55. This proves $d\le3$ and completes the proof. ∎
