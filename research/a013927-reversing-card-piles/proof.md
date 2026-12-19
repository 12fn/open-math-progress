# Two exact values of A013927

**Theorem.** For the adjacent-pile exchange problem of [Strehler, §1](https://arxiv.org/pdf/2612.11309v1#page=1), the minima are
\[
a(24)=376,\qquad a(26)=442.
\]

A pile is an unordered pair with repetitions. A move exchanges one card from each of two adjacent piles. In the original labels, pile \(i\) starts with two copies of \(i\). Relabel every card \(v\) by \(n+1-v\). This commutes with every exchange and makes each label the target pile index. Thus we start in descending order and want ascending order. An exchange of equal labels could be deleted without changing the position.

## Lower bound

Here is a version of Winkler's lower bound for even \(n\), using a correction to the potential of [Strehler, Definition 1 and Theorem 3](https://arxiv.org/pdf/2612.11309v1#page=2). It applies to every choice of the exchanged cards.

Write \(s(u,v)=\operatorname{sgn}(u-v)\). Set \(H_i(u,v)=0\) for \(u\ne v\). For a homogeneous pile put \(H_i(u,u)=1\) if \(u\ne i\), and \(H_i(i,i)=-1\). Define
\[
F(B)=\sum_{i<j}\sum_{u\in B_i,\ v\in B_j}s(u,v)
      +\sum_i H_i(B_i),
\]
counting both copies in each pile. The first sum is \(2\Psi\) in the paper.

Consider an exchange \((x,z),(y,w)\longrightarrow(y,z),(x,w)\) in piles \(i,i+1\). All comparisons with an external pile cancel because the two-pile multiset is unchanged and the two piles are adjacent. The comparison of \(z\) and \(w\) also cancels. Define
\[
D_i^\pm(t,u)=s(t,u)\pm H_i(u,t).
\]
Exactly one of \(s(t,u)\) and \(H_i(u,t)\) is nonzero and has absolute value one. Thus \(D_i^\pm(t,u)\in\{-1,1\}\). Grouping terms in the drop gives
\[
\begin{aligned}
F(B)-F(B')={}& 2s(x,y)\\
 &+D_i^-(z,y)-D_i^-(z,x)\\
 &+D_{i+1}^+(w,y)-D_{i+1}^+(w,x).
\end{aligned}
\]
Each line is at most two, hence each move drops \(F\) by at most six.

For even \(n\) every pile starts homogeneous and misplaced. Every cross-pile comparison starts positive and ends negative. Therefore
\[
F_{\rm start}=4\binom n2+n=n(2n-1),\qquad
F_{\rm goal}=-n(2n-1).
\]
Telescoping gives \(6m\ge 2n(2n-1)\) for any solution of length \(m\). This gives \(m\ge376\) and \(m\ge442\), respectively.

## Upper bounds

The following lists specify every exchange. Use destination labels, number piles from 1 on the left, and at boundary \(i\) exchange the **largest** card of pile \(i\) and the **smallest** of pile \(i+1\).

In the lists, a token \(u\to v\) means to walk from pile \(u\) to pile \(v\), using the boundary crossed at each unit step. For example \(5\to2\) means \(4,3,2\), whereas \(2\to5\) means \(2,3,4\). The former is \(W(2\leftarrow5)\) and the latter \(R(2\to5)\) in [Definition 7](https://arxiv.org/pdf/2612.11309v1#page=3). Read across each line, then down.

### 24 piles

~~~waves24
24→1   2→24  23→1  22→2   3→24   5→23  22→2  19→3
21→3  18→4    8→23 10→22 21→4    7→22  14→5  17→5
13→6  14→21  11→21 15→20 14→19  11→7   11→8  13→15
11→14 13→6   17→13 11→14 10→13  16→12  18→13  9→12
10→7   8→13   9→12 17→20 16→19  16→18  15→17 16→12
14→16
~~~

### 26 piles

~~~waves26
26→1  26→1   3→26   2→26  4→25  22→2   23→2   4→25
 7→24 19→3  22→3    7→24 17→4   11→23  21→4  15→5
 8→23 14→22 13→6   15→21 14→20  15→7    9→22 17→5
 9→11  8→10 13→10  15→11 16→13  18→11  17→21 19→15
 8→11  6→15  7→14  18→14 19→15  20→10
~~~

## Finite verification

Here is pseudocode for the entire computation on each list. Indexing is one-based.

~~~
B[i] = [n+1-i, n+1-i] for i = 1,...,n
m = 0
for (u,v) in list:
    require 1 <= u,v <= n and u != v
    while u != v:
        t = u + sign(v-u)
        i = min(u,t)
        [a,b] = B[i]
        [c,d] = B[i+1]
        require c < b
        B[i]   = sorted([a,c])
        B[i+1] = sorted([b,d])
        m = m+1
        u = t
require B[i] == [i,i] for i = 1,...,n
require 3*m == n*(2*n-1)
~~~

At each iteration the two replaced entries are exactly the piles after the prescribed exchange, so induction on the number of iterations gives the actual board. Both runs pass the tests, with \(m=376\) and \(442\). This proves matching upper bounds and hence the theorem.

The expanded lists are [24.txt](certs/24.txt) and [26.txt](certs/26.txt). [check_waves.py](check_waves.py) verifies the printed lists, including their agreement with these files. [check.py](check.py) independently exchanges the minimum on the left with the maximum on the right in **original** labels, using removal and insertion in unordered piles. [Cases.lean](lean/Cases.lean) proves the results by kernel computation and the general move inequality proved in [Piles.lean](lean/Piles.lean). Reproduction instructions are in [RESULT.md](README.md).
