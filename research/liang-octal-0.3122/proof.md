# A finite certificate for the (2, 2) slice of misère 0.3122

**Theorem (Liang, Conjecture 4.1, v2).** Let $x,y\ge 3$ be integers. Take row $x\bmod 7$ and column $y\bmod 7$ in the left matrix if $|x-y|\le4$, and in the right matrix otherwise. The entry gives $o(2,2,x,y)$. Here P means the player to move loses, and N means the player to move wins.

~~~text
       near         far
       0123456      0123456
  0    PNNNNNN      NNNNPNN
  1    NPNNNNP      NPNNNNP
  2    NNPNPNN      NNPNPNN
  3    NNNPNPN      NNNPNPN
  4    NNPNPNN      PNPNNNN
  5    NNNPNPN      NNNPNPN
  6    NPNNNNP      NPNNNNP
~~~

The two tables differ only on the four pairs in $\{0,4\}^2$. All 98 keys occur. Indeed, for row $r$ put $x=7+r$. Choose $y-x$ in $-3,\ldots,3$ for the near table or $5,\ldots,11$ for the far table to attain any prescribed column. Both choices keep $y\ge3$.

[Levinstein, Theorem 2](https://zenodo.org/records/24568033/files/paper.pdf#page=1) already gives this result. The following independent proof uses the minimum and gap of two labelled slots, with the same reduction for all nine choices of the two remaining slots. It uses the folding idea in the supplied scout notes, §3 (scout notes, not included), with smaller cutoffs. We use only the rules from [Liang, §§2.1 and 2.4](https://arxiv.org/pdf/2611.29198v2#page=2).

## 1. Game and candidate

Use four slots $t=(a,b,x,y)$, where $0\le a,b\le2$ and $x,y\ge0$. A zero represents no heap. From a slot of size $n$ the possible replacements are

$$
R(n)=\{0:n\in\{1,2\}\}\ \cup\
 \{n-k:k\in\{1,3,4\},\ k<n\}.
$$

Let $U(t)$ consist of all tuples obtained by one replacement. Slots never split and the family is closed under moves. Discarding zeros and forgetting order takes these moves onto exactly the multiset options, since each legal move on a heap can be performed in any slot holding that heap. Duplicate options have no effect. Thus with $1$ for P and $0$ for N the outcome function $L$ satisfies

$$
L(t)=[a+b+x+y>0]\ \land\ \bigwedge_{u\in U(t)}\neg L(u).\qquad\text{(1)}
$$

In particular the empty position has value $0$. Every nonempty position has a move, and every move strictly decreases the total, so (1) defines the game uniquely.

For a nonnegative integer $n$ set

$$
F_k(n)=
\begin{cases}
 n & n<k,\\
 k+((n-k)\bmod 7)& n\ge k .
\end{cases}
$$

In particular $F_k(n+7)=F_k(n)$ whenever $n\ge k$. Put $m=\min(x,y)$ and $d=|x-y|$. For a nonnegative integer $M$, write $\mathrm{bit}_i M=\lfloor M/2^i\rfloor\bmod 2$. Define a **candidate** on the whole family by

$$
C(a,b,x,y)=\mathrm{bit}_{13 F_{13}(m)+F_6(d)} M_{3a+b}.
\qquad\text{(2)}
$$

The index ranges from 0 to 259. The masks $M_0,\ldots,M_8$ below are hexadecimal, most significant digit first. Their derivation is immaterial to verification.

~~~text
850d0a050a285850a04050b0a1a140a1450b0a14080a16143428142c28685050a
50a02068504081024285020a14040d0a0810204850a041428081a14102050a851
0a105082841420a105082841420a1050828414202005082848500a10509020284
50a02068504081024285020a14040d0a0810204850a041428081a14102050a851
850d0a050a285850a04050b0a1a140a1450b0a14080a16143428142c28685050a
00028510208102041022850408102204102040028510208001024082840285020
0a105082841420a105082841420a1050828414202005082848500a10509020284
00028510208102041022850408102204102040028510208001024082840285020
850d08450a285850a00450b0a1a108a1450b0a14008a16143421142c216842509
~~~

## 2. The finite check

Let $T(x,y)$ be the bit given by the two matrices in the theorem. At a tuple $t$, let $V(t)$ be the conjunction of these two tests.

1. Equation (1) holds at $t$ with $C$ in every occurrence of $L$.
2. If $a=b=2$ and $m\ge3$, then $C(t)=T(x,y)$.

**Finite lemma.** $V(t)$ holds for $m<24$ and $d<17$, for all $a,b\in\{0,1,2\}$. Also $C(2,2,7,2)=0$ and $C(2,2,14,2)=1$.

Here is the full finite calculation in pseudocode. Its inputs are the displayed masks and matrices. Compute $C$ by (2) even on options outside the test rectangle.

~~~text
for a,b independently in 0..2:
  for m in 0..23:
    for d in 0..16:
      for x,y in [(m,m+d),(m+d,m)]:
        t = (a,b,x,y)
        p = (a+b+x+y > 0)
        for slot in 0..3:
          for z in R(t[slot]):
            u = copy of t with slot changed to z
            if C(u) == 1: p = false
        require C(t) == bit(p)
        if a == b == 2 and m >= 3:
          require C(t) == T(x,y)
require C(2,2,7,2) == 0 and C(2,2,14,2) == 1
~~~

All tests pass. The loops cover $9\cdot24\cdot17=3672$ choices before taking both orders, repeating the diagonal harmlessly. The standalone [checker](check.py) reads [the certificate](certificate.txt) and obtains the options from the octal digits. There is also a Lean kernel proof of the rectangle check in [Liang.boxes](lean/Liang.lean), with the last two bits checked in `sharpness`. Neither verification needs the search code.

## 3. Why the finite rectangle suffices

To preserve $V$ at a parent it suffices to preserve the empty-position test, the conditions and key in test 2, and the candidate bits at the parent and **all corresponding one-move targets**. We use only (2) to compare these bits. No periodicity assumption about the true outcomes is needed.

**Large minimum.** Suppose $m\ge24$ and form $t'$ by subtracting 7 from both $x$ and $y$. Both before and after this change, the two variable heaps exceed 4. On each such heap precisely the decrements $1,3,4$ are legal. Thus the same slot and decrement can be used on either side, including for moves in $a,b$, which have been left unchanged.

Compare the parent pair $t,t'$ or any pair of corresponding children. The first two slots agree. The two variable entries on the primed side are both 7 smaller. Hence the gaps agree and the minima differ by 7, even if the move changed their order. The smaller of these minima is at least
$$
24-7-4=13.
$$
Thus $F_{13}$ gives equal values on the two minima, so (2) gives equal labels for the parents and for each pair of children. Both parents are nonempty. Their ordered residues, gap and truth value of $m\ge3$ agree. Both tests therefore give $V(t)=V(t')$.

**Large gap.** Suppose $d\ge17$ and form $t'$ by subtracting 7 from the larger variable heap alone. That heap is still at least 10, so the same slot and decrement are again legal in both directions. In the primed parent and every primed child the gap, measured from the originally larger slot to the other, is at least
$$
17-7-4=6.
$$
Indeed, only decreasing the larger slot can decrease that signed difference. In particular the larger slot stays larger on both sides. For each compared pair the minima agree and the two gaps differ by 7, so $F_6$ gives equal values and (2) gives equal labels. This includes moves removing the smaller heap, as zero remains a slot. The parents are nonempty, with the same minimum and ordered residues. Their gaps are both greater than 4. Again $V(t)=V(t')$.

Each reduction strictly decreases $x+y$ and keeps $a,b$ fixed. Outside the rectangle at least one reduction applies. Strong induction on $x+y$, with the finite lemma for all points of the rectangle, gives $V$ everywhere.

## 4. Identifying the true outcome

By the first part of $V$, $C$ satisfies (1) throughout the move-closed family. More explicitly, induction on $a+b+x+y$ gives $C=L$. Both vanish on the empty tuple, and at positive total every option has smaller total, so substituting the induction hypothesis for all options in (1) gives equality at the parent. This induction includes moves on the first two slots.

The second part of $V$ now gives $L(2,2,x,y)=T(x,y)$ for every $x,y\ge3$. The stated dependence follows because $T$ is indexed by exactly the three specified quantities. The two extra bits in the finite lemma give N and P for $(x,y)=(7,2)$ and $(14,2)$ respectively. Both keys are $(0,2,\mathrm{false})$, so the common lower bound 3 is sharp. $\square$
