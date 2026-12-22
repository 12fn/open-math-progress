# Failure of bold play under inflation

## Model and conclusion

The source is [Chen, Shepp, Yao and Zhang (2005), pp. 121–123, 137](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/E72E029975CA4119567F7EA529BBD680/S0021900200000103a.pdf/x.pdf).
Work throughout with
\[
 0<\alpha<r<1,\quad \tfrac12<w\le(1+r)^{-1},\quad
 q=1-w,\quad b=\beta=\frac{1+\alpha}{1+r},\quad
 t=\frac{1-b}{rb},\quad d=\frac{1-r}{r^2}.
\]
Thus \(1/2<b<1\), \(0<t<1\), and \(1-t=\alpha/(rb)\).
Here \(b\) is a number. We write the paper's stake function as \(s_B\).

Measure fortune and stake in units of the current target. After a stake \(0\le s\le f<1\), the target is multiplied by \(1+\alpha\) regardless of outcome. Hence the new fortunes are
\[
 x=(f+rs)/(1+\alpha),\qquad y=(f-s)/(1+\alpha)
\]
with probabilities \(w,q\). If success is instead checked before the target grows, multiplying fortunes and stakes by \(1+\alpha\) turns that game into this one, for starting fortunes below \(1/(1+\alpha)\). All failures below therefore occur in that version too.
Success means reaching at least one at any finite time, including time zero. The goal is absorbing, as is ruin. Bold stakes
\(s_B(f)=\min(f,(1+\alpha-f)/r)\) below one, zero at and above one.
Write \(B(f)\) for its eventual success probability. Global optimality means optimality for **every** initial fortune. Failure will always be witnessed by changing just the first bet at some fortune.

**Theorem.** Put \(K(w)=w(2w-1)/q^2\).

1. If \(b<r\) and \(B(d)<K(w)\), bold fails. In particular it fails on the explicit open set
   \[
      b<r,\qquad (1+\alpha)w(2w-1)>q^2 d,\qquad
      0<\alpha<r<1,\quad 1/2<w<1/(1+r).
\qquad\text{(F)}
   \]
   It also fails on the whole fair face \(w=1/(1+r)\) with \(0<\alpha<r^2+r-1\).
2. For every \(0<a<1\) there is an explicit \(\epsilon(a)>0\) such that whenever \(\alpha\ge a\) and \(w\le 1/2+\epsilon(a)\), the exact global optimality criterion is
   \[
       b\ge r\quad\text{or}\quad [b<r\text{ and } B(d)\ge K(w)].
\qquad\text{(T)}
   \]
   For fixed \(0<\alpha<1\) and all \(r<1\) sufficiently close to one, there is a unique threshold \(w_c\) strictly between \(1/2\) and \(1/(1+r)\). Bold is optimal up to and including \(w_c\) and fails above it within the conjectured range. In fact
   \[
      w_c-1/2\sim \tfrac14 B_{1/2}(d),\qquad
      w_c-1/2=\Theta_\alpha\!\left((1-r)^{\log(1/2)/\log((1+\alpha)/2)}\right).
\qquad\text{(R)}
   \]
   The subscript specifies the win probability at the same \(r,\alpha\).
3. At every fixed \(0<r<1\), bold is optimal simultaneously for all the stated \(w\) when \(\alpha<r\) is sufficiently close to \(r\). Explicit sufficient inequalities are given below.

The value in (T) is just **one** bold orbit, evaluable to arbitrary absolute precision by (1) below. The criterion does not presume decidability of an exact equality by finite truncation.

## Independent finite disproofs

For the two inputs below, let the alternative stake \(s\) once, then switch to bold. The following numbers are exact, including every displayed decimal digit.

| \((r,\alpha,w)\) | \(f\) | \(s\) | alternative hit by 7 | bold not ruined by 15 |
|---|---|---|---|---|
| \((3/4,1/6,57/100)\) | 199/300 | 1/2 | 0.430405748451 | 0.429707209602882742660067939793 |
| \((7/10,7/50,587/1000)\) | 1234971593784/1885747578125 | 1173402364743/3771495156250 | 0.456886505493134991 | 0.454594738076783235397207417086780054397487243 |

Both have \(0<s<f<b\), so bold would stake everything. The first alternative leads to \(89/100,7/50\). Both triples satisfy (F). The arithmetic is certified by check.py and certificates.json. Here is the justification of that computation. If \(w=p/m\), give each length-\(k\) path multiplicity equal to the product of \(p\) for each win and \(m-p\) for each loss. Its probability is that integer divided by \(m^k\), by the conditional transition rule. Aggregating at equal fortunes adds multiplicities. An absorbed state's multiplicity multiplies by \(m\) each step. This proves the propagation rule by induction. Every success by time 7 counts forever. Every ruin by time 15 precludes success forever. The strict comparison of the last two columns thus proves failure with unlimited time, even if there are paths never absorbed.

## Recurrence and one-step comparisons

By conditioning on the first bold play we have \(B(0)=0\), \(B(x)=1\) for \(x\ge1\), and the inverse-coordinate form of the paper's equation (1),
\[
 B(bz)=wB(z)\quad(0\le z\le1),\qquad
 B(b+rbz)=w+qB(z)\quad(0\le z<t).
\qquad\text{(1)}
\]
The formulas agree at \(b\). The probability of hitting by time \(n\) is increasing in fortune in the weak sense, by induction from the goal indicator using the two branches and their common value at \(b\). Taking increasing limits gives monotonicity of \(B\). Each live step in (1) leaves at most one undecided branch of weight at most \(w\), so truncation after \(n\) steps has uncertainty at most \(w^n\).

For any strategy the success probability is bounded by the initial fortune. Indeed the conditional expected next fortune below one is
\((f+((1+r)w-1)s)/(1+\alpha)\le f/(1+\alpha)\).
After absorption keep the fortune fixed. Iterating the expectation bound and using the fact that a hit by time \(n\) implies fortune at least one then, followed by passage to the increasing limit, gives in particular
\[
             B(z)\le z/(1+\alpha)\qquad(0\le z<1).
\qquad\text{(2)}
\]

For prescribed children \(0\le y\le x\) the parent and stake are
\[
             f=b(x+r y),\qquad s=b(x-y).
\qquad\text{(3)}
\]
These are feasible if \(f<1\). Optimality is equivalent to
\[
           wB(x)+qB(y)\le B(f)
\qquad\text{(4)}
\]
for all such pairs. A strict reversal is a one-play improvement. Conversely (4) bounds conditional expected next \(B\) by current \(B\), even for history-dependent or randomized bets. Iteration bounds all finite hit probabilities, hence eventual success. If \(x\ge1\), the bold bet already hits on a win and retains at least as much on a loss. Thus only \(x<1\) needs testing.

The key pair has \(x=b+rb u\), \(y=b v\), with \(0\le u<t,\ 0\le v<1\). Write \(S=u+v\). By (1) and (3), the excess of the left side of (4) over the right is
\[
 wq\begin{cases}
 B(u)+B(v)-B(S),& S<t,\\
 B(u)+B(v)-1-B(S-t),& S\ge t.
 \end{cases}
\qquad\text{(5)}
\]
Indeed \(f=b(b+rbS)\), and in the second line \(f=b+rb\,b(S-t)\) with \(0\le S-t<1\) and \(b(S-t)<t\), as \(f<1\). At equality \(S=t\) the parent is exactly \(b\).

It follows that optimality forces superadditivity
\[
 B(u)+B(v)\le B(u+v)\quad(u,v\ge0,\ u+v<1).
\qquad\text{(6)}
\]
For a violation, multiply both arguments by \(b^n\) until their sum is below \(t\). The defect is multiplied by \(w^n>0\) by (1), and (5) supplies the bet.

Taking summands \(b,rbz\) in (6) gives \(wB(rz)\le qB(z)\) for \(0\le z<t\). Again scaling \(z\) by powers of \(b\) shows necessity for **all** \(0\le z<1\). When \(b<r\), take \(z=b/r=b+rb d<1\), so \(0<d<t\). Necessity becomes
\[
               w^2\le q(w+qB(d)),\quad\text{i.e.}\quad B(d)\ge K(w).
\qquad\text{(7)}
\]
This proves part 1 using (2) and the identity \(K(1/(1+r))=d\). The proof is constructive. For strict failure of (7), first shrink \(z=b/r\) to \(z'=b^m z<t\), then shrink the two summands \(b,rbz'\) together as above and apply (3), (5). These geometric choices terminate for every allowed triple. No continuity in the parameters of \(B\) is needed for (F).

## Converse by three simultaneous bounds

Let \(A,C,D\) denote the suprema of the following defects, each with zero also included.
\[
\begin{array}{ll}
 A:& B(x)+B(y)-B(x+y),\quad x,y\ge0,\ x+y<1,\\
 C:& wB(rz)-qB(z),\quad 0\le z<1,\\
 D:& B(x)+B(y)-1-B(x+y-1),\quad 0\le x,y<1,\ x+y\ge1.
\end{array}
\]
They are finite. The reduction below follows the branch split of the source’s Theorem 1, especially its equations (5) and (6). If \(A=D=0\), (5) is nonpositive. For \(t\le S<1\) use \(B(u)+B(v)\le B(S)\le1\), and for \(S\ge1\) use \(S-t\ge S-1\). To see this suffices for (4), take the supremum \(E\) of zero and all one-step excesses with \(x<1\).
If both children are below \(b\), the parent after dividing the children by \(b\) would be \(x+ry\). If \(x+ry\ge1\), use \(B(f)\ge w\) and \(B(x),B(y)\le w\). When \(x+ry<1\) the original excess is at most \(wE\) by (1).
If both children are at least \(b\), write them as \(b+rb u,b+rb v\). Then
\[
 f=b+rb\big(\alpha/r+b(u+rv)\big)<1.
\]
Thus \(b(u+rv)<1\) and monotonicity and (1) bound the excess by \(qE\). The mixed case is (5), so \(E\le wE\) and \(E=0\).

In particular (5) gives a structural criterion throughout the parameter range. Global optimality is equivalent to (6) together with
\[
 B(u)+B(v)\le 1+B(u+v-t)
 \quad(0\le u<t,\ 0\le v<1,\ u+v\ge1).
\]
Necessity of (6) was shown above. For the second inequality, (5) applies when the parent \(f=b+rb\,b(S-t)\), \(S=u+v\), is below one, that is when \(S-t<t/b\). If \(S-t\ge t/b\), then \(t<b\), because \(S-t<v<1\), and the inequality holds automatically. Put \(T=B(t/b)\). Monotonicity and (1) give \(B(u)\le wT\), \(B(v)\le w+qB(t)=w+qwT\) and \(B(S-t)\ge T\). So \(B(u)+B(v)-1-B(S-t)\le -q-q^2T<0\). These two tests suffice because they cover the mixed case, including the intermediate range by (6), and the other cases contract as just proved. The defect \(D\) above uses a stronger inequality only to simplify the sufficient conditions.

Suppose now (T) holds. For the first sufficient regime assume
\[
 w/(1+\alpha)\le q,\qquad
 B(Y)-B(X)\ge 2(w-q)\quad(0\le X\le Y\le1,\ Y-X\ge\alpha).
\qquad\text{(8)}
\]

**Dilation.** For \(z<b\) the defect is at most \(wC\) by scaling. If \(z\ge b>rz\), it is nonpositive by \(B(z)\ge w\), \(B(rz)=wB(rz/b)\le w/(1+\alpha)\). Otherwise write \(z=b+rb u,\ rz=b+rb v\). This requires \(r>b\), and \(u=d+v/r<t\). Then
\[
 wB(rz)-qB(z)
 =w(w-q)+q(wB(v)-qB(u))
 \le w(w-q)-q^2B(d)+qC+q^2 A.
\]
By (7) the first two terms sum to at most zero. Hence \(C\le\max(wC,qC+q^2 A)\) and
\[
                   C\le(q^2/w) A.
\qquad\text{(9)}
\]

**Overflow.** We prove \(D\le qA\). Write \(h=x+y-1\ge0\) and take \(x\ge y\).

* If \(x<b\), for \(h\le\alpha\) use (2) to bound \(B(x)+B(y)\le1\). Otherwise use \(B(x)+B(y)\le2w\) and \(B(h)\ge w-q\) by (8).
* If \(x=b+rb u,\ y=bv<b\), put \(S=u+v\), \(H=h/b=v-r(t-u)\in[0,1)\). The defect is
  \(qB(u)+wB(v)-q-wB(H)\). For \(S\le1\) this is at most \(w/(1+\alpha)-q\) by (2). For \(S>1\), \(H-(S-1)=1-rt-(1-r)u\ge1-t\ge\alpha\). Thus the defect is at most
  \[
    wD+(w-q)(1-B(u))-w[B(H)-B(S-1)].
  \]
  This is at most \(wD\) by (8) since \(2w\ge1\).
* If \(x=b+rb u,\ y=b+rb v\), put \(S=u+v\). For \(S\le1\), \(h-bS\ge\alpha\), so \(B(h)\ge wB(S)+w-q\). Using \(B(u)+B(v)\le B(S)+A\) (at equality \(S=1\) use (2)) bounds the defect by \(qA\). For \(S>1\), \(h=b+rb(S-t)<1\), so the defect is at most \(qD\) by monotonicity.

Taking suprema gives \(D\le\max(wD,qA)\), as required.

**Addition.** Order \(x\ge y\), with \(x+y<1\). For \(x+y<b\) scaling gives defect at most \(wA\). If \(x\ge b\), write \(x=b+rb u,\ y=rb z\), so \(u+z<t\). The defect is
\[
 q[B(u)+B(z)-B(u+z)]+wB(rz)-qB(z)\le qA+C.
\]
In the remaining case \(x,y<b\le x+y\), put \(X=x/b, Y=y/b, z=(X+Y-1)/r\in[0,t)\). The defect is
\[
 w[B(X)+B(Y)-1]-qB(z)\le wD+C,
\]
since \(X+Y-1=rz\). Thus \(A\le\max(wA,qA+C)\). By (9),
\(qA+C\le(q/w)A\). Both multipliers \(w,q/w\) are strictly below one. Consequently \(A=C=D=0\), proving optimality.

## Two explicit regimes

**Large \(b\).** In place of (8), the following conditions suffice for the converse in (T). For some positive integer \(k\), require
\[
 t\le b^k,\qquad 1/(2b)\le b^k,\qquad
 M+w^k\le1,\quad M=w+qw^k.
\qquad\text{(10)}
\]
Also require either \(w M\le q\) or both \(r\le b^k\) and \(w^{k+1}\le q\).

Indeed \(B(z)\le M\) for \(z<1\) by (1), since \(B(t)\le B(b^k)=w^k\). In the first alternative, (9) still follows since the crossing case uses \(B(rz/b)\le M\). In the second, \(B(rz)\le w^k B(z)\) and \(C=0\). In the addition case \(x,y<b\le x+y<1\), the smaller of \(X,Y\) is below \(1/(2b)\), so \(B(X)+B(Y)\le1\) and the defect is nonpositive. Thus the same contraction proves \(A=0\) without using \(D\). In (5) one has \(B(u)+B(v)\le w^k+M\le1\), so the second line is also nonpositive. The argument for \(E\) now applies.

For part 3, put \(p=1/(1+r)\) and take \(k\) so large that \(2p^k\le1-p\). For \(b\) close enough to one we have \(b^k\ge\max(r,t,1/(2b))\) and \(b>r\), since \(t\to0\). Then (10) and its second alternative hold uniformly for \(w\le p\) in our range. In this alternative \(C=0\) was obtained without (7), so bold is optimal with no condition on \(B(d)\).

**Uniform neighborhood of one half.** Choose an integer \(N\ge1\) with \((1-a/5)^N<a\) and take
\[
 \epsilon(a)=\min\left\{\frac1{20},\ \frac{a(2/5)^N}{8(1+a)}\right\}.
\]
Then \(w\le11/20\), \(q\ge 9/20\), and \(w-q\le a/4\le q\alpha\). If \(b\ge1-a/5\), then \(b\ge4/5\), \(t\le1/(5b)\le1/4\), and (10) holds for \(k=2\) with \(wM\le q\). Indeed \(2b^3\ge1\), and \(w+(2-w)w^2\) and \(w(w+(1-w)w^2)\) are increasing on this range and at \(11/20\) are respectively below one and below \(9/20\).

Otherwise \(b^N<a\). For an interval \([X,Y]\subset[0,1]\) of length at least \(\alpha\), if \(Y=1\) then (2) gives increment at least \(a/(1+a)\). If \(X<b\le Y\) the increment is at least \(wa/(1+a)\) by (1), (2). In all other cases both endpoints lie in one branch and \(Y<1\). Apply its forward map \(z\mapsto z/b\) or \(z\mapsto(z-b)/(rb)\). Length grows by at least \(1/b\) and the original increment is at least \(q\) times the new one. This cannot continue for \(N\) steps as the resulting length would exceed one. The original increment is therefore at least
\((2/5)^N a/(2(1+a))\ge2(w-q)\), proving (8). This completes the equivalence (T).

## Threshold and scale at the corner

Fix \(\alpha\in(0,1)\). For \(r\) sufficiently near one, \(b<r\) and the entire probability range lies in the neighborhood just proved with \(a=\alpha\). For fixed \(r,\alpha\) and \(1/2\le w_1<w_2\le11/20\), subtract (1) at the two weights. The uniform difference \(L=\sup_{[0,1]}|B_{w_2}-B_{w_1}|\) satisfies
\(L\le(w_2-w_1)+(11/20)L\) since the change in each branch with fixed continuation is bounded by the weight change. Thus the Lipschitz constant is at most \(20/9\). As \(K'(w)=(3w-1)/(1-w)^3\ge4\), \(K(w)-B_w(d)\) is continuous and strictly increasing. It is negative at one half since \(B_{1/2}(d)>0\) by (1) and monotonicity, and positive at the fair endpoint by (2). Its unique zero gives the threshold in (T). Optimality at one half itself is Theorem 1 of the source. It also follows here by taking the limit in (4) from above.

For (R), choose \(n\) with \(b^{n+1}<d\le b^n\), and write \(D_0=d/b^n\in(b,1]\). Then
\[
 B_w(d)=w^n B_w(D_0),\qquad w\le B_w(D_0)\le1.
\]
Since \(b\to(1+\alpha)/2<1\), \(n=O_\alpha(|\log(1-r)|)\). As \(0<w_c-1/2\le 1/(1+r)-1/2=O(1-r)\), we have \((2w_c)^n\to1\). The Lipschitz bound and the lower bound at \(D_0\) show \(B_{w_c}(d)/B_{1/2}(d)\to1\). Now use \(K'(1/2)=4\). Finally \(2^{-n}\) is within a factor of two of \(d^{\log(1/2)/\log b}\), and the exponent differs from its limit by \(O_\alpha(1-r)\). Multiplication of that difference by \(\log d\) tends to zero. This proves the asserted order, whose exponent is strictly greater than one.
