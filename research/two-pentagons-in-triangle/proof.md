# Two regular pentagons of arbitrary sizes in a unit equilateral triangle

## Theorem

Among pairs of closed regular pentagons with positive sides, contained in an equilateral triangle of side one and having disjoint interiors, the maximum sum of one side length from each is
\[
 \boxed{\,\frac{3q^3+11q^2-11q-38}{10}\,},\qquad q=2\cos(\pi/15).
\]
Boundary contact is allowed. Each pentagon may be translated and rotated independently. The proof supplies one maximizer.

The strategy is to measure the cost of each piece in the direction of a separating line. A single piece that touches all three walls serves as a scale reference at each orientation. After sorting by cost per unit side length, we can bound the two costs **separately**. A piecewise linear comparison function makes the two bounds sharp at the same separator. The only numerical-looking step is a list of exact polynomial inequalities in one fixed algebraic number.

## 1. Coordinates and exact arithmetic

Write
\[
 f(X)=X^4+X^3-4X^2-4X+1.
\]
The five-angle identity gives
\((q-1)f(q)=q^5-5q^3+5q-1=0\).
We have \(19/10<q<2\) by \(1-u^2/2\le\cos u\) and \(\pi<4\).
On this interval \(f'>0\), directly from \(4X^3+3X^2-8X-4\). Thus the indicated root is unambiguous. Below, \([a_0,a_1,a_2,a_3]\) means \(\sum_{j=0}^3 a_j q^j\). The following constants will be used throughout.
\[
\begin{aligned}
 a&=[-8,-11,2,3], & b&=[4,0,-1,0], &c&=[-7,-4,2,1],\\
 D&=[15,8,-4,-2], & T&=[1,-6,-1,2], &r&=[-4,10,2,-3],\\
 K&=[-4,7,3,-1]/10 .
\end{aligned}
\]
They satisfy
\[
 D>0,\quad 0<T,r<1,\quad K>1,\quad
 T(a-b)=b,\quad r=1-Ta,\quad 2rK=rq+1-T,\quad DK=[-38,-11,11,3]/10.
\]
In particular, the theorem asserts the value \(DK\).

Here and below finite algebraic checks can be made by the following rule. Reduce products by
\[
 q^4=-1+4q+4q^2-q^3 .
\]
For signs use the rational bracket
\[
 \frac{1956295201467611275857133495739}{10^{30}}
 <q<
 \frac{1956295201467611275857133495740}{10^{30}} .
\]
Its endpoints have opposite signs under \(f\), negative on the left. To lower-bound a reduced cubic evaluate each positive term at the left endpoint and each negative term at the right. For an upper bound exchange endpoints. A zero coefficient vector proves equality. Section 6 specifies exactly which checks are required. The accompanying `check.py` uses the same reduction and a tighter bracket by rational bisection. Lean proves the signs with integer arithmetic.

Use barycentric coordinates \((u_0,u_1,u_2)\) summing to one in a counterclockwise unit equilateral triangle. For example take the vertices \((1/\sqrt3,0),(-1/(2\sqrt3),1/2),(-1/(2\sqrt3),-1/2)\). Membership means all three coordinates are nonnegative. A displacement with first two coordinates \(x,y\) has last coordinate \(-x-y\) and squared length
\[
 N(x,y)=x^2+xy+y^2 .
\]
Indeed the basis from the third triangle vertex to the first two consists of unit vectors enclosing \(60^\circ\). In this basis the positive quarter-turn is \((x,y)\mapsto(-x-2y,2x+y)/\sqrt3\), by direct substitution. The positive \(72^\circ\) rotation \(U\) therefore satisfies
\[
 6U(x,y)=(C_6 x-S_6(x+2y),\ C_6 y+S_6(2x+y)),\quad
 C_6=3(\sqrt5-1)/2,\quad S_6=\sqrt{(36-C_6^2)/3}.
\]
Here \(C_6=6\cos(2\pi/5)\). For example, summing fifth roots of unity gives \(1+2\cos(2\pi/5)+2\cos(4\pi/5)=0\), determining the positive cosine. For the calculations \(C_6=[-3,-9,0,3]\) and \(S_6=[1,5,0,-1]\), checked by the two square identities and positivity.

Five cyclically listed vertices with a nonzero first edge describe a counterclockwise regular pentagon exactly when each next edge is \(U\) times the preceding one, including wraparound. Indeed, from any first directed edge a translated, rotated and positively scaled regular pentagon realizes that edge. The recurrence then specifies all remaining vertices. Reversing a clockwise listing allows the positive turn convention. A convex polygon lies inside the triangle exactly when its vertices do.

## 2. Three intervals cover every orientation

Use the four rows of five triples below, indexed from zero. The entries in each row are successive vertices, and \(V_{3,i}=V_{0,i+1}\) with indices modulo five.
\[
\begin{array}{c|ccc}
 i&V_{0,i}& V_{1,i}& V_{2,i}\\ \hline
0&(a,1-a,0)&(1-a,a,0)&(c,1-c,0)\\
1&(b,1-2b,b)&(0,1-c,c)&(0,a,1-a)\\
2&(0,1-a,a)&(0,c,1-c)&(b,b,1-2b)\\
3&(c,0,1-c)&(1-a,0,a)&(a,0,1-a)\\
4&(1-c,0,c)&(1-2b,b,b)&(1-c,c,0)
\end{array}
\]
Define \(E_{si}\) to be the first two coordinates of \(V_{s,i+1}-V_{s,i}\). For \(s=0,1,2\) and \(0\le z\le1\), interpolate the corresponding vertices
\[
 F_{si}(z)=(1-z)V_{s,i}+zV_{s+1,i}.
\]
These are the reference pentagons. The elementary checks on the table are as follows.

* Every triple is nonnegative and sums to one. For each adjacent row pair, each coordinate has a common zero at some index, so each reference pentagon touches all three walls.
* Within each row \(E_{s,i+1}=UE_{si}\) and \(N(E_{si})=D^2\).
* For adjacent rows, put \((x,y)=E_{si}\) and \((u,v)=E_{s+1,i}\). Then
\[
 xv-yu>0,\qquad 2(xu+yv)+xv+yu=D^2(q^2-2).
\]
These checks use the reduction in §1. By linearity the edge recurrence holds at every \(z\). Expanding \(N\) using the last two checks gives the side length \(D d(z)\), where
\[
 d(z)=\sqrt{1-(4-q^2)z(1-z)}
     =\sqrt{(q/2)^2+(1-q^2/4)(1-2z)^2}.
\]
Thus \(0<d(z)\le1\), and \(d\) is convex as the norm of an affine function.

To see that no orientation is lost, let \(e\ne0\) be an arbitrary first edge in the two-coordinate basis. In the cyclic order
\[
 E_{00},E_{10},E_{20}, E_{01},E_{11},E_{21},\ldots,E_{04},E_{14},E_{24}
\]
consider the numbers \(\det(E_{si},e)\). Those with \(s=0\) sum to zero by edge closure. There is an adjacent pair with the first number nonnegative and the next nonpositive. Otherwise, starting at any nonnegative entry and walking once around, every entry would be positive. By the row-3 rule this pair comes from \(E_{si},E_{s+1,i}\) for some \(s,i\). Their positive determinant implies
\[
 e=\alpha E_{si}+\beta E_{s+1,i},\qquad
 \alpha=\frac{\det(e,E_{s+1,i})}{\det(E_{si},E_{s+1,i})}\ge0,\quad
 \beta=\frac{\det(E_{si},e)}{\det(E_{si},E_{s+1,i})}\ge0 .
\]
Put \(x=\alpha+\beta>0,\ z=\beta/x\). After a cyclic relabeling and alignment of the initial point, the recurrence forces the pentagon to have vertices
\[
                    x F_{si}(z)+o \quad(0\le i<5)
\]
with a fixed triple \(o\) of sum \(1-x\). By the common zeros it fits exactly when \(o\) is coordinatewise nonnegative. In particular \(x\le1\). Conversely every such choice defines a contained regular pentagon with side \(xD d(z)\).

## 3. Separating the two pieces

Disjoint interiors are equivalent to weak separation by a nonconstant affine functional, with one polygon at levels no higher than the other. Here is a short justification. Shrink each compact convex polygon about an interior point by factors \(1-1/n\), \(n\ge2\). The shrunken polygons lie in the respective interiors by convexity, using a small open ball about each center. If the interiors are disjoint, nearest points of the shrunken polygons have positive distance. The unit vector from the first nearest point to the second separates them by projection, as follows by differentiating squared distance along any segment from either nearest point into its polygon. Take a convergent subsequence of these unit vectors and pass to the limit for the finitely many vertex pairs. Convexity extends their inequalities to both polygons. Conversely an interior point common to both would give a ball common to them, impossible under weak separation.

Pick such a functional. Its values at the triangle vertices determine it. Subtract its smallest value and divide by its positive range. After labeling the walls, the levels on the three vertices are \(0,t,1\) for \(0\le t\le1\). Thus the level is \(u_2+t u_1\). Any relabeling of an equilateral triangle is an isometry, and the cyclic order of each pentagon can be chosen anew.

Let the lower piece A have reference vertices \(F_i\), factor \(x\) and relative side \(d_A=d(z_A)\). For the higher piece B use \(G_j,y,d_B\). Define costs
\[
 P=\max_i(F_{i,2}+t F_{i,1}),\qquad Q=\max_j(G_{j,0}+(1-t)G_{j,1}).
\]
The second measures the complementary level. Nonnegative offsets imply
\[
               xP+yQ\le1.
\]
This bound is sufficient too. Choose offsets \((1-x,0,0)\) and \((0,0,1-y)\). The two extreme levels are then \(xP\) and \(1-yQ\). This is translation elimination for a triangle. For related fixed-direction linear programming see [Nakano, §1](https://raw.githubusercontent.com/konoha-ily2/packing-optimality-certificates/v1.7.1/paper/p5.pdf) and [Berthold et al., §6](https://arxiv.org/pdf/2605.04850v2).

We can arrange \(P d_B\le Q d_A\). Indeed, negate the direction if needed, complementing all levels and swapping the pieces. This interchanges the two extreme triangle labels, sends \(t\) to \(1-t\), and interchanges the costs. For a direct check, reversing the coordinates of \(F_{si}(z)\) gives \(F_{2-s,1-i}(1-z)\) with indices modulo five. Also \(d(1-z)=d(z)\). The cost ordering uses no assumption about which side length is larger.


## 4. Two inequalities suffice

Let \(R(t)\) be the continuous function affine on \([0,T]\) and \([T,1]\) with
\[
           R(0)=1,\qquad R(T)=r,\qquad R(1)=55/100.
\]
It is positive. The following inequalities hold for **any** independently chosen references and every \(t\) in the unit interval.
\[
 \boxed{\quad P\ge 1+(d_A-K)R(t),\qquad Q\ge d_B R(t).\quad}\qquad\text{(1)}
\]
We prove them in §6. To see why these are useful, \(Q>0\) and the cost order give
\[
\begin{aligned}
 Q(xd_A+yd_B)
   &\le d_B+x(Qd_A-Pd_B)\\
   &\le Qd_A+(1-P)d_B\\
   &\le Qd_A+(K-d_A)R(t)d_B\\
   &\le QK.
\end{aligned}
\]
In order, we used the separation budget, \(x\le1\) with the nonnegative coefficient of \(x\), the first inequality in (1), then the second and \(K>d_A\). Dividing by \(Q\) and multiplying by \(D\) proves the desired upper bound.

## 5. A packing attaining the bound

Take \(t=T\), use row pair \(s=2\) at \(z_A=1/2\) for A, and row \(s=1\) at \(z_B=0\) for B. The five projections in each case give
\[
 P=(1+T)/2\quad\text{at indices }1,2,\qquad Q=r\quad\text{at indices }0,4.
\]
In fact B's two displayed values are \(1-aT\) and \(1-b-bT\), explaining the choice \(T(a-b)=b\). The two sides in the packing are
\[
 Dq/2\in(0.360113611983,0.360113611984),\quad
 D(K-q/2)\in(0.143837551161,0.143837551162).
\]
An explicit vertex prescription in the unit triangle of §1 is
\[
 A_i=(V_{2,i}+V_{3,i})/2,\qquad
 B_i=y V_{1,i}+(0,0,1-y),\qquad y=K-q/2=(1-T)/(2r).
\]
Here \(0<y<1\) and \(P+yQ=1\), so the pieces are contained and weakly separated. Their side sum is \(DK\), as claimed. Both inequalities in (1) are tight in these orientations.

## 6. Certificate for (1)

For either piece with sector \(s\) and orientation \(z\) write \(F_i=F_{si}(z)\), and set
\[
 L_i^A(z,t)=F_{i,2}+tF_{i,1},\qquad
 L_i^B(z,t)=F_{i,0}+(1-t)F_{i,1}.
\]
Each is affine in either variable when the other is fixed. Define upper bounds on \(d(n/8)\) by
\[
\begin{array}{c|rrrrrrr}
 n&0&2&4&5&6&7&8\\\hline
 H_n&1&9837/10000&q/2&9796/10000&9837/10000&9905/10000&1
\end{array}
\]
Check \(H_n>0\) and \(H_n^2\ge 1-(4-q^2)n(8-n)/64\). The linear interpolant \(H(z)\) between **any two** listed endpoints bounds \(d(z)\) above on that interval by convexity. This allows different partitions for different sectors.

The following is the rectangle part of [certificate.txt](certificate.txt). Each line gives the role, sector, separator interval (L for \([0,T]\), H for \([T,1]\)), two integers \(l,h\) specifying \(l/8\le z\le h/8\), two vertex indices \(i,j\), and an integer weight \(m\) in percent for \(i\).

~~~text
A 0 L 0 8 2 3 59
A 0 H 0 8 2 2 100
A 1 L 0 8 2 2 100
A 1 H 0 8 2 2 100
A 2 L 0 4 2 2 100
A 2 L 4 5 1 2 33
A 2 L 5 6 1 2 39
A 2 L 6 7 1 2 45
A 2 L 7 8 1 2 51
A 2 H 0 2 2 2 100
A 2 H 2 4 1 2 14
A 2 H 4 8 1 1 100
B 0 L 0 8 0 0 100
B 0 H 0 4 0 4 60
B 0 H 4 8 0 4 35
B 1 L 0 2 0 0 100
B 1 L 2 4 0 4 92
B 1 L 4 8 0 4 75
B 1 H 0 8 4 4 100
B 2 L 0 8 4 4 100
B 2 H 0 8 4 4 100
~~~

For a row of role \(p\) form the weighted projection \(W=(mL_i^p+(100-m)L_j^p)/100\). It never exceeds the maximum over vertices. For \(n=l,h\) and each endpoint \(t\) of that row's separator interval, check the following four inequalities per row, using the applicable formula at each corner.
\[
\begin{array}{ll}
 A & W(n/8,t)-1+(K-H_n)R(t)\ \ge0,\\
 B & W(n/8,t)-H_n R(t)\ \ge0 .
\end{array}\qquad\text{(2)}
\]
The check gives 70 strictly positive differences and 14 zeros. For instance the row with \(m=33\) uses A vertices 1 and 2. At \(z=1/2,t=T\) both vertices give \((1+T)/2\). Thus its corner difference reduces to \((T-1)/2+(K-q/2)r=0\). The same test permits nonzero weights on two vertices even when neither alone gives the bound over the entire rectangle.

Replacing \(H_n\) in (2) by its row interpolant makes the difference affine in each variable separately on this rectangle. A function of this form is a convex combination of its four corner values by two successive linear interpolations. The corner tests therefore imply (2) throughout. Since \(R>0\) and \(d\le H\), replacing the interpolant by \(d\) preserves the inequalities. Maximizing over the vertices can only help. For each role, sector and separator interval the listed orientation intervals concatenate from 0 to 1. This proves (1) everywhere, including at the shared boundaries, and completes the proof.

### Reproducing the arithmetic

The following pseudocode describes the complete corner calculation. Use coefficient vectors and the reduction and sign test in §1. Rational factors can be left as fractions.

~~~text
for each role, sector, separator interval:
    check successive pairs (l,h) cover 0 through 8 with no gaps
for each row:
    check 0 <= m <= 100
    for n in (l,h):
        z = n/8
        check H[n] > 0 and H[n]^2 >= 1-(4-q^2)*z*(1-z)
        for (t,R) in ((0,1),(T,r)) if L else ((T,r),(1,55/100)):
            for k in (i,j):
                (X,Y,Z) = (1-z)*V[s,k] + z*V[s+1,k]
                L[k] = Z+t*Y if role A else X+(1-t)*Y
            W = (m*L[i]+(100-m)*L[j])/100
            check W >= 1+(H[n]-K)*R if role A else W >= H[n]*R
~~~

For §5 use the same vertex computation over all five indices with the indicated \(s,z,t\), taking maxima. For sections 1–2 the identities and comparisons are listed there. The resulting checks require only integer operations after denominators are cleared. The 20-place enclosure follows by comparing \(10^{20}DK\) with 50395116314516816939 and its successor. The two programs use different implementations. Python also derives the table by projecting unit-circumradius pentagons onto the wall normals. Lean proves the direct edge checks and uses a bound on each chord's slope to verify the interpolation step algebraically. See [the formalization guide](lean/faithfulness.md).
