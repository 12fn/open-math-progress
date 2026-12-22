# Reversible steps, changes at release and the possible noise curves

> **Checking status** — written by an AI referee and checked by one more AI session. No human review. No Lean proof. [Independent symbolic checks](checks/independent.py) cover the formulas and examples. The general realization argument is a paper proof.

The [main example](proof.md) binds just once and always restarts in A. We relax these assumptions separately. Finally we describe all possible scaled randomness curves for one capture with equal branch means. In each case $`T`$ is the time between product releases and $`r=\operatorname{Var}(T)/(\mathbb ET)^2`$. We call a polynomial of degree at most two quadratic.

## 1. Reversible binding and internal steps

**Theorem 1.** Take positive $`a,b,f,g,h,k`$. Write $`s=a+b`$, $`H=g+h`$ and set

```math
 p=\frac{fh}{f+H},\qquad q=kp,\qquad q'=\frac{kfh}{H},
 \qquad e=\frac1{1+k},\quad R=1-e,\quad \tau=\frac e p .
```

| Transition | Forward rate | Reverse rate |
|---|---:|---:|
| A to B | $`a`$ | $`b`$ |
| A to U by binding | $`x`$ | $`q`$ |
| B to V by binding | $`x`$ | $`q'`$ |
| V to W | $`f`$ | $`g`$ |
| U to product | $`p`$ | 0 |
| W to product | $`h`$ | 0 |

Hold product concentration at zero. After either release start afresh in B with fixed probability $`y`$ and in A otherwise. From either free state the mean is $`m=(1+\tau x)/(ex)`$, so $`K_M=1/\tau`$. There is a quadratic $`Q`$ such that

```math
 (1+\tau x)^2r=Q(x)+\frac{C}{x+(1+k)s},\qquad
 C=2s(a-sy)\left(\frac{k}{H}-\frac{(1+k)s}{fh}\right).
```

Thus the quadratic condition holds exactly at free equilibrium $`y=a/s`$ or at the additional cancellation $`kfh=(1+k)sH`$.

**Proof.** A bound visit ends in release or a return to the originating free state. For a visit of length $`L`$, let $`B_i(z)=\mathbb E_i e^{-zL}`$ and let $`J_i(z)`$ be the same expectation restricted to return, with $`i`$ the free state of origin. Conditioning on the next jump gives

```math
 B_A=\frac{p+q}{z+p+q},\quad J_A=\frac{q}{z+p+q},\qquad
 B_B=\frac{q'(z+H)+fh}{D(z)},\quad J_B=\frac{q'(z+H)}{D(z)},
 \quad D(z)=(z+f+q')(z+H)-fg .
```

For the B branch, a trip from V to W and back contributes the factor $`fg/((z+f+q')(z+H))`$ in a geometric sum. Both visits have finite moments and success probability $`e>0`$. The finite chain can reach product from every state, so for fixed $`x>0`$ the time to product has a geometric tail bound at integer times.

Here $`D(0)=fh/e`$. For either branch $`J_i(0)=R`$ and $`-B'_i(0)=\tau`$. Write $`\sigma_i=B_i''(0)`$ and $`d_i=-J_i'(0)`$. Differentiating gives

```math
 \sigma_A=2\tau^2,\quad d_A=R\tau,\qquad
 \sigma_A-\sigma_B=2\left(\frac e{fh}-\frac{R\tau}{H}\right),
 \qquad d_A-d_B=\frac{Re}{H}.
```

For $`(i,j)=(A,B),(B,A)`$ put $`a_A=a,a_B=b`$. Conditioning on the first free jump and, for a capture, the entire visit gives

```math
 xe m_i+a_i(m_i-m_j)=1+x\tau,\qquad
 xe u_i+a_i(u_i-u_j)=2m_i+x(\sigma_i+2d_i m_i),
```

where $`u_i`$ is the second raw moment. The cross term uses the visit length **on return**, since only then is there another wait. Subtract the two mean equations to get $`m_A=m_B=m`$. Subtract the second moment equations to obtain

```math
 u_A-u_B=\frac{2(xe/(fh)+R/H)}{xe+s}.
```

Insert this in the A equation. Multiplying $`u_A-y(u_A-u_B)-m^2`$ by $`(xe)^2`$ gives

```math
 1+\tau^2x^2+2R\tau x
 -\frac{2xe(a+yxe)(xe/(fh)+R/H)}{xe+s}.
```

Division leaves a polynomial of degree at most two. Multiplying by $`x+s/e`$ and evaluating at $`-s/e`$ gives the stated $`C`$.

**Example.** With $`y=0`$, $`a=b=g=1`$, $`f=h=2`$ and $`k=1/4`$, the rates $`(p,q,q')`$ are $`(4/5,1/5,1/3)`$. Then

```math
 m=\frac54(1+1/x),\qquad
 (1+x)^2r=x^2+\frac{28}{15}-\frac{13}{3(2x+5)} .
```

The third difference at $`1,2,3,4`$ is $`16/693`$. Sending $`g,k`$ to zero recovers the main example.

**Product rebinding.** For this example the edges other than release form a tree. At positive product concentration $`P`$, reverse the two releases from A with rates $`4P/K`$ into U and $`12P/K`$ into W, for an equilibrium constant $`K>0`$. Around the two forward turnover cycles, the ratios of forward to reverse rate products are respectively

```math
 \frac{x(4/5)}{(1/5)(4P/K)}
 =\frac{1\cdot x\cdot2\cdot2}{1\cdot(1/3)\cdot1\cdot(12P/K)}
 =\frac{Kx}{P}.
```

These two cycles generate the cycle space. The turnover calculation takes $`P=0`$. At fixed $`P>0`$ a release is reachable even at $`x=0`$ from every state. The finite first-passage matrix then stays invertible near zero, so the mean time between gross releases stays bounded.

## 2. Branch-dependent release

**Theorem 2.** Return to one irreversible capture of rate $`x`$ and switching rates $`a,b>0`$. Both branches have mean one and variances $`v,w`$. After the A branch restart in B with probability $`t_A`$. After the B branch restart in A with probability $`t_B`$. Otherwise keep the conformation. With these fixed probabilities the stationary interval law gives

```math
 (1+x)^2r=1+x^2\left[v+(w-v)\frac{a+t_A x}{s+(t_A+t_B)x}\right].
```

For $`v\ne w`$ this is quadratic exactly when $`a t_B=b t_A`$. Equivalently the release transition preserves the free equilibrium. Keeping the conformation is one such case.

**Proof.** The chain of captured conformations has strictly positive transition probabilities because both free states can be reached before capture. Thus its stationary law is unique and attracting. With $`y`$ the stationary probability of starting in B and $`z`$ that of capture in B, [conditioning on capture](proof.md#2-conditioning-on-capture) gives

```math
 z=\frac{xy+a}{x+s},\qquad y=t_A(1-z)+(1-t_B)z.
```

Solving gives the fraction in the theorem. The conditional mean is constant, so only the mixture of variances changes. The derivative of $`z`$ is $`(bt_A-at_B)/(s+(t_A+t_B)x)^2`$. When this is nonzero the fraction has a pole away from zero that multiplication by $`x^2`$ cannot remove.

**Counting products.** For finite Markov branches, dependence between cycles can persist, but the conditional mean of each interval given the past at its start is $`m=1+1/x`$. Thus distinct intervals are uncorrelated. Here is a direct check of the long-time count formula. Start at a release. Write $`N(t)`$ for the number of subsequent releases by time $`t`$, $`J=N(t)+1`$ and $`S_j`$ for the sum of the first $`j`$ intervals. At fixed $`x`$, $`\mathbb EJ<\infty`$ by the bounded jump rates. The overshoot $`S_J-t`$ has uniformly bounded second moment by conditioning on the state at time $`t`$.

Let $`I_i`$ be the branch captured in interval $`i`$ and start with a preceding branch $`I_0`$. Given the history through interval $`i-1`$ before the next reset draw, the conditional variance of interval $`i`$ is a function $`V(I_{i-1})`$. Write $`\bar V`$ for its stationary average, the stationary interval variance. The centered sums $`M_j=S_j-jm`$ are a martingale. Since $`\{J\ge i\}`$ is known before interval $`i`$, orthogonality and bounded conditional variance give by truncation and mean-square convergence

```math
 \mathbb E M_J=0,\qquad
 \mathbb E M_J^2=\mathbb E\sum_{i=1}^J V(I_{i-1})=\bar V\mathbb EJ+O(1).
```

For the last equality, if $`P_0`$ is the two-state transition matrix of captures, solve $`(I-P_0)h=V-\bar V\mathbf1`$. This is possible because its range is the one-dimensional subspace of stationary mean zero. The expected sum of the centered terms telescopes to $`\mathbb E[h(I_0)-h(I_J)]`$. Now $`mJ=t+(S_J-t)-M_J`$ gives $`\mathbb EJ=t/m+O(1)`$. The overshoot contributes at most $`O(\sqrt t)`$ to the variance including covariance. Hence $`\operatorname{Var}N(t)/\mathbb EN(t)\to\bar V/m^2=r`$.

## 3. All possible numerators with equal branch means

**Theorem 3.** Allow any finite free continuous-time Markov chain with a fixed starting law and a single capture of total rate $`x`$ from each state. There is no unbinding. Each capture starts a finite Markov network with fixed rates, eventual completion and mean duration one. The choice of entry state can be random with fixed probabilities. The attainable functions are exactly

```math
 F(x)=(1+x)^2r=1+x^2\phi(x),\qquad
 \phi(x)=x\int_0^\infty e^{-xt}L(t)\,dt ,
```

where $`L(t)>0`$ for every $`t\ge0`$ and

```math
 L(t)=c+\sum_j e^{-\lambda_j t}
 \big(P_j(t)\cos(\omega_j t)+Q_j(t)\sin(\omega_j t)\big).
```

Here $`c>0`$, the sum is finite, the $`\lambda_j`$ are positive, the frequencies are real and the polynomials are real. The quadratic case is exactly constant $`L`$. The [main criterion](proof.md#4-when-can-free-switching-be-invisible) also tests models with unequal means that average to one at every time.

**Necessity.** If $`G`$ is the free generator, $`\rho`$ the start row and $`w`$ the column of branch variances, then $`L(t)=\rho e^{tG}w`$ by conditioning on the capture time. Every variance is positive because a path of positive probability takes at least one nondegenerate exponential holding time. Thus $`L\ge\min_i w_i>0`$. The matrix $`I+G/d`$ is stochastic for $`d`$ greater than every exit rate. Its eigenvalues lie in the closed unit disk and its powers are bounded. Hence zero is semisimple for $`G`$ and all other eigenvalues have negative real part. The real Jordan expansion gives the asserted form and positive limit. The equivalence for constant $`L`$ follows from §4 of the main proof applied to $`\mathbf1+w`$.

**Sufficiency.** We construct a finite generator with the required expectation. A constant needs just one state. Otherwise let $`V`$ be the real span of $`L-c`$ and its derivatives. Differentiation $`D`$ preserves this finite-dimensional space. Its eigenvalues have negative real part, as is seen by differentiating the polynomial times exponential terms over the complex numbers. In the affine space $`c+V`$, shifting by $`t`$ acts on the displacement from $`c`$ by $`e^{tD}`$.

Choose $`\delta>0`$ smaller than the least decay rate. For any initial norm on $`V`$ the norm

```math
 \|u\|_*=\sup_{t\ge0} e^{\delta t}\|e^{tD}u\|
```

is finite by exponential decay and contracts under a shift by $`h`$ by a factor at most $`e^{-\delta h}`$. Let $`K`$ be the closed convex hull of all nonnegative shifts of $`L`$. It is compact by boundedness and finite dimension, and invariant under forward shifts. Since $`L`$ is continuous and tends to $`c>0`$, its infimum is positive. Every $`u\in K`$ has $`u(0)\ge\inf L`$.

Write $`K_r`$ for the closed $`r`$-neighborhood of $`K`$ in this norm. Choose $`r>0`$ small enough that evaluation at zero stays positive on $`K_r`$, by continuity. Shifting sends $`K_r`$ into $`K_{r e^{-\delta h}}`$. The map $`u\mapsto u+h u'`$ differs from shifting by at most $`Mh^2`$ uniformly there for $`0<h\le1`$, by the exponential series on the bounded set of displacements. Choose $`h`$ small enough that $`r'=r e^{-\delta h}+Mh^2<r`$.

There is a polytope $`P`$ between $`K_{r'}`$ and $`K_r`$. Indeed take all closed cubes of a coordinate grid meeting $`K_{r'}`$, with diameter less than $`r-r'`$ in this norm. Only finitely many meet it. Their convex hull lies in the convex set $`K_r`$ and contains $`K_{r'}`$. Thus the map $`u\mapsto u+h u'`$ sends $`P`$ into itself.

List the vertices $`u_i`$. There is a row-stochastic matrix $`B`$ with $`u_i+h u_i'=\sum_j B_{ij}u_j`$. Then $`G=(B-I)/h`$ has nonnegative off-diagonal entries and row sums zero. The column $`u(t)`$ satisfies $`u'=Gu`$ with $`w=u(0)>0`$ entrywise. Express $`L\in P`$ as a convex combination of the vertices with weights $`\rho`$. This gives $`L(t)=\rho e^{tG}w`$.

**Building the bound states.** Each entry $`v`$ of $`w`$ can be realized at mean one.

* If $`0<v<1`$, choose a positive integer $`m`$ with $`1/(m+1)\le v`$. Use independent successive exponentials with means $`y,(1-y)/m,\ldots,(1-y)/m`$ (the latter repeated $`m`$ times). As $`y`$ increases from $`1/(m+1)`$ towards one, the variance $`y^2+(1-y)^2/m`$ covers $`[1/(m+1),1)`$.
* For $`v=1`$ use one exponential. For $`v>1`$ choose exponentials of means $`1/2`$ and $`v`$ with probabilities $`(v-1)/(v-1/2)`$ and its complement. The first two raw moments are $`1,1+v`$. Split the capture rate in those proportions.

This completes the realization.

### Consequences

* **No fixed finite number of smooth parameters suffices.** At any $`N`$ distinct positive concentrations $`x_j`$, vary $`L=1+\sum_{i=1}^N c_i e^{-it}`$ near $`c_i=0`$ (here $`i`$ is an integer index). Positivity persists. The matrix taking coefficients to changes in $`\phi`$ is $`x_j/(x_j+i)`$. A linear dependence would give a sum of simple fractions vanishing at $`N`$ points after division by $`x_j`$. Its numerator has degree at most $`N-1`$, so all residues vanish. The attainable data contain an open set. A smooth map from an open subset of fewer than $`N`$ real dimensions has image of zero $`N`$-dimensional volume, by covering its domain by countably many compact cubes on each of which it is Lipschitz.
* **Some tests survive.** $`F>1`$ and $`(F-1)/x^2`$ is between the smallest and largest branch variances. Also $`(F-1)/x^3`$ is completely monotone. Its derivative of order $`j`$ multiplied by $`(-1)^j`$ is the integral of $`t^j e^{-xt}L(t)`$, by boundedness of $`L`$ and exponential domination.
* **An oscillating example.** Use ten free states $`j=0,\ldots,9`$ in a directed ring and one absorbing state of the free chain, still able to bind. Put $`\theta=\pi/5`$. Move one place forward at rate $`d=3/\sin\theta`$ and leave the ring for the extra state at rate $`1-d(1-\cos\theta)=1-3\tan(\pi/10)>0`$. Give the ring states variances $`1+\cos(j\theta)/2`$ and the extra state variance one. Starting at zero gives $`L(t)=1+e^{-t}\cos(3t)/2`$ because the vector with entries $`e^{\mathrm i j\theta}`$ and zero off the ring has eigenvalue $`-1+3\mathrm i`$.

