# Proofs: zeros of Jacobi polynomials and the extra point

For α, β > −1 the Jacobi polynomial $`P_N^{\alpha,\beta}`$ has degree N and N simple zeros, all in (−1, 1).

## 1. The counterexample

n = 2, α = 0, β = 3/2, t = 1/2. The formula

```math
P_N^{\alpha,\beta}(x)=\binom{N+\alpha}{N}\sum_{k=0}^N\frac{(-N)_k\,(N+\alpha+\beta+1)_k}{(\alpha+1)_k\,k!}\Bigl(\frac{1-x}2\Bigr)^k,\qquad (a)_k=a(a+1)\cdots(a+k-1),
```

gives with N = 3 and z = (1 − x)/2

```math
P_3^{0,3/2}=1-\tfrac{33}2z+\tfrac{429}8z^2-\tfrac{715}{16}z^3=\tfrac1{128}\,(715x^3-429x^2-231x+73).
```

For N = 1 the formula gives the zero (β − α)/(α + β + 2). For $`P_1^{1/2,3/2}`$ this is 1/4. The extra point is

```math
\frac{\frac94+\frac12\bigl(\frac32+4\cdot\frac92\bigr)}{6\cdot\frac{15}2}=\frac{12}{45}=\frac4{15}.
```

The values of the cubic at −1, 0, 1/4, 4/15, 1 are −840, 73, −25/64, −749/135, 128. So its zeros $`x_1<x_2<x_3`$ satisfy

```math
-1<x_1<0<x_2<\tfrac14<\tfrac4{15}<x_3<1 .
```

Between $`x_1`$ and $`x_2`$ there is neither the zero 1/4 nor the point 4/15. So these two points do not interlace with $`x_1,x_2,x_3`$. The two polynomials have no common zero. This is a counterexample to Conjecture 2.5. ∎

## 2. The theorem

**Theorem.** Let n ≥ 2, 0 < t ≤ 4, β > −1, α > −1 and α ≥ −t/2. Let $`y_1<\dots<y_{n-1}`$ be the zeros of $`P_{n-1}^{\alpha+t,\beta}`$, and put $`y_0=-1`$ and $`y_n=1`$. Then $`P_{n+1}^{\alpha,\beta}`$ has a zero in each of the n open intervals $`(y_{i-1},y_i)`$.

**Step 1: the differential equation.** The function

```math
u(x)=(1-x)^{(a+1)/2}(1+x)^{(b+1)/2}P_N^{a,b}(x)
```

satisfies u″ + Qu = 0 in (−1, 1), with

```math
Q=\frac{1-a^2}{4(1-x)^2}+\frac{1-b^2}{4(1+x)^2}+\frac{N(N+a+b+1)+\frac12(a+1)(b+1)}{1-x^2}.
```

This is formula (4.24.1) in Szegő's *Orthogonal Polynomials*. It follows from the differential equation of the Jacobi polynomials.

Let $`u_1,Q_1`$ belong to (N, a, b) = (n + 1, α, β), and $`u_2,Q_2`$ to (n − 1, α + t, β).

**Step 2: the comparison.** We have

```math
Q_1-Q_2=\frac{t(2\alpha+t)}{4(1-x)^2}+\frac C{1-x^2},\qquad C=n(4-t)+2(\alpha+\beta+1)+\tfrac t2(1-\beta).
```

For the first term note that (α + t)² − α² = t(2α + t). For C we subtract the two numerators over 1 − x²:

- (n + 1)(n + α + β + 2) − (n − 1)(n + α + t + β) = 4n + 2(α + β + 1) − (n − 1)t,
- ½(α + 1)(β + 1) − ½(α + t + 1)(β + 1) = −½t(β + 1),

and the sum is C.

The first term of $`Q_1-Q_2`$ is not negative, since 2α + t ≥ 0. And C > 0:

- If t < 4, then C, as a function of β, has the slope 2 − t/2 > 0. At β = −1 its value is n(4 − t) + (2α + t) > 0. So C > 0 for β > −1.
- If t = 4, then C = 2(α + β + 1) + 2(1 − β) = 2α + 4 > 0.

So $`Q_1>Q_2`$ in (−1, 1).

**Step 3: the ends of the interval.** Let

```math
W=u_1u_2'-u_1'u_2 ,\qquad\text{so}\qquad W'=u_1u_2''-u_1''u_2=(Q_1-Q_2)\,u_1u_2 .
```

*Near −1.* Both $`u_1`$ and $`u_2`$ are $`(1+x)^{(\beta+1)/2}`$ times a smooth function, $`g_1`$ and $`g_2`$. So $`W=(1+x)^{\beta+1}(g_1g_2'-g_1'g_2)`$, and W → 0 for x → −1, since β + 1 > 0.

*Near 1.* Here $`u_1=(1-x)^{(\alpha+1)/2}h_1`$ and $`u_2=(1-x)^{(\alpha+t+1)/2}h_2`$ with smooth $`h_1,h_2`$. So

```math
W=(1-x)^{\alpha+1+t/2}\,(h_1h_2'-h_1'h_2)-\tfrac t2\,(1-x)^{\alpha+t/2}\,h_1h_2 .
```

The first term tends to 0. So if $`u_1`$ and $`u_2`$ are positive near 1, then the limes superior of W for x → 1 is at most 0.

**Step 4: a zero in every interval.** Let I be the interval $`(y_{i-1},y_i)`$, and suppose that $`u_1`$ has no zero in I. Also $`u_2`$ has none. We can change signs such that both are positive in I. Then W′ > 0 in I by Step 2, so W is strictly increasing.

- *At the left end* the limit of W is at least 0. For $`y_0=-1`$ this is Step 3. For i ≥ 2 we have $`u_2(y_{i-1})=0`$, so $`W(y_{i-1})=u_1u_2'\ge0`$, as $`u_1\ge0`$ and $`u_2'\ge0`$ there.
- *At the right end* the limes superior of W is at most 0. For $`y_n=1`$ this is Step 3. For i ≤ n − 1 we have $`W(y_i)=u_1u_2'\le0`$, as $`u_2'\le0`$ there.

A strictly increasing function cannot start at a value ≥ 0 and end at a value ≤ 0. So $`u_1`$ has a zero in I, and this is a zero of $`P_{n+1}^{\alpha,\beta}`$. ∎

## 3. Consequences

Let $`x_1<\dots<x_{n+1}`$ be the zeros of $`P_{n+1}^{\alpha,\beta}`$, under the conditions of the theorem. The n open gaps are $`(x_k,x_{k+1})`$.

1. $`x_1<y_1`$ and $`y_{n-1}<x_{n+1}`$, by the first and the last interval.
2. No gap contains two of the $`y_i`$, because between two of them there is a zero of $`P_{n+1}^{\alpha,\beta}`$.
3. **No common zero.** Then by 1 and 2 the n − 1 numbers $`y_i`$ lie in n − 1 different gaps, and exactly one gap is empty. A set of n points interlaces with $`x_1,\dots,x_{n+1}`$ exactly if each gap contains one of them. So a point z completes the interlacing if and only if z lies in the empty gap.
4. **Common zeros.** The n open intervals contain at least n of the n + 1 zeros, and none of these is a $`y_i`$. So there is at most one common zero. If there is one, each interval contains exactly one of the other n zeros. So these n zeros interlace with the $`y_i`$.

**Reflection.** $`P_N^{\alpha,\beta}(-x)=(-1)^NP_N^{\beta,\alpha}(x)`$. So all this also holds for $`P_{n-1}^{\alpha,\beta+t}`$ and $`P_{n+1}^{\alpha,\beta}`$ if β ≥ −t/2.

## 4. The range that is left

Let −1 < α < −t/2. Then t < 2. The first term of $`Q_1-Q_2`$ is now negative, and near x = 1 it is larger in size than the second one. So Step 2 fails there. Steps 1 and 3 remain true. For t = 1 the source proves the interlacing with the extra point also in this range, by another method. For the other t we have no proof and no counterexample.
