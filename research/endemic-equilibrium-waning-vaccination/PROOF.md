# Proof: exactly one endemic equilibrium above the threshold, none below

## 1. The statement

The model is (4.7) of M. El Khalifi and T. Britton (2023). There are k ≥ 1 classes with some immunity, with shares $`r_0,\dots,r_{k-1}`$ of the population, the fully susceptible share s and the infected share i. An equilibrium is a solution of the equations with all derivatives equal to zero:

```math
\begin{aligned}
0&=\mu-\beta s i+c_k r_{k-1}-\mu s-\eta_s s,\\
0&=\beta s i+\beta\sum_{j=1}^{k-1}\sigma_j r_j i-(\gamma+\mu)i,\\
0&=\eta_s s+\gamma i-(c_1+\mu)r_0+\sum_{j=1}^{k-1}\eta_j r_j,\\
0&=c_j r_{j-1}-\beta\sigma_j r_j i-(c_{j+1}+\mu)r_j-\eta_j r_j\qquad(1\le j\le k-1),
\end{aligned}\qquad(1)
```

with all shares ≥ 0 and total 1. (The paper writes $`c_k(j)`$ for our $`c_j`$.) It is called endemic if i > 0 and disease-free if i = 0.

**Assumptions.** β, γ, μ > 0, all waning rates $`c_1,\dots,c_k>0`$, all vaccination rates $`\eta_s,\eta_1,\dots,\eta_{k-1}\ge0`$, and

```math
0\le\sigma_1\le\sigma_2\le\dots\le\sigma_{k-1}\le1 .
```

In the paper $`\sigma_j=j/k`$. The class $`r_0`$ cannot be infected, and s has susceptibility 1.

**The threshold.** Let $`R_0=\beta/(\gamma+\mu)`$. There is exactly one disease-free equilibrium (Lemma 1 with λ = 0). We write it with a hat. The effective reproduction number is, as in (4.11) of the paper,

```math
R_\eta=R_0\Bigl(\hat s+\sum_{j=1}^{k-1}\sigma_j\hat r_j\Bigr).
```

**Theorem.** If $`R_\eta>1`$, there is exactly one endemic equilibrium, and all its shares are positive. If $`R_\eta\le1`$, there is none.

**Corollary.** Conjecture 4.3 of El Khalifi and Britton is true. (This is the case k > 2, $`\sigma_j=j/k`$.)

For $`\eta_s=\eta_1=\dots=\eta_{k-1}=0`$ the theorem is Proposition 4.1 of the paper, if $`\sigma_j=j/k`$. For k = 2 it is Proposition 4.2.

## 2. One equation for the force of infection

**Notation.** We count s as class number k: $`x_j=r_j`$ for j < k and $`x_k=s`$. We put $`\sigma_0=0`$, $`\sigma_k=1`$, $`\eta_0=0`$, $`\eta_k=\eta_s`$, $`c_{k+1}=0`$ and K = γ + μ. For λ ≥ 0 and j = 0, …, k let

```math
q_j=\mu+\eta_j+c_{j+1}+\lambda\sigma_j,\qquad D_j=\frac{c_1c_2\cdots c_j}{q_0q_1\cdots q_j},\qquad g=\frac\mu{q_k}=\frac{\mu}{\mu+\eta_s+\lambda},
```

```math
S=\sum_{j=0}^kD_j,\qquad A=\sum_{j=0}^k\sigma_jD_j,\qquad V=\sum_{j=0}^k\eta_jD_j,\qquad B=\frac AS .
```

All of these depend on λ. Every $`q_j`$ and every $`D_j`$ is positive, and 0 ≤ B ≤ 1. ($`D_j`$ is the mean time that one person who starts in class 0 spends in class j before the next infection, vaccination or death. This is only a picture. The proof does not use it.)

**Lemma 1.** Let λ ≥ 0. Replace βi by λ in (1), but keep the terms γi and (γ + μ)i. These equations, together with "total 1", have exactly one solution. Its shares are ≥ 0, and for λ > 0 they are positive. It has i = λF(λ)/K, and its mean susceptibility $`\sum_{j=0}^k\sigma_jx_j`$ is

```math
F(\lambda)=\frac{B+(1-B)\,g}{1+\lambda B/K}.\qquad(2)
```

*Proof.* Suppose that we have a solution. Let $`u=q_0x_0`$, so that $`x_0=uD_0`$. The equations of the classes 1, …, k are

```math
q_jx_j=c_jx_{j-1}\quad(1\le j<k),\qquad q_kx_k=c_kx_{k-1}+\mu .
```

As $`q_jD_j=c_jD_{j-1}`$, they give one after the other

```math
x_j=uD_j\quad(j<k),\qquad x_k=uD_k+g.\qquad(3)
```

Let F be the mean susceptibility. By (3), F = uA + g = B·uS + g. The equation for i is λF = Ki. The total is uS + g + i = 1. Therefore

```math
uS=1-g-\frac{\lambda F}K,\qquad F=B\Bigl(1-g-\frac{\lambda F}K\Bigr)+g .\qquad(4)
```

The second equation, solved for F, is (2). So F, i, u and all shares are determined.

Conversely, define F by (2), then i = λF/K, then u by the first equation of (4), and then the $`x_j`$ by (3). Then all equations hold, except perhaps the one for $`r_0`$, and the total is 1. The sum of the right sides of all equations is μ(1 − total) = 0. So the equation for $`r_0`$ holds too.

It remains to see the signs. From (4) and (2),

```math
uS=\frac{1-g\,(1+\lambda/K)}{1+\lambda B/K},
```

and g(1 + λ/K) ≤ 1 is the same as μλ/K ≤ $`\eta_s`$ + λ. This is true, because μ < K. For λ > 0 it holds strictly, so u > 0. As g > 0 and F > 0, all shares are ≥ 0, and for λ > 0 they are positive. ∎

**Consequence.** *The endemic equilibria correspond one to one to the numbers λ > 0 with*

```math
F(\lambda)=\frac1{R_0}.\qquad(5)
```

Indeed, let an endemic equilibrium be given and put λ = βi > 0. By Lemma 1 it is the solution that belongs to λ, and λF(λ) = Ki. Hence F(λ) = K/β. Conversely let (5) hold for some λ > 0. The solution of Lemma 1 has i = λF(λ)/K = λ/β, so βi = λ, and it is an endemic equilibrium.

For λ = 0 Lemma 1 gives i = 0 and the disease-free equilibrium. So

```math
R_\eta=R_0F(0).\qquad(6)
```

## 3. F strictly decreases

**Fact 1. λB(λ) strictly increases.** We have $`(q_j-c_{j+1})D_j=c_jD_{j-1}-c_{j+1}D_j`$ for j ≥ 1, and $`(q_0-c_1)D_0=1-c_1D_0`$. The sum over j = 0, …, k telescopes, and $`c_{k+1}=0`$. As $`q_j-c_{j+1}=\mu+\eta_j+\lambda\sigma_j`$, this says

```math
\mu S+V+\lambda A=1,\qquad\text{so}\qquad\lambda B=\frac{1-V}S-\mu .
```

If λ increases, no $`q_j`$ decreases, so no $`D_j`$ increases. And $`q_k`$ strictly increases, because $`\sigma_k=1`$, so $`D_k`$ strictly decreases. Hence S strictly decreases and V does not increase. As 1 − V = μS + λA > 0, the quotient (1 − V)/S strictly increases.

**Fact 2. B(λ) does not increase.** Let 0 ≤ λ < λ′ and write $`D_j'`$, S′, A′, B′ for the values at λ′. The quotient

```math
\rho_j=\frac{D_j'}{D_j}=\prod_{l=0}^j\frac{q_l(\lambda)}{q_l(\lambda')}
```

does not increase with j, since each factor is at most 1. The numbers $`\sigma_j`$ do not decrease with j. So $`(\sigma_i-\sigma_j)(\rho_i-\rho_j)\le0`$ for all i and j, and

```math
0\ \ge\ \sum_{i=0}^k\sum_{j=0}^kD_iD_j(\sigma_i-\sigma_j)(\rho_i-\rho_j)=2\,(A'S-AS') .
```

(This is Chebyshev's sum inequality with weights.) Hence B′ ≤ B.

**Fact 3.** g = μ/(μ + $`\eta_s`$ + λ) decreases. The expression B + (1 − B)g does not decrease if B grows, because g ≤ 1, and it does not decrease if g grows, because B ≤ 1.

**Conclusion.** By Facts 2 and 3 the numerator in (2) does not increase with λ, and it is positive because g > 0. By Fact 1 the denominator strictly increases. **So F strictly decreases on λ ≥ 0.**

## 4. Proof of the theorem

F is continuous on λ ≥ 0, since it is made of finitely many fractions with positive denominators. By Lemma 1, λF(λ) = Ki ≤ K, so F(λ) → 0 for λ → ∞. And F strictly decreases from F(0). So equation (5) has exactly one solution λ > 0 if F(0) > 1/$`R_0`$, and none if F(0) ≤ 1/$`R_0`$. By (6) the first case is $`R_\eta>1`$, and the second one is $`R_\eta\le1`$. The shares are positive by Lemma 1. ∎

**The printed formulas.** In the paper $`\hat s`$ and $`\hat r_j`$ are given by the explicit formulas (4.8) to (4.10). The Lean file proves (4.8) and (4.9) for the disease-free equilibrium ((4.10) only says that the total is 1), and it defines $`R_\eta`$ by them.

## 5. The example

Let k = 3, $`\sigma_j=j/3`$, μ = 1, γ = 9, $`(c_1,c_2,c_3)=(6,4,1)`$, $`(\eta_1,\eta_2,\eta_s)=(3,4,1)`$. At λ = 3 the rates are $`(q_0,q_1,q_2,q_3)=(7,9,8,5)`$, so

```math
(D_0,D_1,D_2,D_3)=\Bigl(\frac17,\frac2{21},\frac1{21},\frac1{105}\Bigr),\quad S=\frac{31}{105},\quad A=\frac{23}{315},\quad B=\frac{23}{93},\quad g=\frac15 .
```

Then (2) gives F(3) = (37/93)/(1 + 23/310) = 10/27. So λ = 3 belongs to $`R_0=27/10`$, that is, to β = 27. The shares are i = 3F/10 = 1/9 and $`(r_0,r_1,r_2,s)=(3,2,1,2)/9`$. For λ = 0 one gets $`(\hat r_0,\hat r_1,\hat r_2,\hat s)=(4,3,2,11)/20`$ and F(0) = 1/20 + 1/15 + 11/20 = 2/3.

## 6. The order of the susceptibilities matters

Fact 2 needs susceptibilities that do not decrease along the chain. Without this there can be more equilibria. Take k = 3, no vaccination, μ = 1, γ = 999, $`(c_1,c_2,c_3)=(1000,10,1)`$ and $`(\sigma_1,\sigma_2)=(1,1/20)`$. After the full immunity of $`r_0`$ a person is first fully susceptible, then almost immune, then fully susceptible again. For $`R_0=5/2`$ there are exactly three endemic equilibria:

| λ | infected share |
|---:|---:|
| 6.2668… | 0.25 % |
| 86.8975… | 3.48 % |
| 606.5856… | 24.26 % |

This is a computer result with exact arithmetic (Sturm's theorem, in [check.py](check.py)). The example is not a case of the paper.

## 7. A remark on the printed proof of Proposition 4.1

The proposition is right. One word in its proof needs a small change. The supplement of the paper derives, for the model without vaccination, the equation

```math
i=\frac{1-1/R_0}{1+\phi(i)},\qquad\phi(i)=\frac\gamma{c_1+\mu}\Bigl(1+\sum_{j=1}^{k-1}\Bigl(1-\frac jk\Bigr)\prod_{l=1}^j\frac{c_l}{\beta\frac lki+c_{l+1}+\mu}\Bigr),
```

and says that the right side is "an increasing concave down function". Uniqueness is deduced from this. The right side does increase, but for some rates it is not concave. Take k = 3, μ = 1, γ = 1000, $`(c_1,c_2,c_3)=(1000,1,5)`$. For βi = 0, 3, 6 the values of 1/(1 + φ) are

```math
\frac{9009}{3268009},\qquad\frac{819}{194819},\qquad\frac{91}{16091}.
```

The outer two add up to 0.0084120…, and twice the middle one is 0.0084078…. For a concave function the first number could not be the larger one.

**The repair.** It is enough that i(1 + φ(i)) strictly increases, because the equation says i(1 + φ(i)) = 1 − 1/$`R_0`$. With λ = βi, V = 0 and Fact 1 we have

```math
i\,\phi(i)=\frac\gamma\beta\,\lambda(S-A)=\frac\gamma\beta\bigl((\lambda+\mu)S-1\bigr),\qquad\frac1{(\lambda+\mu)S}=\frac{\mu+\lambda B}{\lambda+\mu}=1-(1-B)\frac\lambda{\lambda+\mu}.
```

By Fact 2 the last expression does not increase with λ. So iφ(i) does not decrease, and i(1 + φ(i)) strictly increases. ∎
