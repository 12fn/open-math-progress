# Proof of the digit pattern

The [README](README.md) has the credits and the checking status. Everything here is by hand. The original proof was checked by one AI referee. The present arrangement was made after that check: the prefix formula of Proposition 1, and a step that also covers the first case without an exception. It leads to the same words. A second AI referee checked the present arrangement and supplied the paragraph on Pisot bases in Section 6.

## 1. Setting

Let $`a\ge2`$ be an integer and $`b=a-1`$. Define

```math
U_0=1,\quad U_1=a+1,\quad U_2=a(a+2),\quad U_3=aU_2+bU_1+1,
```

```math
U_n=aU_{n-1}+bU_{n-2}+aU_{n-4}\qquad(n\ge4).\qquad\text{(1)}
```

For $`a=3`$ these are the numbers 1, 4, 15, 54, 195, … of equation (4), p. 8, in Massuir, Peltomäki and Rigo ([authors' manuscript](https://orbi.uliege.be/bitstream/2268/234073/1/parry-automatic-FINAL.pdf#page=8)). Two facts are used below.

**Growth.** $`U_j>aU_{j-1}`$ for all $`j\ge1`$. Indeed $`U_1=aU_0+1`$ and $`U_2=aU_1+a`$, and in the formulas for $`U_3`$ and for $`n\ge4`$ something positive is added to $`aU_{n-1}`$.

**Divisibility.** $`U_n\equiv0\pmod a`$ exactly for $`n\ge2`$. We have $`U_0=1`$ and $`U_1\equiv1`$. Next, $`U_2\equiv0`$, and $`bU_1+1=(a-1)(a+1)+1=a^2`$ gives $`U_3\equiv0`$. For $`n\ge4`$ the recurrence gives $`U_n\equiv bU_{n-2}\equiv0`$.

**These are Parry systems.** Let $`\beta>1`$ be the number for which 1 has the expansion $`d_\beta(1)=ab0a`$ in base β. It exists by Parry's criterion: the shifted words $`b0a`$, $`0a`$ and $`a`$, followed by zeros, are all lexicographically smaller than $`ab0a`$, because $`b<a`$ and $`b\ge1`$. Then $`d^*_\beta(1)=(ab0b)^\omega`$. Write its letters as $`t_1t_2\cdots`$. The system that belongs to β (Definition 2.3 in the source) is $`U_n=t_1U_{n-1}+\dots+t_nU_0+1`$. This gives $`1,\ a+1,\ a(a+1)+b+1=a(a+2),\ aU_2+bU_1+1`$. For $`n\ge4`$ the terms from $`t_5`$ on, together with the final 1, add up to $`U_{n-4}`$. With $`t_4=b`$ this gives $`aU_{n-1}+bU_{n-2}+(b+1)U_{n-4}`$, which is (1). So U is the canonical system of the Parry number β, and its set of greedy representations is a regular language.

A digit word is read with the units on the right: $`[w_{\ell-1}\cdots w_0]=\sum w_iU_i`$. The letters a and b stand for single digits, also if they exceed 9.

## 2. The value

**Proposition 1.** For $`n\ge2`$,

```math
\frac{U_n}a=1+\bigl[\text{first }n\text{ letters of }10\,(bb1b)(bb1b)\cdots\bigr].
```

*Proof.* For $`m\ge0`$ put $`D_m=U_{m+2}/a-U_{m+1}`$, and let $`v_m`$ be the value of the first m letters of $`(bb1b)(bb1b)\cdots`$. The word in the proposition has the digit 1 at place $`n-1`$, the digit 0 at place $`n-2`$, and then the first $`n-2`$ letters of $`(bb1b)\cdots`$. So we have to show $`D_m=1+v_m`$ for all $`m\ge0`$.

*Step.* Let $`m\ge0`$. Take (1) for $`n=m+6`$ and add b times (1) for $`n=m+4`$. The term $`bU_{m+4}`$ is on both sides, and what is left is

```math
U_{m+6}-aU_{m+5}=ab\,U_{m+3}+(a+b^2)\,U_{m+2}+ab\,U_m .
```

Here $`a+b^2=ab+1`$. Subtract $`U_{m+2}-aU_{m+1}`$ and divide by a:

```math
D_{m+4}-D_m=b\,U_{m+3}+b\,U_{m+2}+U_{m+1}+b\,U_m .\qquad\text{(2)}
```

The right side is the value of the digits b, b, 1, b at the places m + 3, …, m. The first m + 4 letters of $`(bb1b)(bb1b)\cdots`$ are these four, followed by its first m letters. Hence $`v_{m+4}-v_m`$ is the same number.

*Start.* It remains to check $`D_m=1+v_m`$ for m = 0, 1, 2, 3, where $`1+v_m`$ is 1, $`1+b`$, $`1+bU_1+b`$ and $`1+bU_2+bU_1+1`$.

- $`D_0=(a+2)-(a+1)=1`$.
- $`D_1=(bU_1+1)/a=a^2/a=a=1+b`$.
- $`D_2=(bU_2+aU_0)/a=b(a+2)+1=bU_1+b+1`$.
- $`D_3=(bU_3+aU_1)/a=b\,U_3/a+U_1`$. By $`D_1=a`$ we have $`U_3/a=U_2+a`$. So $`D_3=bU_2+ab+a+1=bU_2+a^2+1`$, and $`bU_1+2=a^2-1+2=a^2+1`$. ∎

**The words.** Adding 1 to the last letter gives a word $`w_n`$ with value $`U_n/a`$: for n = 2 it is 11, and for $`n=3+4q+r`$ with $`0\le r<4`$ it is

```math
w_n=10\,(bb1b)^q\,E_r,\qquad E_0=a,\quad E_1=ba,\quad E_2=bb2,\quad E_3=bb1a .
```

The digits 1 and 2 are meant literally. For a = 3 and b = 2 these are the words of the source.

## 3. The digits are the greedy ones

A word $`w_{\ell-1}\cdots w_0`$ with first letter not 0 is the greedy representation of its value exactly when $`[w_{j-1}\cdots w_0]<U_j`$ for $`1\le j\le\ell`$ (Section 2.1 of the source).

For $`w_n`$ the last digit is at most a, since $`2\le a`$, and $`a<U_1`$. All other digits are at most $`b=a-1`$. Suppose that the last j letters have a value below $`U_j`$. Then the last j + 1 letters have a value below

```math
(a-1)U_j+U_j=aU_j<U_{j+1}.
```

By induction every condition holds. So $`w_n`$ is the greedy representation of $`U_n/a`$, and

```math
\mathrm{rep}_U\{U_n/a : a\mid U_n\}=\{11\}\ \cup\ 10\,(bb1b)^*\{a,\ ba,\ bb2,\ bb1a\}.\qquad\text{(3)}
```

There is exactly one word of each length $`n\ge2`$ on both sides, so both inclusions hold. For a = 3 this is the conjecture of the authors.

## 4. Automaticity

Let $`x[j]=1`$ if j is one of the $`U_n`$, and 0 otherwise. Let $`z[k]=x[ak]`$.

By divisibility, $`z[k]=1`$ exactly when $`k=U_n/a`$ for some $`n\ge2`$. The representations of these k form the regular language (3). The k with $`z[k]=0`$ are represented by the other words of the numeration language. That language is regular because U is a Parry system, so this set of words is regular too. Thus both letters occur at U-recognizable sets of positions, and z is U-automatic by Theorem 2.9 of the source. The same holds for x itself: the numbers $`U_n`$ have the representations 1, 10, 100, …, which form a regular language. For a = 3 the [table in the README](README.md#the-result) is a machine that computes z directly. Leading zeros leave it in its first state, as Definition 2.8 of the source requires.

**Other starting points.** Let $`1\le c<a`$. Since only $`U_0`$ and $`U_1`$ are not divisible by a, and both leave the remainder 1, the word $`x[ak+c]`$ is 0 everywhere if $`c\ge2`$. For c = 1 it is 1 only at k = 0 and k = 1. A finite set is always recognizable.

## 5. How much was already in the source

On p. 11 of the manuscript the authors state, for a = 3, that $`d_\beta(1/3)=10(2212)^\omega`$. **This already contains the recurrence (2).** Summing the periodic part gives

```math
(\beta^4-1)\Bigl(\frac{\beta^2}3-\beta\Bigr)=2\beta^3+2\beta^2+\beta+2 .
```

The polynomial $`P(X)=X^4-3X^3-2X^2-3`$ of the recurrence is the minimal polynomial of β, as the source says on p. 8. (It is irreducible because modulo 2 it is $`X^4+X^3+1`$.) So P divides the difference of the two sides, read as polynomials in X. In fact three times that difference is $`(X^2+2)P(X)`$. The recurrence says that P, with X read as the shift $`U_m\mapsto U_{m+1}`$, sends the sequence U to zero. Hence the same identity holds for U:

```math
\Bigl(\frac{U_{m+6}}3-U_{m+5}\Bigr)-\Bigl(\frac{U_{m+2}}3-U_{m+1}\Bigr)=2U_{m+3}+2U_{m+2}+U_{m+1}+2U_m\qquad(m\ge0),
```

which is (2). What has to be added is only the start and Section 3.

For general a the same computation gives $`(X^2+b)(X^4-aX^3-bX^2-a)`$. That is exactly the combination used in the step of Section 2. Reading it at β shows $`1/a=[0.10(bb1b)^\omega]`$ in base β. This is the greedy expansion, since every shifted word starts with a digit below a and is therefore smaller than $`d^*_\beta(1)`$.

## 6. Scope

The argument uses the special step a. It does not decide other steps. For step 2 in the case a = 3 the answer is negative (Theorem 4.5 of the source). The version with the parameter is an algebraic observation, and we attach no further claim to it.

**For which a is the base a Pisot number? Only for a = 2.** The polynomial $`P(X)=X^4-aX^3-bX^2-a`$ has exactly one positive root β and exactly one negative root γ, by Descartes' rule of signs. The other two roots are not real.

- *a ≥ 3.* Here $`P(-1)=2-a<0`$, so $`\gamma<-1`$. P has no integer root r: otherwise $`r^2(r^2+1)=a(r^3+r^2+1)`$. But $`r^3+r^2+1`$ is coprime to $`r^2`$ and to $`r^2+1`$, so it would be 1 or −1. That leaves r = 0 and r = −1, and neither is a root. So P is irreducible, or it is a product of two quadratic factors, and then the two roots that are not real belong to the same factor. In both cases γ is a conjugate of β, and β is not a Pisot number.
- *a = 2.* Here $`P(X)=(X+1)(X^3-3X^2+2X-2)`$. The second factor has no integer root, so it is irreducible. Its roots are $`\beta\approx2.5214`$ and two others with absolute value $`\sqrt{2/\beta}<1`$. So β is a Pisot number and U is a Pisot numeration system (Definition 2.7 of the source). For these the source recalls on pp. 10–11 that keeping every t-th letter preserves automaticity. So for a = 2 only the digit formula is added here.
