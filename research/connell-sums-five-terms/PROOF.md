# Proof

The [README](README.md) has the question, the credits and the checking status. Nothing here is checked in Lean and no human expert has reviewed it.

**Theorem.** Every positive integer is a sum of at most five Connell sums.

## 1. Notation

The Connell sequence is 1 | 2, 4 | 5, 7, 9 | 10, 12, 14, 16 | … Block k has k terms, starts at $`(k-1)^2+1`$ and has step 2, so it ends at $`k^2`$. Let S be the set of the partial sums together with 0. The number 0 does no harm, because "at most five" is claimed. Put

```math
E_k=\sum_{i=1}^{k}(i^3-i^2+i)=\frac{k^4}{4}+\frac{k^3}{6}+\frac{k^2}{4}+\frac{k}{3},
```

the sum of the first k blocks. We say that an element of S lies *in block k* if it is between $`E_{k-1}`$ and $`E_k`$. The elements of S in block q + 1 are

```math
E_q+jq^2+j^2,\qquad 0\le j\le q+1. \qquad(1)
```

For j = 0 and j = q + 1 this is $`E_q`$ and $`E_{q+1}`$.

The gaps between neighbours in block k are the terms $`(k-1)^2+1,\ (k-1)^2+3,\ \dots,\ k^2`$ of the sequence. So they are at most $`k^2`$, they grow by 2 from one to the next, and they are all odd for odd k and all even for even k.

## 2. Four terms from one block

**Lemma.** Let $`q\ge1`$ and let a, b be integers with

```math
0<b\le2q,\qquad b^2\le4a,\qquad 3a<b^2+2b+4,
```

and suppose that either

- (i) a and b are odd, or
- (ii) $`b\equiv2\pmod 4`$, a is even, and a is not divisible by 8.

Then $`4E_q+bq^2+a`$ is a sum of four elements of S.

*Proof (Cauchy's argument).* It is enough to find integers $`t_1,\dots,t_4`$ in [0, q + 1] with sum b and with sum of squares a. Then add (1) for these four values of j.

*Case (i).* Here $`4a-b^2\equiv3\pmod 8`$. By the theorem on three squares, $`4a-b^2=x^2+y^2+z^2`$, and x, y, z must be odd. Choose the sign of z so that b + x + y + z is divisible by 4. Put

```math
t=\tfrac14(b+x+y+z),\quad \tfrac14(b+x-y-z),\quad \tfrac14(b-x+y-z),\quad \tfrac14(b-x-y+z).
```

These are integers, because the first is one and the others differ from it by numbers like (y + z)/2.

*Case (ii).* Write b = 2c with c odd. Then $`a-c^2`$ is not negative, and it is 1, 3 or 5 modulo 8. So $`a-c^2=x^2+y^2+z^2`$, and x + y + z is odd. Take the same four formulas with 2c, 2x, 2y, 2z in place of b, x, y, z. They are (c + x + y + z)/2 and so on, and these are integers. Rename 2x, 2y, 2z as x, y, z. Again $`x^2+y^2+z^2=4a-b^2`$.

In both cases the sum of the four numbers is b, and the sum of their squares is $`\frac14(b^2+x^2+y^2+z^2)=a`$. By the inequality of Cauchy and Schwarz

```math
|x|+|y|+|z|\le\sqrt{3(4a-b^2)}<b+4,
```

because $`12a<4b^2+8b+16`$. So each t is larger than (b − (b + 4))/4 = −1, that is t ≥ 0. And each t is smaller than (2b + 4)/4 ≤ q + 1. ∎

## 3. All large numbers

Let

```math
N\ge N_0=4E_{3400}+3\cdot3400^3=133{,}777{,}726{,}231{,}200 .
```

Let q be the largest even number with $`4E_q+3q^3\le N`$. So q ≥ 3400. Put $`T=N-4E_q`$. Since $`E_{q+2}-E_q=2q^3+7q^2+11q+7`$, we have

```math
3q^3\le T<11q^3+46q^2+80q+52 .
```

For each of the eight numbers b = 2q − 8, …, 2q − 1 let $`J_b`$ be the interval of all y with

```math
\frac{b^2}{4}\le T-bq^2-y\le\frac{b^2+2b+3}{3}.
```

For an integer y in $`J_b`$ the number $`a=T-bq^2-y`$ satisfies the inequalities of the Lemma. **We look for one b and one element y of S in $`J_b`$ such that a also has the right residue.** Then $`N=y+(4E_q+bq^2+a)`$ is a sum of five elements of S.

**The intervals.** $`J_b`$ has length (b + 2)(b + 6)/12 ≥ (q − 3)(q − 1)/3. The eight intervals are disjoint: when b grows by 1 they move down by about $`q^2`$, and this is more than their length allows for an overlap, since $`q^2>(b^2+2b+9)/12`$. All of them together lie in a range shorter than $`8q^2`$. They lie above $`q^3-q^2`$ and below

```math
Y=9q^3+53q^2+88q+36 .
```

**Two size conditions.** They are shown at the end of this section.

- (A) A block k that reaches into this range has more than $`8q^2`$ as its length $`k^3-k^2+k`$.
- (B) For such a block, $`9k^2\le(q-3)(q-1)`$.

By (A) there is at most one block boundary in the range. It lies in at most one of the eight intervals. Of the others, at least four neighbouring ones are on the same side of it. So **there are four consecutive values of b whose intervals lie inside one block k.** Among them there is an odd b and a b with $`b\equiv2\pmod 4`$.

By (B) each of these intervals has length at least $`3k^2`$. The gaps of S in the block are at most $`k^2`$. So **each interval contains three consecutive elements of S.**

**k odd.** Take b odd. Two neighbours y in $`J_b`$ have different parity, because the gap is odd. So a is odd for one of them, and case (i) of the Lemma applies.

**k even.** All elements of S in the block have the same parity. As q is even, $`a=T-bq^2-y`$ has the same parity for all our b and y.

- If a is odd, take b odd. Case (i) applies.
- If a is even, take $`b\equiv2\pmod 4`$ and three consecutive elements $`y_1<y_2<y_3`$ in $`J_b`$. If the values of a for $`y_1`$ and $`y_2`$ are both divisible by 8, then so is $`y_2-y_1`$. Then $`y_3-y_2=y_2-y_1+2`$ is not, and the value of a for $`y_3`$ is not divisible by 8. So one of the three works, and case (ii) applies.

**Proof of (B).** Let k be a block that reaches into the range, so $`E_{k-1}<Y`$. For q ≥ 3400 we have $`Y\le9.02q^3`$. With $`E_{k-1}>(k-1)^4/4`$ this gives $`k<1+2.4511\,q^{3/4}\le2.4534\,q^{3/4}`$, so $`9k^2<54.18\,q^{3/2}`$. On the other side $`(q-3)(q-1)>q^2-4q\ge0.9988q^2\ge58.2\,q^{3/2}`$.

**Proof of (A).** Now $`E_k>q^3-q^2`$. As $`E_{600}=32{,}436{,}090{,}200`$ is smaller than $`3400^3-3400^2=39{,}292{,}440{,}000`$, we have k > 600, and then $`E_k\le0.251k^4`$. So $`k\ge1.41\,q^{3/4}`$, and the length of the block is at least $`0.99k^3>2.7\,q^{9/4}>8q^2`$. ∎

The program `check.py` also tests (A) and (B) exactly for all even q from 3400 to 60,000.

## 4. All other numbers, and four terms

**Computation.** Every positive integer up to B = 25,000,000 is a sum of at most three Connell sums, except for the twelve numbers

37, 49, 55, 61, 96, 113, 134, 171, 228, 318, 344, 599,

which need four.

**Corollary.** Let B ≥ 25,000,000 be any bound up to which this holds, and let k be an integer with $`k^2+600\le B`$. Then every positive integer up to $`E_k`$ is a sum of at most four Connell sums.

*Proof.* For N ≤ B this is clear. Let N > B and N ≤ $`E_k`$, and let y be the largest element of S with y ≤ N. Then N − y is smaller than a gap, so it is less than $`k^2`$. If it is not one of the twelve numbers, it is a sum of at most three, and we are done. If it is one of the twelve, take the element y′ of S before y instead. Then N − y′ is N − y plus a gap. It is at most $`599+k^2\le B`$. It is also larger than 599, because above 24,000,000 all gaps of S are larger than 9000 (block 99 and later). So N − y′ is not one of the twelve and is a sum of at most three. ∎

With B = 25,000,000 we can take k = 4999. This gives four terms for all numbers up to $`E_{4999}=156{,}145{,}864{,}580{,}000`$. This is larger than $`N_0`$. So **five terms are used only for N ≥ N₀, and the Theorem is proved.** ∎

With B = 16,000,000,000 we can take k = 126,491. This gives four terms up to $`E_{126491}=64{,}000{,}121{,}960{,}947{,}025{,}036`$, which is about $`6.4\cdot10^{19}`$.

## 5. Why the existence alone is a textbook fact

Take odd b ≤ q and odd a as in the Lemma. For each b there are about $`b^2/24`$ values of a, together about $`q^3/144`$ pairs. For large q they give different numbers $`4E_q+bq^2+a`$, all between $`4E_q`$ and $`4E_{q+1}`$, a range of length about $`4q^3`$. So the sums of four Connell sums have positive lower density. They contain 0 and 1. Schnirelmann's theorem then says that a fixed number of such sums is enough for every positive integer. This does not give a good value for that number.
