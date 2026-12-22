# Open questions

Nothing on this page is proved.

## Three distances at every order from 17 on

**Conjecture.** For every integer $`n\ge17`$ there is one circle of order $`n`$ that is balanced at distances 1, 2 and 3.

**Evidence.** It holds for the orders 17 to 33, for every odd multiple of 243, for 17,443, 17,532, 17,540 and 17,550, and for every order from 1,700,000 on ([proof](three-distances-explicit.md)). Lemma 3 of that proof also gives many smaller orders, among them all from 1,168,537 to 1,560,650. In total 1,131,507 of the 1,699,966 orders from 34 to 1,699,999 are settled by Lemma 3 or are odd multiples of 243. Apart from the single circles built by computer, the others are open. We do not claim that 17 is the smallest order. Orders 6, 7 and 8 are excluded by exhaustive computer search. Orders 9 to 16 are not settled.

The missing range is finite. The order 1,697,375 is the largest one that the tests in the present proof miss. That is a limit of these tests, not evidence that a circle does not exist.

## A developed row at every order from 17 on

**Conjecture (stronger, from our [earlier page](../three-distance-circular-designs/CONJECTURES.md)).** For every $`n\ge17`$ there is a circle of order $`n`$ balanced at three distances that comes from one developed row, as in Proposition 1 of Aldred, Bailey, McKay and Wanless.

**Evidence.** It holds for all 17 orders from 17 to 33. The theorems on this page give no further evidence, because joining circles does not keep the form of a developed row.

## The smallest bound for each number of distances

Let $`N^*(k)`$ be the least number, at least 2, such that every order $`n\ge N^*(k)`$ has a circle balanced at distances $`1,\ldots,k`$. Theorem 1 says that it is finite.

* $`N^*(1)=2`$ and $`N^*(2)=6`$. The second is due to Aldred, Bailey, McKay and Wanless.
* $`9\le N^*(3)\le1\,700\,000`$.
* For $`k\ge4`$ we have no explicit upper bound. How fast does $`N^*(k)`$ grow? We have no data and make no guess.
* Theorem 3 gives explicit orders for every $`k`$. Is there an explicit bound of similar size, about $`3^{200(k+1)^2}`$, for all orders?
