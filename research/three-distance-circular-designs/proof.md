# Joining circles balanced at three distances

## Theorem

For every $`17\le n\le33`$, and for **every odd multiple of 243**, there is a single circular word of length $`n(n-1)`$ over $`n`$ letters in which each ordered pair of distinct letters occurs once at each forward distance 1, 2 and 3. Order 17 is due to Aldred, Bailey, McKay and Wanless. Order 18 also follows from public tables of Tufte and of Davarashvili (see PRIOR_WORK.md).

Call such a word ordinary. Call a circle of length $`n^2`$ with the same property for *all* ordered pairs, including equal ones, strong. These terms throughout this proof require all three distances. Counting positions shows that no additional pairs are possible. The infinite construction produces both types and keeps a common run of 15 letters. It uses the strong circle to supply pairs whose first coordinates agree.

### Short certificates

In `rows.txt` a line gives $`n`$ and $`m=n-1`$ residues $`c_0,\ldots,c_{m-1}`$. Read the rows
```math
(m,\ c_0+j,\ldots,c_{m-1}+j),\qquad j=0,\ldots,m-1
```
in order, reducing only the entries after the initial symbol modulo $`m`$. Close the final row onto the first. This development is from [Aldred, Bailey, McKay and Wanless, Proposition 1](https://users.cecs.anu.edu.au/~bdm/papers/CircularDesigns.pdf#page=5). The row at 17 comes from their §5 example, and those at 18–33 were found by computer search.

Here and below finite verifications form part of the proof. The following pseudocode specifies the entire check on a word $`s`$ of the given length $`L`$. It passes for every line and, with loops, for the explicit 27-letter strong circle in `strong.txt`.

```
for d in [1,2,3]:
    set all entries of an n by n matrix C to zero
    for i in 0,...,L-1:
        require s[i] and s[(i+d) mod L] in 0,...,n-1
        increment C[s[i],s[(i+d) mod L]]
    for all a,b require C[a,b] = indicator(loops or a != b)
```

See `check.py`, `auxiliary.py` and the Lean proofs. In particular, all joins between rows are included. Search restrictions are unnecessary for verification.

Call an ordinary and strong pair *matched* if after rotations and renaming within each alphabet their first 15 letters agree. The two circles at 27 are matched. Starting at zero-based positions 675 in the ordinary and 82 in the strong, the first-occurrence indices within the windows are
```math
0,1,2,3,4,5,6,7,8,9,10,11,12,4,14 .
```
Thus the bijection of letters used in the windows extends to a permutation. Later matches only need equality of windows.

### Two finite permutations

Use $`q=9`$ or $`27`$. Write $`F=\mathbb F_3[T]/(f)`$, with $`f=T^2+1`$ or $`T^3-T-1`$, respectively. Neither polynomial has a root in $`\mathbb F_3`$, which suffices in these degrees. Encode field elements by ternary digits with constant term least significant. Encode $`k=(u,v)\in K=F^2`$ by $`u+qv`$ using the integer codes. Put $`H_s(k)=u+sv`$.

For each $`q`$, the list in `nine.txt` or `join.txt`, respectively, gives the images of $`0,\ldots,q^2-1`$ under $`P`$. We use exactly the following facts.

1. $`P`$ is one cycle on $`K`$.
2. For $`0\le r\le l\le2`$, $`k\mapsto(H_l(k),H_r(Pk))`$ is bijective.
3. With $`a=P0`$ and $`d=Pa`$, the codes of $`(a,d,-a)`$ are $`(32,70,61)`$ and $`(416,472,586)`$, respectively. In particular $`-a`$ comes strictly after $`d`$ in the traversal starting at zero.

For a reproducible check, verify the sorted images, walk from zero until first return and require period $`q^2`$. For each of the six choices in (2), mark all $`q^2`$ outputs and check that all are different. Here $`H_s`$ is just digitwise addition of $`s`$ times the second coordinate to the first modulo 3. Negate the digits of $`a`$ separately for (3). These tests are in `auxiliary.py`.

## Multiplication lemma

Suppose there is a matched pair of order $`n\ge27`$. For either value of $`q`$ and any positive $`b`$ coprime to 6, there is a matched pair of order $`nqb`$.

**States and high letters.** Use $`R=\mathbb Z/b\mathbb Z`$, including the one-element case. A state is $`z=(k,x,y)\in K\times R^2`$. Above each low letter of a base circle place a high letter in $`F\times R`$ using
```math
h_{s,t}(z)=(H_s(k),x+ty).
```
The $`qb`$ states with $`v=y=0`$ are called diagonal. On them the high letter is independent of slopes and takes each value once. At any two positions with distinct field slopes and ring slopes differing by a unit, the two high letters together determine the state bijectively by subtraction. Thus on the remaining states they give exactly all unequal high pairs. The assertion for $`b=1`$ simply omits the ring coordinates.

**Routing.** Split the common window into five consecutive triples numbered 0 through 4. Use one state throughout each triple. Between triples change the state by the following four permutations in the indicated order, using the current variables in each line.
   
| Cut | Operation |
|---|---|
| A, after 0 | Negate $`y`$ if $`k\in\{a,d\}`$. |
| B, after 1 | Negate $`k`$ if $`x=0`$. |
| C, after 2 | Add one to $`y`$ if $`k=a`$, and add one to $`x`$ if $`k=0`$. |
| D, after 3 | Negate $`k`$ if $`x=0`$, then apply $`P`$ to $`k`$. |

Each conditional operation leaves its controlling data unchanged. After triple 4 use the same state through the rest of the circle and into triple 0 of the next traversal.

**One cycle.** Viewed just before A on successive traversals, $`k`$ advances by $`P`$. The two conditional negations cancel since $`x`$ can change only at $`k=0`$, where negation does nothing. Take one round of $`q^2`$ traversals beginning at $`k=a`$ and ending with the traversal at zero. The counter $`x`$ stays fixed until that last traversal, where it increases by one. There are two sign changes of $`y`$, at $`a`$ and $`d`$ before B. For nonzero $`x`$ the increment of $`y`$ occurs at $`a`$ after the first sign change, so the net change is $`-1`$. For zero $`x`$ it occurs at $`-a`$ after both changes, giving $`+1`$. Hence after $`b`$ rounds $`x`$ returns and $`y`$ has increased by $`2-b`$, a generator modulo odd $`b`$. The first return therefore takes $`q^2b^2`$ traversals, including when $`b=1`$. This exhausts the states. At any one triple the entering states also run through the entire set since the cuts are permutations.

**Slopes.** Within the window use these triples, in position order.

| Triple | Field | Ring |
|---|---|---|
| 0 | $`T,0,1`$ | $`-1,1,0`$ |
| 1 | $`2,T,0`$ | $`2,-2,1`$ |
| 2 | $`1,2,T`$ | $`0,2,-2`$ |
| 3 | $`0,1,2`$ | $`1,0,2`$ |
| 4 | $`0,1,2`$ | $`-1,1,0`$ |

Every pair at distance at most three in the window gives a bijection on high pairs as the starting state varies. For positions in one triple this follows by subtraction. Across any cut the left and right indices $`l,r`$ within their triples satisfy $`0\le r\le l\le2`$, since the distance is $`3+r-l`$. No pair crosses two cuts.

* At A and C recover $`k`$ first. The field slopes up through triple 3 cycle through four distinct values. At C the translations are now known. At A the effective right ring slope may have either sign. The first right slope is then $`\pm2`$ against $`-1,1,0`$, the second $`\pm2`$ against $`1,0`$, the third $`\pm1`$ against 0. All differences are units.
* At B and D recover $`x,y`$ first. Across B, C and D all relevant ring differences are nonzero integers of absolute value at most four before reduction, hence units. At B a known overall sign on the right field output can be removed. At D use finite property (2), substituting $`-k`$ for $`k`$ when the negation is active and negating the left output accordingly.

In each recovery the two outputs determine a unique state, sufficient by equal cardinalities.

**Completing the slopes.** For a low circle of length $`L`$, fill the positions between triple 4 and the next triple 0, keeping each slope different from the preceding three within this uncut portion. In the field, starting just after triple 4, append blocks
```math
(T,0,1,2)\quad\text{or}\quad(T,-T,0,1,2)
```
of total length $`L-15`$. Continue with triple 0. In the ring, append blocks
```math
(2,-1,1,0)\quad\text{or}\quad(2,-2,-1,1,0)
```
of total length $`L-12`$, counting their last three positions as the next triple 0. These lengths are possible because 12 through 15 are sums of fours and fives, and one can then add fours. Each block repeats the preceding terminal triple after one or two fresh symbols. This proves the required separation even across block boundaries. The intervening slopes may depend on which low circle is being followed.

**Two output circles.** In both constructions traverse the shared window with the routing above. For the strong output always complete the traversal using the strong low circle. For the ordinary output use the ordinary low circle on diagonal states at triple 4 and the strong low circle on the other states there. This decision affects only the portion beyond the common window. Form the output letters by pairing each low letter with its high letter. The state cycle already proved makes each output one circle. The lengths are $`(nqb)^2`$ and
```math
qb\,n(n-1)+((qb)^2-qb)n^2=nqb(nqb-1).
```

Fix a lag. For the strong output every low pair occurs at a unique slot of the base circle. In that slot the high pairs run through all possibilities by the cut or uncut bijection. For the ordinary output, any slot crossing a cut gives a common off-diagonal low pair. Its unique occurrence in each base is there, and the cut bijection gives all high pairs. Every other unequal low pair has one uncut slot in each base, possibly in different places. On the ordinary base its slot gives the equal high pairs, and on the strong base its slot gives all unequal high pairs. Equal low pairs occur only on the strong base in uncut slots, giving exactly the unequal high pairs. To see the state indexing here explicitly, partition the uncut slots into those within triples 1, 2 or 3 and those along the path from triple 4 through the next triple 0, including both endpoint triples. Within triples 1, 2 or 3 the low pair is necessarily unequal and all states occur. Along the path use the state at triple 4, unchanged through the next triple 0. This also handles wraparound. The count proves the claim at each lag separately.

Finally choose any nondiagonal state at triple 4. Both outputs contain the identical long path in the strong low circle for this state, with identical slopes. Its interior has at least 15 letters. Rotate to match there. This proves the lemma.

## Orders obtained

Write an odd multiple of 243 as $`3^{5+j}b`$, with $`j\ge0`$ and $`\gcd(b,6)=1`$. Start at 27. For even $`j`$ first multiply by $`9b`$, for odd $`j`$ by $`27b`$. Apply the lemma another $`\lfloor j/2\rfloor`$ times with multiplier 9. This proves the theorem. The infinite family alone has natural density $`1/486`$, being one residue class modulo 486.
