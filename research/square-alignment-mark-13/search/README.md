# Finding the mark

The proof check takes the grid as input. To independently regenerate it in the successful subtree, run

```sh
bash search/replay.sh
```

The script compiles [find.cpp](find.cpp) with C++20 and uses [the strip certificate](../certificates/strips). It does not read the grid until the final byte comparison. Job 263 was identified after finding the grid. This replay examined 6,570,756,933 recursive nodes and 4,757,069 complete grids passing the weighted filter before returning the witness, including the witness itself. See [replay.log](replay.log).

The original multi-worker search screened short shifts, printed this survivor and crashed during shutdown. It called process exit while other workers could still be reading the tables. The supplied version searches serially, checks all nonzero shifts in the box and returns normally when successful. It can also search from the beginning by omitting the job index. This takes considerably longer.

## How a weighted upper bound helps find a mark

The [base mixture](../base/certificates/13.mix) precludes settling the gap by bounding one fixed weighted mean below 58 for every grid. It still makes sense to look at the exceptional grids whose mean reaches 58. The witness has weighted mean 58.0095 for the weights in [the proof](../proof.md).

Use the decomposition and notation of that proof. For a partial assignment \(A\), let \(M_s(A)\) be the best strip score among its completions. Maintain

\[
 R(A)=4840862500+\sum_s M_s(A)-58W.
\]

The search walks the cells in increasing order of \((r+c,r)\), advancing a prefix of every strip through the new pixel. For bit \(e\) it deducts \(M_s(A)-M_s(Ae)\) for the affected strips. These losses telescope. An assignment with negative budget has no completion of sufficient mean. At a leaf the budget equals \(F-58W\), so individual direction tests are still needed.

Compute each strip table backwards, charging each term when the last pixel in it is assigned. Keep recent bits in slots, four per column for the column strips, five per row for row strips except four in row 12. For every term the code checks that no intervening write overwrites the earlier pixel. For state \(k\), let \(u(k)\) be the charge at the current pixel for bit zero. It changes sign for bit one. If \(f\) is the maximum remaining charge after this pixel and \(k_e\) the updated slots, the two possible scores are \(a=u(k)+f(k_0)\), \(b=-u(k)+f(k_1)\). Store the losses \(\max(a,b)-a\) and \(\max(a,b)-b\). They occupy the two halves of a 64-bit word. Each is below \(2^{28}\), so adding up to six costs for each bit cannot cause a carry between halves.

To exploit square symmetries, prefer an orientation minimizing the five-bit word on \((i,i+1)\) for \(i=1,\ldots,5\). Break ties by the first 28 pixels in traversal order. At depths 33, 78 and 103 compare to images whose relevant bits are available, discarding only strictly worse keys or prefixes. No equality of pixels under any symmetry is imposed. At depth 33 sort the remaining 1,896,138 prefixes by decreasing budget, breaking ties by the prefix as an integer with the first bit least significant. The zero-based index in this list is the job number.

## Fitting the strip coefficients

These scripts have no role in verification. The weights in this directory were chosen experimentally. Candidates came from the game in the base search, minimization of the strip bound, tuning against the typical distribution of weighted scores, and interpolation. I compared the sizes of the resulting search trees by sampling prefixes, favoring a small total number of surviving prefixes over a small bound at the root.

For fixed weights, minimize the sum of independent strip maxima over ways to split the linear and quadratic coefficients among strips. The program uses the spin coordinates and the symmetries of the square. Each of the six representative strips is replicated eight times and divided by eight. Identical supports will be added. The redistribution variables have zero sum in each monomial orbit. The objective is smoothed by replacing max with log-sum-exp at successively smaller temperatures. The objective and gradient come from a dynamic program along each strip with a history of at most twelve bits. The gradient can be projected by subtracting its mean in each orbit. L-BFGS then proposes new redistributions. The rounding program expands the symmetries and rounds cumulative shares so each coefficient sums exactly.

To try regenerating the certificate from the chosen weights on this machine, run from the project directory

```sh
mkdir -p work
./scope bash -c 'g++ -Ofast -mcpu=native search/fit.cpp -o work/fit && work/fit work/shares < search/weights && python3 -B search/round.py work/shares search/weights >work/strips && python3 -B independent.py work/strips'
```

Even minor changes in floating point can change the output. The independent checker includes checks on the specific totals for the supplied certificate.
