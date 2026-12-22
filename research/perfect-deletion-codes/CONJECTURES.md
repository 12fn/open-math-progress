# Unproved patterns

## The length-five interval conjecture

**Unproved.** For every positive integer $q$, if $`a<b`$ are sizes of perfect $(5,3)_q$ codes, then every integer $a\le m\le b$ is also a size. This includes all intermediate orders below the unknown asymptotic threshold.

**Evidence.** The exact spectra at $q=1,\ldots,9$ are $[1,1],[1,2],[2,3],[3,4],[4,7],[5,8],[7,10],[8,12],[9,15]$. At 45 the constructed intervals $[207,237]$ and $[216,243]$ overlap to cover the full allowed range. Independent expansions also cover all 16 integers from 70 through 85 at 25 and all 76 from 1600 through 1675 at 125. These last two tests alone say nothing about gaps below those intervals. Run `sh run.sh` for these data. The proof gives an eventual interval for both parities and a full explicit family. The observed changes in the small minima leave the rest of each row intact.

**Why it remains open.** Direct ordered-word exact cover grew too quickly even for some nine-point interior sizes. Restricting to symmetric orbits or local replacements did not reliably find the middle sizes. Enumerating unordered supports first and then testing orders overcame that issue at nine. I also tried restricted ten-point searches while constructing the small partial collections. They did not supply an entire ten-point row. The tight ten-word possibility is ruled out in §9. Thus simply using the eventual formula starting at nine fails. Equal-size group filling extends exact intervals only at orders admitting the required cross-group designs and compatible endpoint rounding. The graph proof uses many spare vertices for degree correction and a sufficiently-large-order decomposition theorem, so it gives no small-order induction. None of these failures certifies a gap between attainable sizes.

I saw no other independently supported unproved pattern. In particular I do not infer a sharp stabilization threshold or a power-of-five minimum from the tested upper intervals.
