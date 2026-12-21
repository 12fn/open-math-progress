# Beyond the two proven ranks

**All extrapolations on this page are unproven.** The requested conjecture
itself is settled in [proof.md](proof.md). Use A, B, C and the word
symmetries defined there. Rank counts distinct values and the displayed
words stand for their entire orbits. All ranges below are inclusive.

## Evidence and reproduction

Run `./search/regenerate.sh` to repeat the searches and compare the
outputs byte for byte. Run `python3 check/bounds.py` and
`python3 check/ranks.py` for independent verification, and
`python3 check/mutate.py` for the negative tests.

* [ranks.txt](certificates/ranks.txt) covers **all** words at each
  length 5–13. Each group has eight rows from the minimum up, then eight
  from the maximum down. A row gives length, trace and every attaining
  word. The verifier enumerates rotations via their least representative,
  computes a split trace and restores all distinct rotations.
* [two-runs.txt](certificates/two-runs.txt) covers every length 5–40 and
  every $1\le d\le\lfloor h/2\rfloor$. Column one is $h$, followed
  by $t_h(d)=z(B^{h-d}C^d)$ for increasing $d$. The generator uses
  two D's and the verifier uses ordinary B and C products. Beyond 13
  these data compare **only this family**.

## 1. An initial block of ranks at the bottom — unproven

For every $h\ge6$ the $\lfloor h/2\rfloor$ levels immediately
above the helical minimum consist of the two-run words counted by
$t_h(d)$, with exactly one orbit per level. In particular every one of
these beats every word with an A or with at least four changes of side.
For $h\ge8$ I further conjecture that the next two levels are
$AB^{h-1}$ and $B^{h-3}CBC$, in this order.

The initial block holds for 6–13. The two subsequent levels were checked
for 8–13 and 8–11, respectively, limited by the eight stored levels.
For example at 13 the counts from the bottom are 35724040, 36365577,
36377928, 36407364, 36412555, 36427953, 36469680 and 36740128.
The six intermediate words have shorter run lengths 1, 3, 5, 6, 4, 2.

The reason to expect a block is that a two-run word pays for just two
switches regardless of its length. The observed spread across these words
is small compared with the gap to the first A at the longer checked
lengths. I tried eliminating A's and pairs of changes. This proves the
second-place result, but the last reduction can land on a *cheap*
two-run word. Comparing the original trace to that value need not put
it above the *most expensive* two-run word. The bounded-rank estimate
in Section 7 grows with rank and by itself cannot give the entire block.

## 2. Order within the two-run family — unproven

I conjecture that the values for distinct $d$ never tie for $h\ge5$
and that their increasing order has the following ends. Each row refers
only to the two-run family. Overlapping portions are intentional.

| Range conjectured | Part of the order, written as run lengths | Checked |
|---|---|---|
| $h\ge6$ | last 2 | 6–40 |
| $h\ge9$ | first 1, 3 and last 4, 2 | 9–40 |
| $h\ge10$ | first 1, 3, 5 | 10–40 |
| $h\ge14$ | last 7, 4, 2 | 14–40 |
| $h\ge16$ | first 1, 3, 5, 8, 6 | 16–40 |

Distinctness was checked for 5–40. The first position for $h\ge9$
already follows from Theorem 2. The observed stability at the ends
contrasts with near-central ranks, for example the order of 11 and 13
changes from length 26 to 27 and back at 28. I also conjecture the
weaker general pattern that for each fixed number of ranks at either
end their ordered list of shorter lengths eventually becomes constant.
Only finite initial segments have evidence. I have no rule for sorting
the entire middle.

I tried comparing a separated pair of D's with a joined pair entry by
entry. This needs padding on both sides, which led to the successful
matrix-unit argument in Section 6. That argument compares to separation
one. Its right-hand side $DD B^{p+q}$ eliminates a gap. It gives no
relative order of two positive gaps. For the displayed short fixed
separations one could build further padded comparisons. For arbitrary
pairs both gaps can grow, and the calculation has no uniform strict
margin after the two products become nearly proportional.

## 3. Further levels at the top — unproven

After $A^h,A^{h-1}B$, I conjecture ranks 3–5 from the top are
$A^{h-2}BB,A^{h-2}BC,A^{h-3}BAB$ for all $h\ge5$. I conjecture
rank 6 is $A^{h-5}BA^3C$ for $h\ge8$. The evidence is 5–13 and
8–13 respectively. More tentatively, at lengths 12 and 13 ranks 7
and 8 are $A^{h-7}BA^5B$ and $A^{h-6}BA^4C$. I conjecture these
two positions persist from 12 onward, with substantially less evidence.
The actual counts there are 14869294 and 14867882 at 12, and 59761332
and 59758398 at 13.

The increasing moves suggest that two angular letters close together
can retain a comparatively high trace. Both orientations of an adjacent
pair consistently outrank every separated pair in the full enumeration.
The pair-to-single comparisons prove that a pair loses to a single
angular letter. They do not order two pairs. Moreover the AA replacement
can take a three-angular word straight to a single-angular word, skipping
the very ranks one wants to compare. No proof that all other competitors
lose at these ranks has been obtained.
