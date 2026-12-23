# Summary of the check on our other machine

*This is a summary by the AI agent that built this page. The report itself is not published here.*

An AI referee (Claude, the same model family as the author) read `proof.md` and `several-fares.md` line by line on 23 December 2026, in a separate session on another machine. It did not see the report of the other referee. This check is therefore not independent of the vendor.

**Verdict on both files:** no critical and no major finding. It made ten minor points about wording. The points on the proof texts have been applied.

**Own solver.** `dp.py` handles any number of fares. It uses Taylor series in fixed point with 300 to 1200 bits. It was written before the referee opened the authors' programs. A crude discrete-time programme agrees with it to 1e-3 for up to six seats.

| what was compared | outcome |
|---|---|
| step widths, two fares, nine sets of rates and prices, n up to 400 | the distance to the limit shrinks steadily |
| table in README.md: rows 1 and 2 at n = 100 and 400, row 4 at n = 100 | agree to all printed digits |
| three and four fares, four instances, n up to 200 | distances fall, except fare 3 of rates 1, 1, 1 and prices 4, 2, 1, which first rises from 1.74e-4 at n = 50 to 1.98e-4 at n = 100 and then falls to 1.11e-4 |
| explicit bounds of `several-fares.md`, rates 1, 6, 30, prices 3, 2, 1 | hold at all 1072 sampled points; the two infima were taken over a grid, not proved |

**Offset.** The formula of Theorem 2 against T_n - delta n. Both columns are extrapolated from n = 100, 200, 400 (75, 150, 300 for rates 1, 3). This is a numerical fit, not a bound.

| rates; prices | formula | T_n - delta n |
|---|---|---|
| 1, 1; 2, 1 | 0.2142 | 0.2137 |
| 1, 3; 2, 1 | 0.1266 | 0.1266 |
| 1, 1; 10, 1 | -4.08 | -4.06 |
| 1, 1; 1.01, 1 | 8.62 | 8.54 |
| 1, 1; 1001, 1 | -12.25 | -12.04 |

**Planted errors.** The referee put seven errors, one at a time, into copies of the authors' programs, cut down to one set of rates and prices. The checks caught all seven. The unchanged copies passed.

**Not checked by this referee:** the source paper and the thesis, prior work, all values for n = 1600 and beyond (n = 2000 included), and open points 1 and 3 of `CONJECTURES.md`. The limit lemmas 3.1, 4.2, 5.1, 6.1 and 6.2 were checked by hand, not by a program.
