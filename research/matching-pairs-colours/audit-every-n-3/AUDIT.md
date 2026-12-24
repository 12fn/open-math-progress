SOUND WITH FIXES

# Shoes, every number of colours: the programs changed after the second report. Referee report, 24 December 2026

Read by a fresh Claude session on our other machine. This is a lightly edited copy: internal names are removed. The programs of the referee (`own/`, `mut/`, `fixed/`, `run/`) are not included.
Earlier report used: [audit-every-n-2/AUDIT.md](../audit-every-n-2/AUDIT.md), with its Fixes 1 to 7.

**All six fixes of Section 5 are now in the page.** The complete run of `verify.sh full` with the real python-flint, which this referee did not do, was made afterwards by us and passed.

**No statement of the page is left unproved by the programs.** The changes for Fixes 3, 5 and 6 are correct. The gap behind Fix 5 is closed in modes `S`, `S0` and `U`. All fixes below are low: guards against wrong calls, two numbers that a person read off an output, one banner, and the status texts.

## 1. Statement, program, how checked, result

"Read" means: line by line, with rounding directions, coverage, ends and exit code.

| Statement needed | Program | Checked how | Result |
|---|---|---|---|
| Interval class: every operation encloses the true result | ref_cert, class `J` | Read. Every result moves outward by at least one unit in the last place, `exp` is widened by 4e-16, `pow` and `log` occur only with slack 1e-12 and 1e-9 | OK |
| (3.1) for Y_a, for every weight x of the other large colour in an interval, rest with square sum <= B | `Ya`, `absent` | Read. The seen weight is bounded by q - g f at the lower ends of g and f, the mass g^k by its lower end; the quotient falls in y and y is taken at its upper end. 59 random intervals against my own point values | OK. Largest program/point ratio 0.99895 |
| The same for Y_z/z^2, all 0 < z <= a | `Ya2` | Read, 40 random intervals | OK, 0.9978 |
| Threshold: every colour a <= rho has a^2/s_2 < Y_a, for all x and s_2 of the cell | `Rho::cell`, `direct`, `get` | Read. Lower end of s_2 in the quotient, upper end in B, lower end of x in B, whole x-interval in `Ya`; `get` takes the minimum over all cells that meet the box. 25 + 11 cells against own values; 1,262 comparisons on 260 random drawers from the definition, in exact fractions | OK. Smallest Y_a s_2/a^2: 1.0055 and 1.0121 |
| Section 3, n = 2..200: no (x, h, b) with D >= d_n and at least two colours in S | `S` | Read: start of b with the true c_max, slices of b join, boxes cover [0, c_max]^2, count of colours, split, limits lead to FAIL. Rerun n = 2, 3, 7, 8, 9, 100: box numbers of 7, 8 and 100 equal the stored ones | OK |
| Section 3, n >= 200 (b >= .005) and n >= 2000 (b >= .001) | `S0` | Read. .005 is below the needed .00522. Samples only: `200 .02` in full, the slices [.005, .0055] and [.001, .00101] | OK |
| 5a for n <= 1150, 5b for blocks up to 3000 | `L`, `ratio`, `window`, `lemL` | Read, with the Pascal rows, both tails, the ranges of s and V, and q + sigma <= 1 tested on each box. Rerun n = 3..6, 1145..1152, 1200 | OK |
| Section 6, m = 2..3086: Z > 0 | `Z`, `Zl` | Read. A block window is widened by sqrt(e/m); Lemma 4 is used only for eps >= .018. Rerun m = 2..60, 3080..3086 | OK |
| Lemma 4 | `M`, `slope` | Read, the derivative rederived. First region rerun in full (17,979 boxes); second region at eps in [.018, .0184] and [.09, .1] | OK |
| m = 1 impossible for n >= 2 | `one` | Read, rerun in full. Own maximum 0.038656 against 0.066958 | OK |
| U1 | `U`, first part | Read. eps <= .0025 uniformly, then slices that join up to .0184 | OK, own values at the ends of the window at most 0.1817 against 0.194585 |
| U2: two or more colours, b <= .001 | `U`, `Yun` with `xa` | Read. The mean seen weight and the mass g^k use the upper end of x, the share of words with x uses the lower end; the bound s_2/b'^2 is a lower one | OK. The author's remark on this second gap is right |
| U3, (5.4) | `U`, `lemL` | Read. The first cell and the extra terms at k = 2, 3, 4 are counted; tail far below 1e-7 | OK. Own direct sum 0.190, program 0.450 |
| U4, m >= 10^4 | `U` | Read, term by term against Section 7 | OK. Own Z sqrt(m) at m = 10^4: 0.0637 and 0.1390 at the two ends, program >= 0.0065 |
| Lemma D, 1/50 <= s <= 1 | certD.py | Read. The larger distance from the rounded centre is right, so neighbouring boxes meet. Every N is covered: N <= 3 singly, 4 and 5 by concavity, then [M(M-1), M(M+1)], then (10.2) | OK. Complete run, but with a stand-in for python-flint (`own/shim`, mpmath intervals, 100 bits): 35 + 66 boxes, N up to 232, M up to 364 |
| The same | second_D.cpp | Rerun in full | OK, 192 + 5,251 boxes |

**NaN.** Some tests have the form "if (bound >= d) reject". They would accept a NaN, and `min` and `max` can swallow one. So I built ref_cert with a trap that stops the program when a NaN is created. `U` and `one` in full and the samples of `S`, `S0`, `M`, `L`, `Z` never triggered it. (The tight-margin slices and L 1200 ran without the trap.)

**Overflow.** All integers stay below 10^6 apart from box counters of type long. No table index leaves its range for n <= 3086.

**Worst margins, recomputed with own formulas (30 digits).** These boxes pass by little because the program cuts a box only until it passes.

| Box | Program | Own |
|---|---|---|
| S0 200, x = .0070252, h = .0022931, b = .0052331 | 3.05e-7 | 3.05516e-7 |
| S0 200, x = .0065923, h = .0019139 | 5.55e-7 | 5.55229e-7 |
| S0 2000, x = .0008125, h = .0005, b = .00101 | 9.32e-5 | 9.32191e-5 |
| Threshold boxes, rho/h - 1 = 3.4e-5 and 4.0e-4 | accepted | Y_a s_2/a^2 >= 1.080 and 1.065 |

**Did Fix 5 matter?** The old thresholds are up to 8.6 percent larger than the new ones on 25 cells, but none of them was wrong there. At three of my cells the lower end of x was the worst point, so the old choice of the upper end really had no reason.

## 2. Can a wrong call of a first program print success?

Empty, reversed and non-numeric ranges, step 0 and extra arguments are refused with code 2. A failure gives code 1. The first programs changed only in arguments, counts, exit codes, texts and comments: I compared them with the files of the earlier read, and loc.h is identical.

These calls still end with "ALL OK" and code 0:

| Call | Why it is wrong | Fix |
|---|---|---|
| `certS 0 .5 2 4 1` | b starts far above the needed value | 3 |
| `certC 3500 3500 1` | Lemma 4 is not certified for n > 3086 | 2 |
| `myZ 3 2` (empty range): "OK … done 0 of 0" | nothing done | 4 |
| `myZ 5 2`: prints FAIL but returns 0. 256 failures would also return 0 | exit code | 4 |

`certS .5 .9 0 0 1`, `certM .5 .51 1 1.01` and `S0 200 .9` also pass, but they print the region they covered. verify.sh calls everything with the right arguments, and its test of myZ reads the line, not only the code.

## 3. Planted errors

| Error | Caught by the program itself? |
|---|---|
| Threshold rounded up by 5 percent (`S`) | **No**, "ALL OK". My own comparison finds it (3 of 24 cells wrong). In the package only check_def.py tests thresholds, and only those of the first program |
| Every second slice of b skipped (`S`) | **No**. Only the number of boxes shows it (191,984 for 384,476) |
| Last three n left out (`S 2 6`) | **No**, it prints "n=2..6" and "ALL OK". Caught after Fix 5 |
| Range of c cut at 3 instead of 4 (`U`, U1) | **No** |
| Blocks M only up to half the needed number (certD.py) | **No**. The printed "largest M 181" shows it |
| Every second n skipped (certC) | Yes: "4 of 7 done", code 1 |
| 8 for 24 in Lemma L; 2 for 8 in (5.1); one coefficient wrong in Z (`Z`, certZ) and in U4 | Yes, FAIL, code 1 |
| d lowered by .006 (`S0 200`) | Yes, "stuck", code 1 |
| Two wrong formulas in certD.py | Yes, FAIL, code 1 |

This is normal. An error that makes the task harder is seen, an error that makes it easier is not. So "ALL OK" alone is no evidence that a region was covered; the reading is.

## 4. verify.sh

**Does `full` run every certificate that the theorem needs? Yes**, each at least once: Section 3 (certS, U2), Lemma 4 (certM), 5a (certC, the four calls give every n = 2..3000 once), 5b, U0 to U4 (certU), Section 6 (myZ for 2..10100). Theorems 3 and 4 use const.py, certD.py, second_D. Not run even with `full`: `S0`, `L`, `Z`, and certZ for most m. The script says so.

Two exceptions, both numbers read by a person: theta <= 1.0156 at n = 3000 (so that eps < .0184, Section 4), and theta <= 1.0477 for n >= 61 (the argument for q + sigma <= 1). The stored output has all 2,999 values; they are 1.0068 and at most 1.04766, so both hold. `expect` throws this output away. Fix 2 puts the test into certC.

**Does it stop at the first failure?** Yes, at the end of the group of parallel jobs. I fed its functions a wrong code, a wrong count, a FAIL line, a crash and an empty output: all gave exit code 1. I did not run the script itself, because it runs several processes at once.

**Banner.** The quick mode ends with "ALL CHECKS PASSED" although certC for every n, certU, certS for n >= 200 and myZ were not run. See Fix 1.

## 5. Fixes

Fixes 1 to 5 were applied to copies (`fixed/`, `own/fixes.py`): the syntax of verify.sh is valid, the programs compile, the right calls pass, the wrong ones fail (`run/fixed.txt`).

**Fix 1 (low). File verify.sh.** Replace:
```
else
  echo "ALL CHECKS PASSED"
fi
```
by:
```
elif [ "$mode" = full ]; then
  echo "ALL CHECKS PASSED"
else
  echo "ALL QUICK CHECKS PASSED. The complete computations for shoes were not run. Use: bash verify.sh full"
fi
```

**Fix 2 (low). File checks-every-n/certC.cpp.** Replace: `printf("%s n=%d theta=%.5f` by:
```
if((n>=61&&!(L.th<=1.0477))||(n>=3000&&!(L.th<=1.0156))){ok=false;puts("theta is larger than the text uses");} printf("%s n=%d theta=%.5f
```
Same file. Replace: `long want=cases(a,b,st),done=0,failed=0;` by:
```
long want=cases(a,b,st),done=0,failed=0; if(b>3086){fprintf(stderr,"Lemma 4 is certified for eps>=.018 only, so n<=3086\n");return 2;}
```

**Fix 3 (low). File checks-every-n/certS.cpp.** Replace: `  long nb=0,cnt[8]={0}; D worst=0; std::vector<Bx> Q;` by:
```
  if(n>0&&!((sq(I(bmin))*I(n+1.0)*(one+sq(I(cmax)))).hi()<=1)){printf("FAIL n=%d bmin=%g is too large\n",n,bmin);return 1;}
  long nb=0,cnt[8]={0}; D worst=0; std::vector<Bx> Q;
```

**Fix 4 (low). File audit-every-n-2/myZ.cpp.** Three replacements.
Replace: `int main(int n,char**v){int m1=` by: `int main(int n,char**v){if(n<3||n>4){puts("usage: myZ m1 m2 [fault]");return 2;}int m1=`
Replace: `bad||done!=m2-m1+1?"FAIL":"OK"` by: `bad||done<1||done!=m2-m1+1?"FAIL":"OK"`
Replace: `cmin,cmax,boxes,worst,wm);return bad;}` by: `cmin,cmax,boxes,worst,wm);return bad||done<1||done!=m2-m1+1;}`

**Fix 5 (low). File checks-every-n/second/ref_cert.cpp.** Mode `S` prints the range from its arguments, not from the work done.
Replace: `bool ok=true; for(int n=atoi(v[2]);n<=atoi(v[3]);n++){ W w;` by: `bool ok=true; int cases=0; for(int n=atoi(v[2]);n<=atoi(v[3]);n++){ cases++; W w;`
Replace: `sprintf(s,"|S|>=2, n=%s..%s",v[2],v[3]);` by: `ok=ok&&cases==atoi(v[3])-atoi(v[2])+1; sprintf(s,"|S|>=2, n=%s..%s",v[2],v[3]);`

**Fix 6 (status texts, true once Fixes 1 to 5 are in).**

File shoes-every-n.md. Replace: `After the second report we changed several programs once more, and no referee has read these changes (Section 9).` by: `After the second report we changed several programs once more. A third AI referee (also Claude) then read these changes line by line, found them correct, and reran the changed programs partly in full and partly on samples (Section 9). That referee's small corrections to the programs are in.`

File shoes-every-n.md. Replace: `**Changed after the second report, and read by no referee.** No inequality of the proof was changed.` by: `**Changed after the second report, then read by a third AI referee.** No inequality of the proof was changed. The referee found the changes correct. Rerun in full: modes `U` and `one`, and second_D. Rerun on samples: `S`, `S0`, `M`, `L`, `Z`. certD.py ran in full, but with another interval library in place of python-flint. const.py was not rerun. After this third report we added only checks of arguments, ranges and counts, and changed one message.`

File README.md. Replace: `After the second report we changed several of its programs, and no referee has read those changes.` by: `After the second report we changed several of its programs. A third AI referee (also Claude) read those changes and found them correct; the longest computations were rerun only on samples.`

File README.md. Replace: `One author wrote most of the programs, and our last changes to them are unrefereed ([list](../shoes-every-n.md#9-the-computations)).` by: `One author wrote most of the programs. The last changes to them were read by a third AI referee, who reran the longest ones only on samples ([list](../shoes-every-n.md#9-the-computations)).`

File README.md. Replace: `It takes about five minutes.` by: `It takes about five minutes and does not run the complete computations for shoes.`

The other status texts are true: AI-generated, no human review, nothing in Lean, "same family of model", "one author wrote both", "Two second programs first covered too little; this is repaired".

## 6. Not checked

- The hand proof was not refereed again. I used it as the source of the statements, and rederived only what the programs rest on.
- Not rerun in full: `S0` (its row for n >= 200 did not finish in my limit of 290 s), `S` for the other n, the second region of `M`, `L`, `Z`. certS, certC and certZ only for a few n; certU, certM and myZ (except m = 2..30) not at all. The two samples I compared line by line (certC for n = 2..14, certS for n = 2..12) equal the stored outputs.
- certD.py with the real python-flint; const.py; the Python test scripts; verify.sh as a whole.
- The statement that the author reran everything after the changes. The stored outputs are consistent with it.
- The part on socks and the five conjectures; prior work.

Limits kept: one process at a time, one thread, nice, address space capped at 2.5 GB, no run above 290 s. Some short runs were started one after another from one command line. Own programs: `own/`; planted errors: `mut/make.py`; outputs: `run/`.
