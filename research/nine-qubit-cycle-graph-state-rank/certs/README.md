# Reading the certificates

Run `bash check.sh` from the parent directory. The scripts regenerate all four lists, check their mathematical properties and require exact agreement with these files. Each list is sorted lexicographically. The case lists record the survivors **before** the final analytic contradictions. They make no assertion that every surviving pattern is realizable.

* [upper.txt](upper.txt) gives a coefficient followed by nine one-site vectors in site order 0 through 8. The symbols `0`, `1`, `+`, `-` mean (1,0), (0,1), (1,1), (1,−1).
* In each of the three support files, `0` and `1` denote singleton support at the indicated bit. The sign bit 0 denotes the positive eigenvalue. The symbol `*` means both coordinates are nonzero, with arbitrary ratio.
* [x.txt](x.txt) lists terms a,b,c,d as in §7. In each term the nine symbols before the slash give the common Z bit at 1,8 followed by supports on sites 2,3,4,4,5,5,6,7 in bases X,Z,X,Z,X,Z,Z,X. Each digit after the slash encodes one joint support entry (p,q) as 2p+q.
* [z.txt](z.txt) gives the case from §9 and four terms. Each term uses sites 1 through 8 in order, with axes X,Z,X,Z,Z,X,Z,X. The first two terms satisfy L. The last fails L. The third can satisfy L or be the term missing site 3 in the two-bad case.
* [trace.txt](trace.txt) starts with the size of E in the §10 test. The first that many terms are the members of E. The same encoding as in z.txt is used, now with the two L-bad terms first.

The `--emit` option to an individual Python checker regenerates its certificate on disk. The default check only reads these records.
