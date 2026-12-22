# Reproducing discovery (optional)

The proof is independent of these programs. Run from the project directory with C++17 and Python 3. These commands overwrite only the temporary executables named below. The first search may take many minutes. All searches are single-threaded. No nonexistence results are inferred.

```sh
export TMPDIR="$PWD"
g++ -std=c++17 -O3 -march=native search/find.cpp -o rowsearch
./rowsearch 16 32 | python3 search/export.py | cmp - rows.txt
for f in strong nine join
do
    g++ -std=c++17 -O3 "search/$f.cpp" -o vectorsearch
    ./vectorsearch | cmp - "$f.txt"
done
```

The row search uses nonzero differences a in the group modulo m, with m supplied as the search parameter. Put S equal to their sum, 0 for odd m and m/2 for even m. Internal pairs of consecutive differences must be supplemented with 1−S to account for the distance-two pair across the special symbol. Internal triples are supplemented by 1−S plus the first difference and 1−S plus the last difference. The masks store unused nonzero elements for each lag. If x and v are the first and last differences and y and w are the second and penultimate, summing the required residues gives

* 2S − (x+v) + 1−S = S, so x+v = 1.
* 3S − 2(x+v) − (y+w) + 2(1−S) + x+v = S, so y+w = 1.

Thus the first two choices force the last two. The initial choices and remaining extensions are tried in increasing order. The exporter takes partial sums beginning at zero.

For the strong circle, the search iterates a recurrence on consecutive vectors over the field of three elements. It uses a linear combination of the two inputs, a constant, and a change on one hyperplane. It screens the next and following symbols for pair uniqueness and tests the orbit of (0,0). The two joining searches try a linear map plus one of two translations selected by a linear functional on states. They test six projections along an orbit. Seeds are fixed. The tables of images suffice for reproduction of the theorem without these heuristics.
