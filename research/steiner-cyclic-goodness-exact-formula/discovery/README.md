# Finding the repairs

These are exploratory programs. Run from the project root. Verification uses the explicit data in [formulas.py](../formulas.py) and does not need any of these programs.

* [hunt.py](hunt.py) fixes a few triples containing two long distances and seeks to cover the rest by triples with $x+y=z$. It only changes the middle construction near multiples of half the parameter. It evaluates putative affine expressions at a large argument to do ordinary integer searches. This can miss coincidences and reversals near the start of a family. The case 13 data at $t=2$ needed a different solution. [near.py](near.py) and [near2.py](near2.py) adapt the base endpoint search to the modified difference list. The latter restricts the run lengths so the first nontrivial parameter works.
* [colored.cpp](colored.cpp) and [color.py](color.py) were an intermediate approach. They select distance multisets with three copies available, then try the two orientations and three starting colors. This found candidates in all residues. Some selections of distances do not lift to legal colors and the initial lists were long.
* [mini.cpp](mini.cpp) goes directly to colored exact cover. Choose a few rows near multiples of $n$ where $t=2n+h$. Keep all other rows in all three colors. For each possible set of omitted rows enumerate safe triples of remaining distances, both orders of the first two entries and all three colors. Reject repeated keys and recursively cover a key with few choices. At most 48 keys are required in the final construction. The search cap can discard valid solutions.
* The files starting with m record short lists of omissions with at most 13 remaining distances, and those starting with b record a second pass with 16 for harder residues. Columns are $r,h$, a bit mask of successful residues of $n$ modulo 3, the displacement of the half-length from $t$, the offsets of $X,Y$ from $t,3t$, and the mode. Modes 0, 2, 5 are types B, A, C of the proof. Values after the separator are omitted indices evaluated at $n=300$. For example `9 1 3 0 1 2 2 : 301` gives $t=2n+1$, $n$ congruent to 0 or 1 modulo 3, $X=t+1,Y=3t+2$, type A, omitting $n+1$. The 16-distance pass concentrates on the missing classes. [solve.py](solve.py) reconstructs the repair words for selected templates, at large and small arguments. Its numerical inference was superseded by the coefficient checks.

Example commands for the two passes at $r=9$, even $t$, and for word recovery

```bash
bash scope.sh g++ -O3 discovery/mini.cpp -o discovery/mini
bash scope.sh discovery/mini 9 0 13 2 300
bash scope.sh discovery/mini 9 0 16 2 1000
bash scope.sh python3 discovery/solve.py
```

For $r=15$ the 16-distance pass used a cap of 2000. No search optimality is claimed.
