# Discovery records

These scripts explain the search. The proof and verification are independent of them.

* `search.py` explored local changes to an arithmetic progression of
  starters. Integer evaluation at a large argument packed an affine
  expression into one number. This is a heuristic, since carries
  and small arguments can invalidate such an inference.
  `compact.py` tried four rigid subintervals. The latter found a
  residue-3 solution, leaving the other tested classes uncovered.
* `templates.cpp` instead allows the three coordinates summing to
  $3t$ to exchange roles. It varies offsets, takes middle rows in
  sequence, then searches for substitutions near the endpoints and
  multiples of $t/2$. A cap on search nodes makes a miss inconclusive.
  The recursive state distinguishes distances still available from
  those requiring a new cover after an old row is disturbed. Distances
  in undisturbed rows can keep their original cover. Example run from
  the project root, using the same parameters as the main search,
  with optional third argument to restrict to one residue

  ```bash
  bash scope.sh g++ -O3 discovery/templates.cpp -o discovery/templates
  bash scope.sh discovery/templates 6 300
  ```

  Read each row as residue, parity, goodness offset, number of new rows,
  then the five template parameters, omitted indices and new distance
  triples. Numbers use $t=200$ or $201$. The family in the paper
  comes from interpreting these as affine functions of $n$ at $n=100$,
  then verifying the identities. The two small 9E solutions came from
  direct exact cover on the middle distances.
* `endpoint_search.py` uses four nests of pairs and some unpaired
  positions. It searches for schemes in the same affine manner.

  ```bash
  bash scope.sh python3 -B discovery/endpoint_search.py
  ```

The final proof uses only explicit triples and runs. Two optional scripts
in `lean/` emit the Endpoint and Middle fragments from the formula tables.
They print to standard output when run from the project root. The Lean
checker runs directly on the complete source.
