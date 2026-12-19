# Search notes

These scripts are outside the proof. The checker reads the certificates
directly and never imports this directory. The files are retained so the
search strategy can be investigated. They are exploratory programs,
not a deterministic build script for the certificate corpus.

Run individual scripts from `grind3` with the current directory on the
Python import path. A read-only example is

    PYTHONPATH=. python3 search/base.py

The small search uses the existing `../blocks3.pkl`. The trusted
verification has no pickle dependency. The other drivers can write
or replace certificate files in their working directory.

* `blocks_search.py` and `csp.py` implement the initial small export
  search. Put at most one receiver in each 15-cup block. Enumerate
  local plays, recording the possible vectors of contributions to the
  receivers. Prune by achievable sums at each receiver and backtrack.
* `base.py` applies that strategy to requested populations. `rec.py`
  splits larger lists into two lists using a subset-sum calculation with
  interval choices of crossing mass. A recursive split requires matching
  both child masses exactly. The search tries to keep the smaller stacks
  large enough for the height-7 solver.
* `batch.py`, `zgen.py`, `wide.py` produce small recursive certificates.
  `wide.py` targets different counts at the same weight. Various seeds
  and time budgets were tried. Search timeouts have no logical meaning.
* `packtest.py`, `supplies.py`, `plant.py` search the large finite
  records of proof.md Section 4.3. `miss0` and `miss1` list inputs
  skipped by that search and covered elsewhere. To rerun the search
  without replacing the saved records, use the following from `grind3`.

      PYTHONPATH=.:search python3 - <<'PY'
      import plant
      plant.miss = [set(open('search/miss'+str(i)).read().split()) for i in (0,1)]
      for gen in (plant.bands, plant.sevens, plant.xs):
          print(gen.__name__, sum(1 for _ in gen()))
      PY

The dimensions, bias values and admissible orders of the packet types
are search choices. The masses, sizes, counts and jump distances are
checked independently of those choices.
