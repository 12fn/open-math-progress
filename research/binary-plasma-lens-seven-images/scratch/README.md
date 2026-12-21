# Discovery records

Optional, kept apart from the proofs and checkers. The exploratory environment had SymPy 1.14.0 and NumPy 2.5.5. Run from the project root with `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1`. The checks documented in README.md need neither package.

* `explore.py` and `under.py` sampled radial slices. `search.py` looked for off-axis witnesses by a resultant in the vertical coordinate. `calc.py` and `algebra.py` explored the cubic and rational reconstruction. `certgen.py` generates the certificate data as `candidate-generated.json` using a polynomial extended GCD. The strip cuts are supplied constants.
* `family.py` was scratch algebra for the threshold. `uni.py`, `uni2.py` and `grid.py` tried explicit paths through parameter space. Numerical polynomial root counts close to a collision are unreliable. Only the coefficient checks in `../check.py` enter the strip proof.
* `slicegen.py` with `range_base.py` uses interpolation and approximate roots to propose `slices-generated.json`. `../check_slices.py` checks the data by exact evaluation and real-root counting.
