# Numerical search notes

These tools produced seeds. Exact checks are separate. Run commands from the parent directory containing TARGET.md. The stored certificates suffice for verification without compiling anything.

For a matrix A with three units in each column, let b be the target. To reserve a minimum amount f on each legal word, subtract f times the sum of all columns from b, giving d. Minimize

    (1/2) sum_T max(0,(A^T x)_T)^2 - d^T x.

The gradient is exactly the row error with amounts f + max(0,(A^T x)_T). The code uses limited-memory BFGS with a one-dimensional search on each step. A nearly stationary vector is useful for primal rounding. For the dual use f = 0. A direction with positive dot product with b after subtracting one third the largest column sum from each coordinate yields a separating functional after negation. This condition is checked exactly after integer conversion. Neither a timeout nor a large residual is an infeasibility proof.

[solve.cpp](solve.cpp) works with unordered pairs and triples for the dyadic series. [fast.cpp](fast.cpp) uses increasing offset order as in Section 6. In lower mode each pair of ranks has its own matrix. In upper mode the same matrix is used at all three pairs. The inner loop over the third label is split into allowed intervals. For the chosen grids m is a multiple of 17 and k = 5m/17. The two widths set the desired ratio. [fsearch.py](fsearch.py) uses positive targets for lower certificates and negative targets for upper ones.

To search again, the following commands produce separate candidate files for the bounds.

```bash
bash scope.sh g++ -std=c++17 -O3 -march=native -ffast-math -o fast discovery/fast.cpp
bash scope.sh python3 -B -m discovery.fsearch 204 60 5300 .29439
bash scope.sh python3 -B -m discovery.export 204 .29439 candidate-lower.txt
bash scope.sh python3 -B -m discovery.fsearch 136 40 3500 -.29448
bash scope.sh python3 -B -m discovery.export 136 -.29448 candidate-upper.txt
bash scope.sh python3 -B -c 'import check; check.lower("candidate-lower.txt"); check.upper("candidate-upper.txt")'
```

The stored seeds used 3599 and 480 iterations respectively. Different floating point execution can change a seed or lead to a failed check. The independently verified tables in the parent directory are the record of the result.

[make_digits.py](make_digits.py) generates the smaller series seeds with the executable named solve compiled from solve.cpp. It writes digits.txt, so use the stored file for replay. [optimize.py](optimize.py) explores adjustments to the widths within a period of an upper certificate. This extra optimization is unnecessary for the reported bounds.

The initial equal-bin method also gave numerical feasibility at m = 43 and k = 13, corresponding to a limiting lower bound of 12/43 if certified. We switched to the more accurate ordered calculation. The dyadic method has a proved error guarantee at arbitrary resolution, whereas the numerical tests based on offsets are used only at individual resolutions.

