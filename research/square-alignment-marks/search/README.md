# Optional discovery programs

The root checkers need only the supplied certificates. To repeat the final search invocations from the project root on this machine, use

```sh
systemd-run --user --scope -q -p MemoryMax=6G taskset -c 7 bash search/replay.sh
```

This runs serially and keeps new output in a unique subdirectory. The assembly flags target the local CPU. Floating-point differences can change the marks and the weights. The checkers and Lean script do not call these programs. The underlying search had multiple trials and exploratory parameter changes. The replay script gives the runs used to select the final files.

* find.cpp uses the reflected-orbit soft minimum from the proof and scores promising candidates again on the complete shift set. Arguments after order are seed, restarts, attempts per restart, start temperature, end temperature, inverse smoothing scale, probability of an exchange attempt, transpose symmetry, and maximum Manhattan length. The last n lines of the output supply the selected grid.
* cuts.cpp and extra.cpp optimize a log determinant barrier with square symmetries. The former separates triangles and odd lists on rectangles. The latter also enumerates short integer vectors on patches of an approximate primal Gram matrix and periodically deletes weak constraints. Arguments after order are shift radius, early exit target, outer iterations, batch size, and optional final barrier parameter. Only the block from the last U line onward is used. This is a heuristic route to rational certificates. A solver error, constraint omission, numerical instability or a failure of separation cannot prove an upper bound.
* mix.cpp starts with the L weights from an upper file, anneals individual grids against weighted objectives, and solves a finite matrix game on the samples. The final distribution is rounded to integer masses. Its arguments after order are restarts per round, attempts per restart, and rounds. Only the exact expectations of its output are used.

Use the displayed script parameters. These are research programs with fixed-size buffers for the indicated small orders. Build and run outside the verification path.
