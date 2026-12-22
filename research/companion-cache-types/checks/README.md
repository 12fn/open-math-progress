# Reproducing the computations

Run `bash verify.sh` from the page directory. Use Python 3.10 or later with assertions enabled and a C++17 compiler. `PYTHON` and `CXX` can override the defaults `python3` and `g++`. The verifier builds in temporary directories. No download is needed.

## Three pairs

[generate.cpp](generate.cpp) writes a temporary certificate. Each line gives 24 cost digits and four integer potentials, for $`87/20,9/2,19/4,5`$. Page $`2i+b`$ has type $`i`$ and bit $`b`$. The coordinate is eight times the type absent from the shared slots plus the three dedicated bits as a binary number, bit zero least significant. At the reference placement the dedicated pages are 0, 2, 4 and the shared pages 3, 5. The missing page is 1.

[check.cpp](check.cpp) constructs the placements separately by permuting all six pages, including the hole. It tries both physical shared alignments and every legal renaming back to the reference configuration. Starting at the zero vector it checks discovery order, uniqueness, closure, the inequality for every edge and all four values from [the formula](../proof.md#why-the-computation-finds-exactly-this-potential). It recomputes the potentials from zero by taking the largest outgoing requirement in reverse record order. Passes 1 through 5 change values. Pass 6 leaves them unchanged.

The expected counts are 503,762 states and 1,511,286 edges. Rows 348 and 363, counting from 1, have the same zero coordinates but least potentials 2 and 3 at ratio 5. The zero coordinates alone do not determine the least potential. [mutate.py](mutate.py) changes a successor vector and raises and lowers potentials in separate tests. The three `REJECT` lines are expected.

## Two types and bypassing

* [period.py](period.py) and [two_types.cpp](two_types.cpp) are the finite steps in [the two-type proof](../two-types.md). The former checks the actual physical period and minimum offline costs. The latter builds the graphs in memory and checks all edge inequalities. C++ assertions must stay enabled.
* [bypass.py](bypass.py) checks seven finite products of online marking and offline choices for [the bypass rule](../bypassing.md). The main and bypassing theorems need no enumeration.

## Additional checks

With NumPy, the verifier also runs [pot.py](../audit-opus/pot.py) on 896 states for one shared slot. The other referee experiments are optional. For example, from the page directory run

```sh
python3 -B audit-opus/sim.py
python3 -B audit-opus/reorg.py
work=$(mktemp -d)
g++ -O3 -std=c++17 audit-opus/few3.cpp -o "$work/few3"
"$work/few3" 2 2 2 1 3 3 3300000
```

The last program takes shared capacity, type count, dedicated capacities, page counts and a state limit. It tests ratios on a grid. Failure to converge within a pass limit alone proves nothing. The two-type proof checks an explicit period and uses an exact rational bound off that grid.

[Lean](../lean/faithfulness.md) uses the toolchain in `lean/lean-toolchain`. Set `FC` to the checkout containing built Mathlib. The default is the `formal-conjectures` directory under `lean` in the home directory.
