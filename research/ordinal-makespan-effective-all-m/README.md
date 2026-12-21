# Ordinal makespan at every machine count

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex) in a deep run, then attacked by an independent, deliberately hostile AI referee from a different vendor (Anthropic Claude) with its own code, plus a web prior-work audit. Not yet re-checked on our second machine, and not checked by any human.

**What this is (21 December 2026).** A short, modest note extending our [four- and five-machine values](../ordinal-makespan-four-five-machines/README.md). For every m, the optimal ordinal makespan ratio R_m is **effectively approximable**: an explicit horizon bound gives near-optimal eventually periodic rank-only schedules, with prefix and period O(m/ε). It does **not** give exact values for m ≥ 6, and the bound is too loose to sharpen any known interval. The two- and three-machine values are classical, and a finite covering test exists for a restricted family. We found no prior effective-approximation result for arbitrary m. An independent [Opus referee](audit-opus/AUDIT.md) checked the proof line by line. It found that the plan's original padding step was unsound, and that the final proof uses a different, correct argument. It reproduced R₂ = 4/3 and R₃ = 7/5 by its own MILP and rebuilt the Lean proof (standard axioms only). Unpublished.

**DONE.** For all integers \(m\ge1\) and \(1\le K<H\), the optimal worst-case ratios for a single rank word satisfy
\[
0\le R_m-R_{m,H}\le\frac{m}{K+1}+
\min\left\{\frac{m(K+m-1)}{H+m-1},\frac{R_{m,H}(K+m-1)}{H-K}\right\}
\le\frac{m}{K+1}+\frac{m(K+m)}{H-K+m}.
\]
The benchmark is the actual offline minimum makespan on identical machines. The same word serves every finite length. The [proof](proof.md) constructs a schedule and a rational interval for the optimum. [Lean](lean/README.md) verifies the general inequalities and witness theorems.

For any length-H word, keep the first K labels. Use the last H−K labels to determine machine frequencies. Reorder that block by the ceiling caps in Section 3 and repeat it forever. To bound the cost, raise each prefix job below a common threshold to that threshold and complete the test with equally small jobs. There is always space in an offline bin. A uniform-job test then bounds the frequency of each machine.

## Three exact searches for additive accuracy

For rational \(0<\epsilon\le1\) the following choices give an interval of width at most \(\epsilon\) and one eventually periodic schedule guaranteed at its upper endpoint. For larger tolerances use one.

| Method in [schedule.py](schedule.py) | Lower endpoint | Prefix length K | Period length |
|---|---|---|---|
| `finite` | \(R_{m,H}\), \(H\le16m/\epsilon^2\) | \(\lceil 2m/\epsilon\rceil\) | \(H-K=\lceil4(K+m-1)/\epsilon\rceil\) |
| `fluid` (default) | \(B_{m,K}\) | \(\lceil m/\epsilon\rceil\) | Common denominator of optimal shares |
| `rounded` | \(B_{m,K}\) | \(\lceil2m/\epsilon\rceil\) | K |

The alternate lower bound \(B_{m,K}\) charges each machine a fixed share of all unused capacity after K jobs. Its test still requires the K jobs to pack. Section 6 proves \(R_{m,K}\le B_{m,K}\le R_m\le B_{m,K}+m/(K+1)\). This gives short descriptions without asserting a linear horizon for the ordinary finite optimum. All searches can be expensive.

## Use

Run from this directory with Python 3.12 and its standard library. Use rational tolerances such as `"1/2"`. This small example returns the interval \([7/5,64/35]\), the prefix 1,2,3,3,2,1 and shares 1/5,2/5,2/5.

```bash
systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 python3 -B schedule.py 3 1/2
```

Use the returned plan in Python to obtain one-based labels in order of decreasing size. The iterator needs no input sizes or final length.

```python
from itertools import islice
from schedule import approximate

plan = approximate(3, "1/2")
labels = plan.labels()
print(plan.lower, plan.upper, list(islice(labels, 21)))
```

For a chosen horizon and cut use `finite_plan(m, h, k)`. For the alternate optimization use `fluid_plan(m, k)` or `fluid_plan(m, k, length)`. Calling `record()` materializes an entire period and is intended for small examples.

## Verification

```bash
export FC="$HOME/lean/formal-conjectures"
systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 bash check.sh
```

* [examples.py](examples.py) regenerates [11 certificates](examples.json) and checks iterator output. [verify.py](verify.py) independently checks offline vertices by determinants, optimality over all label partitions and the proposed periodic schedules. All 11 passed and six deliberate mutations were rejected.
* [crosscheck.py](crosscheck.py) compares the two vertex enumerations on \(1\le m\le4,1\le h\le6\) and checks 84 plans. [Section 7](proof.md) gives the correctness arguments.
* [lean/check.sh](lean/check.sh) rebuilds with Lean 4.33.1 and the installed Mathlib. All eight axiom reports list only `propext`, `Classical.choice`, `Quot.sound`. The general theorem does not depend on the example computations. The executable search and its rational arithmetic are separate from the kernel proofs.

## Scope

An optimal infinite word exists by a diagonal argument. The effective algorithm gives additive approximations. Exact generic optimality, exact eventual periodicity at the optimum and polynomial running time are not claimed. The prior-work check (unpublished note) found no matching theorem within its coverage. The [special case](base/proof.md) supplied the idea of testing residual capacity.
