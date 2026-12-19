# Referee audit of the multinomial Sidon upper bounds

**SOUND**

The supplied proof (not included) and replay exclude sizes **97, 120, 135 and 161** at orders 17 through 20. Together with the checked witnesses this gives **96, 119, 134 and 160**, respectively. I found one low-severity input-validation issue with no effect on these results.

My independent exact search reproduced the maxima for **17, 18 and 19** using only the generated values. I also verified **all four** profiles with a second implementation. At 20 both complete checks used the supplied profile. The extra search at 20 without a profile was stopped before completion.

I checked [Huber, arXiv:2608.02667v2, §§1–2](https://arxiv.org/pdf/2608.02667v2#page=2) and [Question 14.3, p. 22](https://arxiv.org/pdf/2608.02667v2#page=22). The ground set consists of distinct integer values. Each unordered pair, including a repeated element, contributes one sum. The scope here is the numerical upper bounds. The replay also ran the supplied lower checks. I did not audit priority claims or rerun Lean.

## Supplied proof and replay

The audited inputs are frozen in replay/ (not included), with [SHA-256 hashes](inputs.sha256). I ran the unchanged four-worker verify.sh (not included) in that copy. The [complete log](replay.log) timestamps output using a monotonic clock. Per-order seconds are differences between the “Checking” and “OK” lines, including process startup. These are wall times under concurrent load.

| Order | Values | Verified upper | Excluded size | Steps accepted | Wall seconds |
|---:|---:|---:|---:|---:|---:|
| 17 | 193 | 96 | 97 | 97 | 1.512 |
| 18 | 243 | 119 | 120 | 120 | 15.130 |
| 19 | 296 | 134 | 135 | 135 | 788.725 |
| 20 | 366 | 160 | 161 | 161 | 1,712.845 |

The full script exited 0 in 2,520.51 s including compilation and auxiliary checks. GNU time reported 6,951.58 s user, 1.03 s system and 184,624 KiB peak RSS. The original files and copy passed the same [hash checks](integrity.log) after replay.

The table comparison, instance statistics, lower witnesses and all supplied mutation tests passed. The parallel driver includes the serial checker's search implementation. I also tested both drivers directly on small instances.

### Why the pruning is valid

* **Universe.** In check_upper.cpp, lines 19–37 (not included), increasing total within each part-size pass allows the part to repeat. Removing one largest part gives the induction for completeness. A product of factorials for total $t$ divides $t!$ by integrality of the multinomial coefficient. Thus products fit, the quotients are exact and distinct, and reversing denominator order gives increasing coefficients. Even $2\cdot20!=4{,}865{,}804{,}016{,}353{,}280{,}000<2^{64}$.
* **Quantifiers.** Let $b_j$ be the first length assigned bound $j$, with $b_0=0$ and $b_{U+1}=N+1$. The proposition for $j$ says every Sidon $j$-set needs at least $b_j$ positions. It makes no existence claim. Since the property is hereditary, these propositions imply every listed upper bound, even with slack.
* **Two different lower endpoints.** At step $k$, a counterexample has largest zero-based index $x\le b_k-2$. Its other $k-1$ vertices fit in the first $x$ positions, so $x\ge b_{k-1}$. Once some vertices have been fixed, the remaining $j<k$ vertices below exclusive end $e$ have largest index in $b_j-1,e)$. The code uses precisely these ranges in [lines 91–117 (not included). For $k=1$ the top lower endpoint is zero. Completion at count one occurs only after testing the candidate. Every counterexample would survive on its own descending path. The call with $N+1$ proves exclusion on the whole universe.
* **Empty final searches.** All four profiles have $b_U=N$. The final top range is $[N,N)$, correctly empty. Any $(U+1)$-set would leave $U$ elements inside the first $N-1$ after dropping its largest, contradicting the preceding claim. For example, at order 20 the last plateau bounds the first 363 values by 157. The remaining three positions can add at most three. The [profile check](profiles.log) counts the nonempty top ranges.
* **Parallel implications.** In check_parallel.cpp, lines 14–53 (not included), the worker assigned step $k$ gets exactly $b_0,\ldots,b_{k-1}$ as hypotheses and $b_k$ as the tested length. The arrays of values and thresholds are read-only during the search. Each worker has its own mutable state. Atomic assignment is unique on success, exceptions propagate through the futures, and acceptance requires all $U+1$ steps. Logical induction orders the implications even if execution finishes out of order.

### Could a legitimate branch be discarded?

In lines 39–86 (not included) each repeated positive difference gives an equality $v_x+v_b=v_a+v_y$, with $x<a$, $x<y$ and $b>\max(a,y)$. The case $a=y$ accounts for doubles. Every equal-sum collision can be oriented as outer versus inner terms this way. If $a>y$, exchanging the inner indices gives the same support via $v_a-v_x=v_b-v_y$. Dropping that duplicate for a long span is safe.

At trial $x$, bit zero denotes $x+1$, and bit 63 denotes $x+64$. A skipped vertex shifts in zero. Descent after retaining a vertex shifts in one. The intersection of eight lookup words keeps a column exactly when every required byte is contained. Unused columns stay zero, repeated indices need only one bit, and surplus masks are tested individually. All shift counts are below 64. The long-span tests use the full selection array, including for vertices beyond the rolling word. Failed descent restores the flag, and success ends the exclusion with rejection. Thus a failed search leaves no stale flag for later searches. Signed loop counters are small throughout. The supplied table test (not included) also compares the reconstructed filters to direct sums.

## Independent computation

[enumerate.py](enumerate.py) puts a cut or no cut into each of the $n-1$ gaps between units. This covers all ordered compositions. Sorting a composition preserves its denominator, and a set removes duplicate quotients. I used Python integers and checked each division remainder. [dump.cpp](dump.cpp) only serves the subsequent comparison. All four sorted value lists matched the checker byte for byte. The last two columns count distinct supports before any redundancy removal, obtained by comparing every pair of representations of each sum. See [values.log](values.log).

| Order | Compositions | Partitions | Values | Triples | Quadruples |
|---:|---:|---:|---:|---:|---:|
| 17 | 65,536 | 297 | 193 | 478 | 3,737 |
| 18 | 131,072 | 385 | 243 | 656 | 5,755 |
| 19 | 262,144 | 490 | 296 | 901 | 8,867 |
| 20 | 524,288 | 627 | 366 | 1,259 | 13,575 |

### Exact search without a supplied profile

[cover.cpp](cover.cpp) takes just the generated list of integers. It has no input for the expected answer, witness, profile or collision data. Both methods exploit the fact that a Sidon set restricts to a Sidon set on each initial segment. The implementation solves a minimum deletion problem on a reduced hypergraph by binary branching with forced deletions. It computes its own exact optima on the reduced instances.

1. Sort all pairs including doubles by their sum. For any two distinct pairs in the same group, make a hyperedge of their distinct endpoints. A set of deletions leaves a Sidon set exactly when it hits every edge.
2. Remove redundant supersets. Force deletion for a singleton. Retain an isolated vertex. If all incident edges of $i$ share another vertex $h$, some optimum retains $i$. A cover deleting $i$ can exchange it for $h$, or just drop $i$ if $h$ is already deleted. Remove hit edges and erase retained vertices from surviving edges. These reductions preserve the optimum with the fixed deletions charged separately. The resulting prefixes are local to the reduced problem.
3. Let $D(m)$ be the minimum deletions hitting all edges contained in the first $m$ remaining vertices. Starting from zero, $D(m-1)\le D(m)\le D(m-1)+1$ by restriction and by deleting the new vertex. Equality at the lower end requires retaining the new vertex. Search that case with budget $D(m-1)$. If exhausted, charge the extra deletion. A previously solved $D(t)$ is a lower bound for any completion with $t$ undecided low vertices, even when decisions above them introduce additional constraints.
4. Branch on retaining or deleting the current highest undecided rank. For each edge $y<x<\cdots$, retaining its second-smallest rank $x$ forces deletion of $y$ if every higher member was retained. This includes two-vertex edges after reductions. The force occurs before reaching $y$. Every full edge would therefore force its own smallest member out. Each forced deletion is charged once, and both decisions are explored when permitted. Only an exhausted budget, an established lower bound or a forced decision cuts off a branch.
5. The retained and forced masks are separate 128-bit rings. The constructor checks both $x-y<128$ and $\max(e)-x<128$ for every edge. At $x$, the previous occupant $x+128$ of the retained bit can no longer matter. Every pending force below the current rank lies within the next 127 positions and is cleared on processing. Thus the full span may exceed 128 without aliasing within either mask. No hashing or floating-point bounds enter the decision.

| Order and log | Reduced vertices | Minimum deletions | Maximum retained | Excluded | Branch calls | Wall seconds |
|---:|---:|---:|---:|---:|---:|---:|
| [17](run/17.log) | 180 | 97 | 96 | 97 | 562,931,894 | 10.98 |
| [18](run/18.log) | 229 | 124 | 119 | 120 | 4,631,076,459 | 98.16 |
| [19](run/19.log) | 286 | 162 | 134 | 135 | 269,746,935,492 | 4,361 |

The three completed searches exited 0. No deletions were forced during their initial reductions. Their reconstructed witnesses had 4,656, 7,140 and 9,045 distinct sums including doubles. The upper bounds follow from exhausting the cheaper deletion alternatives. A node in the logs is an entry to `branch`. The inner loop may process multiple deletions. [Log checks](consistency.log) reconcile the steps and call totals and independently recount the witnesses' sums.

The [optional order-20 search](run/20.log) also used only the generated values. After both certificate replays succeeded I [stopped](run/stop20.log) that run at 2,946.27 s. It had solved 179 of 351 reduced prefixes. The process was terminated by signal 15 and the shell returned 143, despite the final GNU time field showing zero. There was no OPTIMAL result. I use no partial result from that run for the order-20 conclusion.

### Additional replay with the audit solver

[forward.cpp](forward.cpp) uses the unreduced equal-sum hypergraph and explicitly consumes the supplied profile. This is a separate cross-check. Put $d_m=m-r_m$. If $d_m=d_{m-1}$, restriction proves the lower bound on deletions. If it increases, deleting vertex $m-1$ already costs at least $1+d_{m-1}$ in total. For the retain case, the program excludes a cover using only $d_{m-1}$ deletions. That call can read only $d_t$ with $t<m$. A final pass checks that every increase was tested. This verifies implications by prefix length using forward propagation on individual edges.

| Order and log | Deletion increases tested | Upper bound | Branch calls | Wall seconds |
|---:|---:|---:|---:|---:|
| [17](run/forward17.log) | 97 | 96 | 207,519,151 | 2.23 |
| [18](run/forward18.log) | 124 | 119 | 2,126,667,358 | 23.78 |
| [19](run/forward19.log) | 162 | 134 | 95,053,590,461 | 640.10 |
| [20](run/forward20.log) | 206 | 160 | 188,156,457,218 | 1,886.90 |

All four exited 0. The 206 increases in the deletion lower bound at order 20 count individual plateau positions. The supplied verifier instead groups its implications by cardinality. Its 161 steps are consistent with these 206 tests.

## Adversarial tests and issues

* [Small cases](small.log) compared the two supplied entry points to direct subset enumeration for all 2,222 possible zero-or-one increment sequences over orders 1 through 6. Each accepted 79 and rejected 2,143, exactly as expected. Each rejected eight additional malformed or inconsistent cases. The audit solver matched brute-force optima and produced valid witnesses on 215 small inputs.
* [Transition tests](transitions.log) called the actual `possible` loop on all 35,228 complete collision supports, 252 of span exactly 64 and 3,423 longer. Every complete support was blocked. All 102,390 single-removal tests agreed with direct sums, including when a smaller collision survived. Recursive trials on Sidon seeds compared against direct enumeration and checked state restoration on failure.
* [Rule tests](rules.log) compared the audit solver's cyclic masks with explicit full-rank Boolean arrays on the raw and reduced hypergraphs. All 106,119,168 force-bit comparisons passed with undefined-behavior sanitization enabled for that test.

**Low severity — permissive numeric input.** Both entry points accept order and target `3x` and the undelimited file `1+2+3` as order 3, target 3, profile $(1,2,3)$. The [test](small.py) reproduces this. `stoi` accepts a numeric prefix and formatted integer extraction accepts successive signs. This can hide a command-line typo or a formatting error. The mathematical test still applies to the parsed integers, and the output reports the parsed order and target. All actual invocations used decimal arguments and [profiles.py](profiles.py) confirmed one plain positive decimal integer per line, the correct counts and valid increments. For strict validation, check full argument consumption and require separators between entries.

I found no critical, high or medium severity issues. The results rely on correct execution of finite C++ searches, including compiler, runtime and hardware. These logs provide reproducible computations. They do not constitute a kernel-checked proof.

## Reproduction

The machine was AArch64 Linux with GCC 13.3.0, Python 3.12.3 and GNU time. I used Bash and kept temporary files under the audit directory. The commands below show the setup from the parent, followed by commands in `audit-astra/`. The copy and the logs already exist. To reuse the snapshot, omit the copy and manifest creation and verify the hashes in `replay/`. Save the logs before reusing the same output paths. The affinity numbers refer to this host. During order 20 I moved the four supplied workers from CPUs 5–8 to 9,13,14,19 due to contention. The other jobs shared 15–18. Once the supplied replay finished, I moved the order-20 cross-check from 15,18 to 9,15,18,19. The order-19 cross-check started on 13,14 and moved to 9,15,18,19 after order 20 finished. [Affinity changes](affinity.log) used `taskset -apc` on the corresponding processes and kept the audit within eight cores.

~~~bash
cd audit-astra
taskset -pc 15-18 $$
export TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1
ulimit -c 0
ulimit -v 2097152
mkdir replay
cp -r ../{certs,verify.sh,check_upper.cpp,check_parallel.cpp,check_tables.cpp,check_data.py,check_lower.py,mutate.py,proof.md} replay/
(cd replay && sha256sum *.{cpp,py,sh,md} certs/*) > inputs.sha256
(cd .. && sha256sum --check audit-astra/inputs.sha256)
taskset -c 5-8 python3 -B replay_run.py > replay.log 2>&1
~~~

[replay_run.py](replay_run.py) ran `/usr/bin/time -v bash verify.sh 4` in `replay/`. The following commands reproduce the independent runs. The final command is optional and includes the 9,000 s cap used before I interrupted that experiment. [check_values.sh](check_values.sh) runs `python3 -B enumerate.py 17 18 19 20`, then compiles the comparison program and uses `cmp`. Only the files named `valuesNN` go to the independent search. The 17 log was moved from `trial17.log` after completion. I ran the longer jobs concurrently. They can also be run sequentially.

~~~bash
bash check_values.sh > values.log 2>&1
g++ -std=c++17 -O3 -mcpu=native -Wall -Wextra cover.cpp -o cover
/usr/bin/time -v ./cover values17 > trial17.log 2>&1
mkdir -p run
cp cover.cpp cover run/
sha256sum run/cover* values?? > run/manifests.sha256
mv trial17.log run/17.log
taskset -c 15 /usr/bin/time -v ./run/cover values18 > run/18.log 2>&1
taskset -c 16 /usr/bin/time -v ./run/cover values19 > run/19.log 2>&1
taskset -c 17 /usr/bin/time -v timeout 9000 ./run/cover values20 > run/20.log 2>&1
~~~

These commands reproduce the additional checks. [build_forward.sh](build_forward.sh) extracts the audit solver preceding its `main` into `core.hpp`. [tests.sh](tests.sh) rebuilds both supplied entry points for the small tests.

~~~bash
python3 -B profiles.py > profiles.log
bash tests.sh > small.log 2>&1
g++ -std=c++17 -O3 -mcpu=native -Wall -Wextra transitions.cpp -o transitions
./transitions > transitions.log
bash build_forward.sh
for n in 17 18 20; do
    OMP_NUM_THREADS=4 taskset -c 15,18 /usr/bin/time -v ./forward values$n replay/certs/$n.ub > run/forward$n.log 2>&1 || exit 1
done
OMP_NUM_THREADS=4 taskset -c 13,14 /usr/bin/time -v ./forward values19 replay/certs/19.ub > run/forward19.log 2>&1
g++ -std=c++17 -O2 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all rules.cpp -o rules
./rules > rules.log
python3 -B check_logs.py run/{17,18,19,forward17,forward18,forward19,forward20}.log > consistency.log
(cd replay && sha256sum -c ../inputs.sha256) > integrity.log
(cd .. && sha256sum -c audit-astra/inputs.sha256) >> integrity.log
sha256sum -c run/manifests.sha256 >> integrity.log
~~~
