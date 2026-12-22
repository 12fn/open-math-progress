# Least side for unit dyadics in NoGo

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own NoGo engine, plus a web prior-work audit. **Re-checked on our other machine** by a separate AI session: its own NoGo engine gives exactly 2⁻ᵉ on the literal boards for e = 0–7, and the board-to-graph match holds for every e ≤ 600 and for e = 1024. The chain lemma for all n comes from the base result and was tested there only for n ≤ 6. The folding for every e is a paper argument. Not checked by any human.

**Prior work and verification (20 December 2026).** This sharpens our [earlier linear bound](../nogo-unbounded-denominators/README.md) (copy in `base/`). Small cases were known before: a reachable 5 × 5 position of value 1/2 ([Sensei's Library, Numbers in Gone](https://senseis.xmp.net/?NumbersInGone)), and reports of 1/4 and 1/8 on Go boards. Reachability of equal-count positions is due to [Burke, Davies and Tennenhouse](https://arxiv.org/abs/2611.33127). [Huntemann](https://arxiv.org/abs/1908.10182) realizes all dyadics in strong placement games, but with no embedding into NoGo boards. We found no board-size bound for general e. An independent [Opus referee](audit-opus/AUDIT.md) checked the lower-bound descent lemma line by line (it yields an actual follower equal to 2⁻ⁱ). With its own literal-board NoGo engine it confirmed G − 2⁻ᵉ = 0 for e = 0–6. It also checked the component decomposition exactly for every e ≤ 140 and sampled values up to 1024, and replayed Black-first reachability for sides up to 110. The geometry for all e is a paper proof that is machine-checked only on that range. The constants (1 against 53) are far apart. `verify.sh` needs `~/.elan/bin` on PATH for the Lean step. Unpublished.

**DONE.** Let $s(e)$ be the minimum side of a legal square NoGo position with equal stone counts, reachable from empty by alternating play with Black first, whose exact normal-play game value is $2^{-e}$. For every integer $e\ge1$,
```math
\boxed{\quad\lceil\sqrt{e+4}\rceil\ \le\ s(e) \le\ \lceil\sqrt{53(e-1)}\rceil+21\quad}.
```
Thus $s(e)=\Theta(\sqrt e)$. The lower bound also holds at $e=0$, where a [4 by 4 board](cert/e0.json) suffices.

## Proof summary

**Lower bound.** A game equal to $2^{-(i+1)}$ has a proper follower equal to $2^{-i}$. The proof follows the failed order comparisons until both inequalities hold. It works even if the intermediate games are not numbers. Iterating gives at least $e$ placements to reach value 1, which admits another placement. At least one liberty remains. Thus the board starts with at least $e+2$ vacancies. The empty board is color symmetric, so a balanced positive position also needs at least two stones.

**Upper bound.** The [base chain lemma](base/proof.md) gives a graph game $P_n$ worth $1/2-2^{-(n+1)}$. A group with just two liberties can force a conflict between two moves even when the group bends around the end of a row. Five-row tiles use this to realize one continuous chain in alternating directions inside a square. Exchanging colors and adding a fixed three-vertex game worth $1/2$ gives $1/2-P_{e-1}=2^{-e}$. Two frozen corners keep the backgrounds live and let us balance the square with occupied rows. Stone deletion preserves legality, giving the alternating setup.

[proof.md](proof.md) specifies the tiles, turns, dimensions, count inequalities, small cases and verification arguments. Its only substantive imported game evaluation is equation (2) of [the base proof, §2](base/proof.md). The [base audit](base/audit-opus/AUDIT.md) concerns that earlier work. The new argument establishes the growth rate. Exact minima, an optimal leading constant and even existence of a limit for $s(e)/\sqrt e$ remain undetermined here.

## Evidence and reproduction

Run this command in the result directory.

~~~sh
sh verify.sh
~~~

The wrapper uses a user systemd scope, Python 3.10+ with the standard library, and Lean 4.33.1 with prebuilt Mathlib under the formal-conjectures checkout. FC defaults to `$HOME/lean/formal-conjectures`. The full run passed. It has no network or package installation step.

* [Lower.lean](lean/Lower.lean) proves the universal vacancy and area bounds and Black-first reachability of every balanced legal square. [Packing.lean](lean/Packing.lean) proves the universal size and padding inequalities from the tile counts for $e\ge2$. The four reported theorems use only propext, Classical.choice and Quot.sound. Geometry, correspondence of games and the imported chain induction remain paper proofs.
* [check.py](check.py) reconstructs the exact legal sets from the stones, including a check for higher-order conflicts. [tests.py](tests.py) checks every exponent from 0 through 128, compares the saved boards with the generator, and checks rejection of damaged inputs.
* [replay.py](replay.py) verifies the [first folded board](cert/e5.json) from the actual NoGo rules, replaying 1,200 setup placements and checking [19,919 strategy entries](cert/strategy.json). It proves both inequalities for $1/32$ independently of the chain formula.

| $e$ | Side constructed | Turns | Verification |
|---:|---:|---:|---|
| [5](cert/e5.json) | 35 | 1 | Direct game order and graph |
| [10](cert/e10.json) | 42 | 2 | Graph |
| [128](cert/e128.json) | 104 | 10 | Graph |
| [1024](cert/e1024.json) | 254 | 34 | Graph |

To print a board, pass the exponent to [construct.py](construct.py). The example below prints a square worth $1/1024$. To regenerate the saved boards and strategy, use the second command. Regeneration matched byte for byte.

~~~sh
python3 -B construct.py 10
systemd-run --user --scope -q -p MemoryMax=8G python3 -B generate.py
~~~

The [prior-work check](PRIOR.md) found no settlement in the sources checked. OpenAlex rate-limited the survey's citing-work list. No priority claim is made. See [ESCALATION.md](ESCALATION.md) and [CONJECTURES.md](CONJECTURES.md).
