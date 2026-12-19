# How the Lean statements represent A013927

The reference is [Strehler v1, §§1–2 and §5](https://arxiv.org/pdf/2612.11309v1). The development uses the Lean 4.33.1 toolchain pinned by `FC=~/lean/formal-conjectures`. It needs only `Std` from that installation. No Mathlib import or network fetch is required.

## Positions and moves

* The destination labelling of §1 applies the involution \(v\mapsto n+1-v\) to every card. Relabelling and exchanging cards commute. It also preserves whether two labels differ.
* In [Piles.lean](Piles.lean), `Board` is a list in left-to-right order. A `Pile` is a pair of natural numbers. The function `pair` sorts its arguments, preserving multiplicity. Piles made by `start`, `finish` and the changed part of every `Step` are sorted. Unchanged piles are copied. Therefore every board reached from `start n` is canonical. Natural-number labels need no further range predicate since the start contains exactly two copies of each label from 1 through \(n\) and a step only redistributes these same cards.
* `finish n` lists \([1,1],\ldots,[n,n]\) and `start n` reverses this list, as required after relabelling.
* `Step.here` exchanges arbitrary unequal cards \(x,y\) in the first two piles. Their companions \(z,w\) stay put. Sorting the source as well as the result lets either card in either pile be the selected one. The remaining list is unchanged. `Step.skip` places one unchanged pile in front of a step. Thus any physical move at boundary \(i\) is obtained by applying `skip` exactly \(i-1\) times to a `here` step, and every derivation gives such a move. There is no directional constraint. §2 excludes equal labels. Even if allowed, an equal-label swap has no effect on an unordered board and can be removed from any path.
* `Walk k s t` is the existence of exactly \(k\) successive steps, by the empty path and prepending a single step. `Optimal n k` asserts both existence at \(k\) and \(k\le m\) for **all** walks of length \(m\) between the required endpoints.

## Lower bound

* `sgn x y` is the sign of \(x-y\). `cross` sums all four signs between two piles. `against` sums these terms against a suffix. `pot 1` is the signed sum over distinct piles in Definition 1, doubled, plus the correction `bonus` described in [proof.md](../proof.md). Its first parameter tracks the physical pile index even when a prefix has been skipped.
* `unit_bound` controls a sign together with the correction for one companion. `local_drop` bounds the change inside the two-pile block. `conserved` and `preserves` handle comparisons to the right and left, respectively. `step_bound` and `lower` give a bound of six per step and telescope over a walk.
* `sufficient` combines that inequality with a verified potential difference of \(6k\), an accepted list and its length. Its proof of minimality uses the unrestricted relation `Step`.

## Finite checks

* `act` takes a zero-based boundary and reads two sorted adjacent pairs. It exchanges the left high and right low when the former is greater. `run` converts each one-based certificate entry to this index and propagates failure, including zero or out-of-range entries. `act_sound` and `run_sound` prove that each successful replay gives an actual walk. This restricted evaluator is used only for existence.
* [Cases.lean](Cases.lean) states `Piles.optimal24 : Optimal 24 376` and `Piles.optimal26 : Optimal 26 442`. For each, `decide +kernel` checks the literal length, the exact replay result and the endpoint potential difference. [render.py](render.py) lets a reader compare the literal inputs with the text certificates. The Lean proofs stand on their own.
* [Mutations.lean](Mutations.lean) uses the same kernel reduction to prove that replacing the last entry with 1 preserves each length but fails the required replay equality. The axiom reports for the two optimality proofs list only `propext`, `Classical.choice` and `Quot.sound`. The rejection proofs use only `propext`.

Run `FC=~/lean/formal-conjectures bash lean/check.sh` from the project directory. The script compiles the local modules in order and prints the axiom reports.
