# DONE

The success rule in [TARGET.md](TARGET.md) is met by [the all-size proof](proof.md).

* The system retains the same centers and masses in both forces and all the distance equations. The isomorphism on the open set after adjoining square roots gives a finite free étale map of rank $2^n$.
* The compactification has no common curve. Its local boundary ideals are $(s,q)$ and $(q,t^3)$ in the respective charts, with every other boundary case excluded.
* The product intersection gives exactly $2^{n-2}(9n^2-n+4)$ after subtraction and division. All distinct noncentral real centers and positive masses satisfy the length hypotheses. The simple locus meets this real range.
* [A second proof](continuation.md) counts all limiting branches and proves generic simplicity. [Lean checks](lean/README.md) and [exact saturation](checks/README.md) supplement the proofs. A clean `./verify.sh` passed.

No additional case or conjecture blocks the target. The principal remaining verification opportunity is external review of the paper arguments, especially the geometrical identifications connecting the formalized pieces. The optional central-source extension and the unresolved real maximum are logically separate. The [prior-work screen](PRIOR_WORK.md) found no prior settlement of the target and cannot certify priority.
