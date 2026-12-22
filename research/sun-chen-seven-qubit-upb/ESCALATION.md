# Escalation

**DONE** for the existential milestone in item 1. Confidence is high. The same assignment works simultaneously across every requested cut and the kernel-checked theorem gives a sender isometry for each four-site block. The generic converse in the reverse direction has a separate rank proof.

**Harder follow-up.** Can the second assignment in `obstruction.json` be perfectly distinguished by finite-round two-way LOCC on $`1234\mid567`$? Both one-way directions are ruled out. I do not know how close this is.

**Best lead.** Look for a protocol with a first local filter followed by one-way discrimination in the opposite direction. For example split the four-qubit Gram $`A`$ into positive matrices $`H_t`$ summing to $`A`$. Each branch must satisfy $`(H_t)_{ij} B_{ij}=0`$ for distinct labels, where $`B`$ is the three-qubit Gram. Such a split is implementable by stacking factors and using the same span isometry as in the proof, measuring only the branch index. Try extra zeros in each $`H_t`$ so the surviving three-qubit Gram has a decomposition into positive blocks supported on sets that are now pairwise orthogonal on the four-qubit side. For fixed zero patterns and surviving sets these are linear constraints and positive semidefinite constraints. A feasible exact certificate would suffice. Failure of any chosen patterns would leave other protocols open.
