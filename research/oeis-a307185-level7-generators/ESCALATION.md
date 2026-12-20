# DONE

The level-7 count is settled. Both derivations agree on the full fixed-point and sink table. The integer computation for the total also has a kernel-checked proof. The remaining separation between the written graph argument and the Lean arithmetic is a formalization boundary, with no missing step in the paper proof.

**Best lead for further work.** The inverse substitution in [proof.md §6](proof.md) allows arbitrary networks to be counted first. This bypasses the need to build representatives or compute the automorphism action on the sides of every generator. The integer equations in §8 are the route I would use for larger levels. They only involve partitions into powers of two and a triangular domain in the hybrid and leaf counts. For higher levels the list of allowed powers of two must grow with the domain.

**Natural harder question.** Determine an asymptotic equivalent for the number of unlabelled generators as the level tends to infinity. A useful first step would be to control the total contribution of nonidentity permutations of the hybrids relative to that of the identity in the fixed-point sum. The finite calculation here gives no asymptotic claim.
