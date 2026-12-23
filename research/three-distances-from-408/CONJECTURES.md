# Open questions and observed patterns

Nothing on this page is proved, and nothing here is used in [proof.md](proof.md). These are observations of the AI agent that wrote the proof.

1. **Does every order from 17 on have a single circle?** We expect so. Evidence: it holds for all orders from 408, for 17 to 39, and for 41, 43, 243, 273, 289, 290, 306, 307, 323 to 326, 340 to 381 and 391 to 398. No order from 17 on is known to fail. The other 306 orders are open as far as we know. Our random search for a single row still finds examples up to order 43, but the time per row grows quickly: about three minutes for 43, and no row for 42, 49 or 53 in the time given. This says something about our search only.

2. **Is there a plan for every odd field order $`f\ge17`$ and all $`a\ge17`$, $`e\ge0`$ with $`a+e`$ even and $`a+e\le\min(39,f+1)`$?** Evidence: every pair we tried was found, for $`f=17`$, 19, 23, 25, 27, 31 and 37, and 17 pairs for $`f=243`$. (Three of these plans are not used in the proof and are not on this page.) For $`f=139`$ and $`f=307`$ our search found none in the time given, 20 minutes and one minute. Those searches were far from exhaustive.

3. **Do the permutations of Lemma 1 always have an even number of cycles when the field order is even?** Evidence: all those we made for orders 16, 32, 64, 128 and 256. We have no written proof. (The lemma is stated for odd orders. For even orders our search used a similar formula.)

4. **Switches by translation.** In characteristic 3, moving a coset of a 4-dimensional space over $`\mathbb F_3`$ by a translation gave one circle at order 243. We did not find how to do this for all powers of 3.

Orders 9 to 16 were not studied here. Four or more distances are discussed on the [companion page](../circular-designs-every-distance/CONJECTURES.md).
