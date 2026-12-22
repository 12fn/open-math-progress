# DONE

The [success rule](TARGET.md) is met. The [proof](proof.md) gives all \(h,d\) simultaneously for every fixed \(k\ge2\) with \(n^{O(k)}\) bit cost, including exact divisions, signed intermediates and index sizes. It proves the projection for rematching at most \(k\) edges through unrestricted intermediate matchings.

[distances.py](distances.py) implements the uniform algorithm. [Lean](lean/README.md) checked the weighted contraction algebra and the alternative aggregation under the paper's matching hypotheses. Independent insertion, exhaustive shortest paths and the separate [audit](audit.py) all passed. No further research step is required by the target. See [README.md](README.md) for scope and reproduction.
