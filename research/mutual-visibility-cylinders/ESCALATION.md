# DONE

Conjecture 2.6 is settled in full. I see no remaining mathematical gap. The argument for $t\ge18$ is uniform, and the Lean theorem reaches the definition in terms of shortest walks. The priority search has the limitations recorded in [PRIOR_WORK.md](PRIOR_WORK.md).

**Best lead.** The obstruction lemma in [proof.md](proof.md#2-a-monotone-path-lemma) is the most reusable part. Separation of obstacles forces any failure of monotone reachability to produce two obstacles on opposite boundary lines with an explicit displacement inequality. That reduces visibility to elementary spacing and interval checks.

**Natural harder question.** For which $s,u\ge2$ and $t\ge12$ is the bound
```math
\mu(P_s\square P_u\square C_t)\le\min\{3su,2ut,2st\}
```
attained? Fixing two coordinates forces shortest paths between points of the resulting fiber to stay in it, because any step in a fixed coordinate is extra. Counting at most three marks per cycle fiber and at most two per path fiber proves the bound. A construction must coordinate the markings on intersecting two-dimensional slices. I make no claim about sharpness or the prior status of this question.
