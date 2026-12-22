# Open questions

We state no new conjecture. These questions are left open by the [proof](proof.md). Notation is that of [README.md](README.md).

1. **Three or more partly observed channels at low cost.** For $`n\ge3`$ and $`0<c<\gamma^2`$, when only the selected channel is observed, what is the best policy among all policies, and what does it earn? Wang, Nazarathy and Taimre compare their two timer families by simulation, and cool-off does better there. We only know that staying is not optimal in this range.
2. **Its structure.** Can a best policy in question 1 always stay on a good channel, and when leaving a bad one, always choose the channel most likely to be good? If so, does the moment of leaving depend on the other channels as well?
3. **Different or unknown rates.** All channels here have the same known rates. We have no result without that.

**Evidence on question 2, not a proof.** The referee solved the case $`n=3`$ on a time grid for $`\gamma\in\{0.4,0.7\}`$ and four costs each, see [three_channels.py](audit-opus/three_channels.py). Six runs had $`c<\gamma^2`$ and two had $`c>\gamma^2`$, where the grid agreed that staying is best. It never paid to leave a good channel, and whenever leaving a bad one was best, the channel more likely to be good was the better choice. The grid was too coarse to say how the moment of leaving depends on the third channel.
