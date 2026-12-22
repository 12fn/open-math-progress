# Open questions

We state no new conjecture. These questions are left open by the [proof](proof.md). We make no prediction about the answers.

1. **Without nested coupling.** Theorem 2 assumes that extra transmitters can be coupled so that they only remove successes. Take arbitrary reception laws on $`N\ge3`$ users, independent between slots, with independent Bernoulli arrivals and fixed positive access probabilities, and assume that the network can get from every state to every other state. Do marginals through order $`N-1`$ still determine the closure of the stable rates strictly between 0 and 1? In other words, can a change of the $`N`$-user interaction alone change the region?

   What is known: order $`N-2`$ is not enough, by Theorem 2. If any set of users is kept permanently busy, the remaining queues behave in the same way for two laws that agree through order $`N-1`$, and so do the mean service rates of the busy users. Our proof that these data decide stability uses the coupling twice, to show that the test keeps finding stable subsystems and to compare networks with different arrival rates. Both comparisons are lost without it.

2. **The exact limit in the example.** In channel C with arrival rates $`1/4`$ for users 1 and 2, the third queue is stable up to a rate that is numerically $`0.2253808`$. We prove only that it is more than $`17/80=0.2125`$. Is there a closed formula?
