# Open questions and conjectures

These are guesses, with the evidence we have. **None of them is proved.** The notation is that of [proof.md](proof.md). In particular $`Y=F_+/F_-`$, $`k=\beta L`$, and $`h=\beta x_2/p`$ is the rate at which a susceptible person of age $`a`$ is infected through one site. As everywhere on these pages, only solutions with a meaning count: $`F_+,F_*\ge 0`$, $`F_++F_*\le F`$ and $`0\le L\le n-1`$.

**C1. The statement of Leung and Diekmann holds without recovery for every real $`n\ge 2`$.**
Proved: $`n=2`$; $`n\ge 3`$ with $`\rho F\le\sigma+\mu`$; $`2<n<3`$ only with $`\rho F\le(\sigma+\mu)/10`$; $`n\ge 3\cdot10^{15}`$.
Evidence in the open range: [checks/check_thm9_count.py](checks/check_thm9_count.py) counts solutions from the definition for 210 random sets of rates with $`\rho F>\sigma+\mu`$ and $`n`$ between 3 and 201 (seeds 1 and 2). Of these, 209 have $`R_0>1`$. Each of them has exactly one solution.

**C2. Without recovery, $`T>0`$ at every nontrivial solution** ($`T`$ is defined in [section 9.5](proof.md)). This would prove C1.
Evidence: at the solutions found by the same program, $`T>0`$ each time.

**C3. Without recovery, for all rates and every $`(Y,k)`$, the rate $`h`$ does not decrease along the ray $`(Y,k)\to(tY,tk)`$.**
It is needed only at solutions, as a step towards $`T>0`$.
Proved: for $`\rho F_+\ge k`$; for all $`F_+`$ when $`\rho F\le\sigma+\mu`$; for $`\rho F_+<k\le\rho F`$; and for $`\rho F_+<k`$ at any rates up to the first maximum of $`h`$ in age, and at all ages when $`\sup h\le k/26`$.
Evidence: [checks/check_mono.py](checks/check_mono.py) saw no decrease in 800 random sets (seeds 1 and 2, 400 each), with 14 evaluations each. We know no exception.

**C4. The bifurcation at $`R_0=1`$ is forward for every $`\gamma\ge 0`$.**
Proved: $`\gamma=0`$ (Theorem 5).
Evidence: [checks/bifg.py](checks/bifg.py) evaluates the exact formula of section 7 at random rates, and the sign was the same every time: 2,815 threshold points with $`\gamma>0`$ (seeds 1 and 2, 3,000 random sets each).

**C5. The statement of Leung and Diekmann holds for $`\gamma>0`$ and every $`n\ge 2`$.**
Proved: existence for $`R_0>1`$, and the full statement for $`n=1`$. For very small $`\gamma`$, not quantified, uniqueness holds in the cases of section 10.
Evidence: we publish no search program for this case. One of the AI referees reports a search without a second solution ([report 1, section 6](audit/report-1.md)). It is weak evidence.

## What is false

Two tempting shortcuts do not work.

* **The comparison behind Theorem 3, for $`\gamma>0`$.** The largest eigenvalue of the comparison matrix can be above 1 at $`R_0=1`$, for example $`1.00214`$ for $`n=2`$ ([checks/check_remark.py](checks/check_remark.py)). So the proof that there is no steady infection for $`R_0\le 1`$ does not extend to $`\gamma>0`$. The statement itself may well extend.
* **Krasnoselskii's conditions for the $`L`$ component.** Both can fail ([section 8](proof.md), [checks/check_g2.py](checks/check_g2.py)).
