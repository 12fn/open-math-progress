# Open questions and patterns

*AI-generated, no human review.* **Nothing in the numbered list is proved.** Each item says what the evidence is. Notation as in [proof.md](proof.md): $`F`$ is formula (7), $`\beta`$ the exact multiplier.

1. **The critical $`\alpha`$.** Let $`a(n)`$ be the largest $`\alpha`$ at which formula (7) fails for $`n`$. The supremum of $`a(n)`$ over even $`n`$ is 0.00444643960, at $`n=10774`$, and over odd $`n\ge5`$ it is 0.00459611449, at $`n=11975`$.

   Evidence: these two numbers and their positions were computed by the referee, not checked again. Proved are the upper ends 0.0044466 and 0.0045963 (Theorem 1) and failures at 0.00444621 ($`n=10772`$) and 0.00459591 ($`n=11973`$), so only the seventh decimal and the position are open.

2. **The bad $`\alpha`$ form an interval, up to small atoms.** For each large $`n`$ the $`\alpha`$ at which (7) fails fill an interval, except near the jumps of the risk.

   Evidence: only the runs of `ranges.py` and `allalpha.py`. It was not tested systematically. At $`n=352`$ the bad set looks like one tiny interval near $`\alpha=2.1\cdot10^{-10}`$: of the values $`s/\sqrt t`$ between 5 and 8 only $`51/\sqrt{77}`$ violates the bound.

3. **The bad $`n`$ for a fixed $`\alpha`$ form an interval, up to effects at the edges.**

   Evidence: for $`\alpha=0.002`$ and $`0.001`$ only the first and the last failing $`n`$ are certified. Both are below the range of the source's table. Gaps near the ends are to be expected, because the walk is discrete, and there is one: at $`\alpha=0.002`$ formula (7) fails for $`n=2352`$ and $`2354`$ and holds for $`n=2356`$ (`gap2356.py`). Gaps elsewhere were not looked for.

4. **The limit in Theorem 3 is reached slowly.** The theorem proves $`\ln N(\alpha)/z_\alpha\to4`$, where $`N(\alpha)`$ is the last failing $`n`$. Computed: $`\ln(80743)/2.878=3.93`$ at $`\alpha=0.002`$ and $`\ln(210576)/3.090=3.97`$ at $`\alpha=0.001`$. That these are already near 4 may be partly accident. The correction terms are not worked out.

**A question.** Is there a formula as simple as (7) or $`G`$ that is an upper bound for every $`n`$ and every $`\alpha\le1/2`$, and stays within a few percent of $`\beta`$ also at very small $`\alpha`$?
