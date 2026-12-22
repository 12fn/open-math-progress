# The Frankl–Ota–Tokushige bound fails from 30 parts on

> **Checking status (22 December 2026):** the failure at 30 and the small cases are computer-assisted proofs with exact arithmetic; the lower bound for all t is on paper. Nothing is checked in Lean. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which confirmed the example at 30, the small cases and the local lemma with its own programs and asked for wording changes. A second check on our other machine, by a fresh session of the same model family as the author, rebuilt the example at 30 from the text with two different exhaustive searches, re-proved the small cases with its own program and found no error; it asked for wording fixes, now made. **No human expert has reviewed it.**

Take a finite intersecting family of $k$-element sets that cannot be met by fewer than $t$ points. Split it into $t$ nonempty classes, and choose pairwise disjoint nonempty sets $X_1,\dots,X_t$ so that every member of class $i$ contains $X_i$. Let $b(t)$ be the least possible value of $\sum_i(k-|X_i|)$, over all such choices and all $k$. This is the definition in [Patkós, §1](https://arxiv.org/html/2610.28029v1#S1).

[Frankl, Ota and Tokushige (1998)](https://doi.org/10.1017/S096354839700326X) conjectured $`b(t)=\binom t2`$ for all $`t\ge2`$. **Balázs Patkós disproved this for large $`t`$** ([arXiv:2610.28029](https://arxiv.org/abs/2610.28029)), crediting the construction to ChatGPT 6.1Sol. Leaving out some parts of the construction already gives a failure at $`t=51`$. That is our calculation from Patkós's paper. **A public benchmark answer already gives a failure at $`t=40`$**: Claude-Fable-5.2, in [MathArena's December 2026 outputs, row 196](https://huggingface.co/datasets/MathArena/arxivmath-1026_outputs/viewer/default/train?row=196), notes in a side remark that the lines of $PG(3,3)$ give $`b(40)\le760<780`$. A failure at 40 gives one at every larger $t$, so what is new here starts at $t=30$ to $39$. Here we ask how early the conjecture fails.

## Results

1. **It fails for every $`t\ge30`$.** We give a family with $`b(30)\le433<435`$, valid for each $`k\ge48`$. A failure at $`t`$ gives a failure at every larger $`t`$, with $`k`$ large enough. This is computer-assisted: the last step, that no small set of labels leads to a cover of fewer than 30 points, is an exhaustive search. See [proof.md, §§1 and 8](proof.md).
2. **It holds for $`t\le5`$, so the first failure is between 6 and 30.** Frankl, Ota and Tokushige state the case $`t=5`$ but print one of its five cases. We give a complete computer-assisted proof of $`b(5)=10`$, and prove $`14\le b(6)\le15`$. See §6.
3. **An asymptotic lower bound.** $`b(t)\ge(1.60-o(1))\,t^{3/2}`$. Patkós proves the same order with constant $2/3^{3/4}\approx0.877$ and reports a further bound with constant 1.09, found by ChatGPT, without printing a proof. See §5, which also has explicit finite bounds.
4. **The limit of one proof method.** Patkós's construction assigns every pair of parts to an arc or to a shared label outside the cores. If the covering number is certified by weights on the labels, savings first appear at exactly 37 parts with rounded weights and at exactly 40 with unrounded weights. See §§2–3. The unrounded example at 40 is the $PG(3,3)$ one above, which was public first; the example at 37 and the proofs that nothing earlier works are ours. These numbers are thresholds of the method, not of the conjecture: the examples at 30, 33, 34, 35 and 36 fall outside it. We do not know whether pair assignments without such a certificate can do better.
5. **Other values.** $b(37)\le648$ and $b(40)\le741$. The second improves the public 760. See §§3, 4 and 7.

## Scope

- All lower bounds use nonempty $X_i$. The conjecture as printed in 1998 does not say that the $X_i$ are nonempty. Our examples have nonempty $X_i$, so they refute both versions.
- We do not claim that 30 is best possible, or that $b(6)=15$. Another MathArena answer (row 345, Gemini 4 Argon) claims $b(6)=15$ from a search, but we found no valid proof behind it: the same answer concludes that the conjecture holds for all $t$, which is false.
- By the 1998 theorem linking $b(t)$ to the maximum number of $t$-element covers, the related conjecture for that count also fails for every $t\ge30$. We rely on that theorem as published.
- Nothing here is checked in Lean.

## Prior work

* The conjecture and its disproof for large $t$ are due to the people named at the top. The 1998 paper proves $b(t)\ge 2^{-1/2}\lfloor(t-1)/2\rfloor^{3/2}$, and Patkós improves the constant.
* The failure at 40 is public in the benchmark answer linked above. That answer also proves a lower bound with leading constant $2/3$.
* The value $b(5)=10$ is stated by Frankl, Ota and Tokushige in 1996 and 1998. We add a written treatment of the four cases they do not print.
* We found no earlier claim of a failure below 40, of the thresholds 37 and 40 as sharp, of $b(6)\ge14$ with a proof, or of a constant as large as 1.60. The search of 22 December 2026 covered citing papers, Zenodo, DataCite, public model answers and AI-mathematics projects. OpenAlex and broad GitHub searches were rate-limited, so it cannot rule out earlier work.

## Checking it

`verify.sh` runs every check: the example at 30 ([check30.py](check30.py), [check30.cpp](check30.cpp)), the examples at 33 to 36, the designs at 37 and 40 ([check_design.py](check_design.py)), the small cases ([check_small.py](check_small.py), [check_six.cpp](check_six.cpp), [tight.cpp](tight.cpp)), the finite bounds ([finite.py](finite.py)) and the local lemma of §3 ([check_local.py](check_local.py)). It needs Python 3 and a C++20 compiler. The separate referee wrote different programs for the example at 30, the small cases and the local lemma, and they agree.

Open questions are in [CONJECTURES.md](CONJECTURES.md).
