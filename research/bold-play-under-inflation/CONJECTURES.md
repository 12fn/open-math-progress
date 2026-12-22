# Open question

**Question.** Is bold play optimal at every triple of the conjectured range with $`\beta\ge r`$ or $`(1-w)^2B(d)\ge w(2w-1)`$? A separate numerical search by the second referee over about 3,400 such triples found no failure. This is evidence only.

The two reconstructed rational examples both satisfy the proved open-set test. The pattern near one half and the scale of the threshold at fixed positive inflation are proved in proof.md. The finite evidence here consists of exactly those two parameter triples and the auxiliary arithmetic checks, reproducible with `python3 check.py`. Those programs use no grid of purportedly optimal parameters.

A global converse to the single-orbit obstruction would require more evidence. In particular, the crossing case of the dilation bound and the mixed overflow case use extra hypotheses. The examples only test failure, so they provide no evidence of sufficiency outside the proved regimes. The programs here do not test it.
