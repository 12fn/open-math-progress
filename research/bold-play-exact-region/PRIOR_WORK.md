# Prior work and credit

This is a short version of a search made on 22 December 2026 by AI agents. No human expert has checked it. **We make no priority claim.** Notation is that of the [README](README.md).

## The question and what its authors proved

**Robert W. Chen, Larry A. Shepp, Yi-Ching Yao and Cun-Hui Zhang**, *On Optimality of Bold Play for Primitive Casinos in the Presence of Inflation*, *Journal of Applied Probability* 42 (2005), 121–137, [doi:10.1239/jap/1110381375](https://doi.org/10.1239/jap/1110381375), [open copy](https://faculty.wharton.upenn.edu/wp-content/uploads/2012/04/Optimality.pdf). We read this paper. It contains:

* the model (p. 122), the recursion for the bold probability, and the test by one changed bet (p. 123),
* the proof that bold play is best for $`w\le1/2`$ and $`r\le1`$ (Theorem 1),
* some special starting fortunes at which bold play is best also for $`w>1/2`$, namely $`b^n`$, and $`b^n+rb^{n+k}`$ for large enough $`k`$ (Theorem 2),
* upper and lower approximations of the best probability, with an error that shrinks geometrically (§4),
* the conjecture for $`1/2<w\le1/(1+r)`$ (§5, p. 137). The authors say there that they looked for a counterexample without success.

**Robert W. Chen, Larry A. Shepp and Alan Zame**, *A bold strategy is not always optimal in the presence of inflation*, *Journal of Applied Probability* 41 (2004), 587–592, [doi:10.1239/jap/1082999089](https://doi.org/10.1239/jap/1082999089). According to the 2005 paper, they showed that bold play is not best when $`r>1`$ and $`1/r\le\alpha<r`$, and conjectured that it is best for $`r<1`$.

**Our earlier page**, [bold play under inflation](../bold-play-under-inflation/README.md), has the counterexamples, the direction "the test fails, so bold play fails" for the whole range, and the other direction for part of the range.

## Which parts were known

| Part | Known before | Added here |
|---|---|---|
| Exact test | Failure when the test fails, and the converse on part of the range (earlier page) | The converse on the whole range |
| Switch and failure interval | A single switch for payouts near 1 (earlier page) | One switch for every payout and inflation with $`b<r`$, and the shape of the failure set in inflation |
| Size of the gain | **In part.** The 2005 approximations of the best probability also bound the gain, once the bold probability is subtracted | Explicit bounds that are linear in the distance from the switch |
| Optimal rule | **In part.** The method is close to known ones, see below | The details for this game |

**The bounds on the gain.** §4 of the 2005 paper gives $`L_n\le V\le R_n`$ with $`R_n-L_n\le(1+\alpha)^{-n}`$ in our range, where $`V`$ is the best probability. Subtracting the bold probability gives converging bounds on the gain at each fortune and on its supremum. The subtraction is our remark.

**The rule by upper limits.** Christopher D. Long, *Optimal gambling to reach a target in minimum expected time* (preprint, [15 December 2026](https://hexagonmath.org/pdf/2612.02341v2), Theorem 3 and §6), takes the upper limit of first stakes from finite tables and proves that the resulting rule is optimal. Our Theorem 7 uses the same idea. That paper treats favorable games and the expected time to reach a fixed target. In a general setting, Eugene A. Feinberg and Mark E. Lewis ([arXiv:1507.05125](https://arxiv.org/abs/1507.05125), Theorem 3.6) prove that limit points of optimal finite-horizon actions are optimal for discounted decision processes.

**The theorem without inflation.** Lester E. Dubins and Leonard J. Savage, *How to Gamble If You Must* (McGraw-Hill, 1965), proved that bold play is best without inflation at fair or worse odds. Our proof uses this theorem in the form recalled on p. 122 of the 2005 paper.

## Related work on other questions

* Robert Chen, [*Subfair "Red-and-Black" in the presence of inflation*](https://doi.org/10.1007/BF00533465) (1978), proves that bold play is best with inflation at even money. We know this from the 2005 paper.
* In another model the reward shrinks with time and the fortune does not. See [Chen (1977)](https://doi.org/10.1007/BF00535184), [Klugman (1977)](https://doi.org/10.1214/aos/1176343896) and [Chen and Zame (1979)](https://doi.org/10.1007/BF00535498).
* [Yao (2007)](https://doi.org/10.1239/jap/1175267173) limits the number of bets. [Yao and May-Ru Chen (2008)](https://doi.org/10.1239/jap/1214950356) let the parameters change with time. Neither settles the range here.
* Two preprints of December 2026, by [Long](https://hexagonmath.org/2612.02313v1) and by [Hughes](https://hexagonmath.org/2612.05579v1), concern even-money games with a house limit on bets.

## What we did not read

* **The full text of the 2004 paper.** We saw only its abstract and the account in the 2005 paper.
* **Robert Chen and Alan Zame, *Optimal strategies in the presence of inflation* (1980)**, item 18 on [Chen's list of publications](https://www.math.miami.edu/~igrigore/r_chen_public/research.html). We could not find the text. In their 1979 paper (p. 266, Remark 2) the same authors announce results on when bold play is and is not optimal in the inflation model, without giving the parameters. **So parts of this page may already be in the 1980 item.** That the 2005 paper still states the conjecture speaks against a complete answer there.
* **The book by Dubins and Savage.**

## Limits of the search

We looked at papers that cite the 2004 and 2005 papers, the authors' publication lists, preprint and data archives, and public trackers of solved problems. Many citing papers were seen only as titles or abstracts. OpenAlex and some publishers refused or limited our requests, and GitHub was not searched. No separate search was made for the [other timing rule](before-growth.md).
