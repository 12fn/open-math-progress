# A minimum size, or a slot? How many size limits can the best fishing rule need?

> **Checking status (24 December 2026): AI-generated, read by two AI referees, no human review.** An AI agent (Claude) wrote the proofs. One fresh AI referee (also Claude) read every proof and asked for corrections, which are applied. A second AI referee (also Claude) then derived every proof again from the corrected text, recomputed the main numbers with its own programs on our other machine, and asked for small corrections, which are applied too. It did not compare our quotations and constants with the source paper, and it did not run the full mode of `verify.sh`. A separate AI audit looked for prior work. **Nothing here is in Lean.**

**In the model studied here there is always a best rule with at most three switches between "leave the fish alone" and "fish at full rate". Three are needed only in the order leave, fish, leave, fish as the fish grow, and one explicit example needs all three.** We also give a simple test for when one minimum size is enough.

**This is about a mathematical model: one species, a constant natural death rate, a steady state. It is not advice about any real stock or any real rule.**

**Links:** [proofs](proof.md) · [the smooth birth formula](smooth-births.md) · [prior work and credit](PRIOR_WORK.md) · [open points](CONJECTURES.md) · [referee report, edited](audit/AUDIT.md)

## In plain words

Many fisheries have a *minimum landing size*: small fish must go back, larger ones may be kept. Another idea is a *slot*: protect the small fish and also the very large ones, because large fish lay many eggs. Which rule gives the largest catch in the long run?

Mark Opmeer studied this in a [model of 2025](https://doi.org/10.1371/journal.pone.0333087). It contains:

* **Growth that depends on food.** The more food there is, the larger the fish can get. The fish eat the food, so a large stock grows slowly.
* **Births.** Mature fish produce young in proportion to their weight. Immature fish produce none.
* **Death** at a constant natural rate, plus fishing.
* **A fishing rate** that may depend on the size of the fish, up to a highest rate.

The goal is the largest yield (weight per year) in a steady state. Opmeer proved that a best rule fishes each size either not at all or at the highest rate. The paper says: "We provided a partial mathematical analysis of the optimal control problem". Two things were left for analysis: how often the best rule switches between the two, and when it is a single minimum size. For plaice (a flatfish) the paper finds a single minimum size by computation.

## The answer

Follow one fish as it grows. A best rule can always be chosen as one of these, or as a shorter form of them:

| Rule | Switches |
|---|---|
| leave, fish (a minimum size) | 1 |
| leave, fish, leave (a slot) | 2 |
| leave, fish, leave, fish (a slot, and very large fish are caught again) | 3 |

If fish have a positive size at birth, the first "leave" can be missing. This holds for every choice of the constants for which the model has a steady state.

**What it covers.** The bound of three is proved if there is no age limit, or if there is a finite age limit and births replace all fish that die or reach it (births = $`n(0)`$ in the notation of the paper). **The paper's own problem with an age limit uses another balance**, births = $`n(0)-n(a_{\max})`$. For that one we prove only at most **four** switches. We found no case with four.

## An example that needs all three

Take a growth rate equal to the natural death rate, a highest fishing rate of 5 times the natural death rate, and maturity at 60% of the largest possible length. ($`k=1`$, $`\varphi=5`$, $`m=0.6`$, $`r=100`$, $`h=0.05`$, birth size 0, no age limit; the letters are explained [below](#exact-statements).) Sizes are shares of the largest possible length.

| Rule | Sizes | Yield (model units) |
|---|---|---|
| best rule | leave below 0.4192, fish up to 0.5265, leave up to 0.7153, fish above | 0.58372 |
| best single minimum size, full rate above it | fish above 0.5944 | 0.51977 |
| best single minimum size, any constant rate above it | fish above 0.3956 at rate 1.746 | 0.55288 |

The best rule catches some young fish, spares those around maturity, and catches the old ones. It yields 12.3% more than the best single size at full rate. Against a single size whose fishing rate may also be lowered, it yields 5.6% more.

Interval arithmetic, which keeps track of rounding errors, puts the best yield between 0.583719486 and 0.583719718. It also shows that every best rule in this example has all three switches. The two single-size rows are floating-point values.

## When is one minimum size enough?

There is a simple sufficient test ([Theorem 3](proof.md#3-when-is-one-minimum-size-best)). At a given amount of food, look only at the unfished stock. Count births by age until each fish has replaced itself. If the fish up to that age, weighted by what they eat, are on average at least as long as the length at maturity, then one minimum size is best, whatever the highest fishing rate is. (With a positive birth size, a small correction is added.)

* **A clean case.** If the growth rate equals the natural death rate ($`K=M`$), the birth size is 0 and there is no age limit, one minimum size is best whenever

```math
r\,m^4\le\frac{324}{175}.
```

  Here $`r`$ measures how many births the food can support, and $`m`$ is the length at maturity as a share of the largest length.
* **Plaice.** With the plaice values used in the paper, the test holds at every amount of food. So in this model one minimum size is best, for every highest fishing rate. This was checked by interval arithmetic.

**What the test does not cover.** It is sufficient, not necessary: one size can be best when the test fails. The plaice check with an age limit of 30 years is for births = $`n(0)`$, not for the balance in the paper. It is about the stated model, in which immature fish have no young. The numerics in the paper use a smooth formula instead (see [Limits](#limits)).

There is also an exact condition, at a given amount of food and with no age limit ([Theorem 2](proof.md#3-when-is-one-minimum-size-best)), and a simple condition under which *every* single size loses ([Theorem 5](proof.md#3-when-is-one-minimum-size-best)).

## Why three

Compare catching a fish now with leaving it in the water. For each age let $`W`$ be the value of catching now minus the value of waiting, weighted by the share of fish still alive. A best rule fishes where $`W>0`$ and does not where $`W<0`$. So we count how often $`W`$ changes sign.

The rate of change of $`W`$ has a simple form. At length $`x`$ it is $`-Sx^2\,G(x)`$, where $`S`$ is the share alive and

```math
G(x)=(1+3k)\,x-c-\begin{cases}0&\text{for immature fish}\\ p\,x&\text{for mature fish.}\end{cases}
```

$`G`$ collects what waiting costs and brings, per unit of food eaten. The constant $`c`$ depends on the amount of food and on what a unit of food is worth. The number $`p`$ is the value of a birth. Growth is what a fish eats minus its upkeep, and upkeep, deaths and births are all proportional to weight. That is why $`G`$ consists of **two straight lines**, one for immature and one for mature fish. Extended to $`x=0`$, both start at the same point $`-c`$.

* If $`c>0`$, each line starts below zero, so it can go from minus to plus once. There are two lines, and at maturity $`G`$ can drop back below zero. That gives at most minus, plus, minus, plus: three changes.
* If $`c\le0`$, the first line is positive throughout, and the second can only go from plus to minus: at most one change.

$`W`$ ends at zero, or at a positive value if there is an age limit. Because of this its signs follow those of $`G`$, with at most one more plus at the end. In both cases this gives at most three changes. The drop at maturity is the reason for the third switch: from there on a living fish also produces young, so waiting is suddenly worth more.

With the balance used in the paper for a finite age limit, $`W`$ can end at a negative value. This allows one more change, hence four.

[Section 2 of the proofs](proof.md#2-the-number-of-switches) has the details, with the one coincidence in which the best rule is not unique.

## Other results

* **No upper limit on fishing.** That a best harvest can then be taken at no more than two ages is a classical kind of result, by Murphy and Smith (1991), Arditi and Dacorogna (1992), and Dacorogna, Weissbaum and Arditi (1994). What we add is about growing limits. The paper says that "it seems" that the switching length converges as the highest rate grows. We prove this under a condition: if the best harvest without a limit is unique and takes everything at one size, and the best rules for high rates are single sizes, those sizes converge to it. For the plaice values the limit lies between 0.44963 and 0.44973 of the largest length (no age limit, stated model).
* **Other growth laws.** The bound of three, the exact condition and the simple test hold for every growth law of the form $`w'=\alpha c-\beta w`$ (weight gain = food eaten minus upkeep), if weight per food eaten increases with age. The other theorems are not claimed there. The 1994 paper just named treats a general abstract problem. We have read only its abstract, and it could overlap with this. Without conditions on the shape of growth there is no bound at all.
* **How large the gain can be.** If growth is very slow compared with natural death, the best rule beats every single size by a factor of at least $`C/k`$, where $`k=K/M\to0`$ and the highest fishing rate, the maturity size, $`h`$ and the lifetime output of an unfished fish are fixed ([Theorem 9](proof.md#6-the-size-of-the-gain)). To keep the lifetime output fixed, the birth constant $`r`$ must grow enormously, so this is a mathematical limit and not a realistic stock. That one age limit can be much less profitable was known (Arditi and Dacorogna 1992). For plaice-like values there was no gain in these model runs.
* **Maturity size can work both ways.** In one certified example a single size is best for early maturity, not best for later maturity, and best again for still later maturity.
* **Two peaks.** In another certified example the best yield has two separate peaks as a function of the amount of food. So a search that climbs from one starting point can end at the wrong one.
* **The smooth birth formula** used in the numerics of the paper also gives at most three switches, with the same limits as above: [smooth-births.md](smooth-births.md).

## Exact statements

Time is measured in units of $`1/M`$ and length in units of the largest possible length. $`M`$ is the natural death rate, $`K`$ the growth rate of von Bertalanffy, and $`k=K/M`$. $`\varphi`$ is the highest fishing rate over $`M`$. $`m`$ is the length at maturity, $`x_b`$ the length at birth, $`r`$ the birth constant and $`h`$ the amount of food at which fish eat at half their full rate. The food level $`f\in(0,1)`$ is the rate at which fish eat, as a share of the full rate.

1. **Number of switches.** For all values of these constants for which a steady state exists, there is a best rule with rate zero or full and at most three switches, and three occur only as leave, fish, leave, fish. This is for no age limit, or a finite age limit with births = $`n(0)`$. (Theorem 1. Existence, and the fact that the rate is zero or full, are not new.)
2. **Exact condition.** At a given food level and with no age limit, one minimum size is best if and only if an explicit inequality between two integrals holds. (Theorem 2)
3. **Sufficient condition**, for every highest rate and every age limit with births = $`n(0)`$. (Theorem 3. Theorem 4 says which food level to test, for birth size 0 and no age limit.)
4. **Every single size loses** if there is no age limit, the unfished stock can more than replace itself at this food level, and another explicit inequality holds. (Theorem 5)

Without an age limit, Theorem 7 *assumes* that the integrals converge; it does not prove it.

## Credit

* **The model, and the proof that a best rule fishes at zero or full rate**, are due to [Mark Opmeer, *PLOS One* 20(9) (2025), e0333087](https://doi.org/10.1371/journal.pone.0333087), who found one switch numerically for plaice.
* **Two harvest ages without a limit on fishing**: [Murphy and Smith (1991)](https://doi.org/10.1016/0025-5564%2891%2990064-P), [Arditi and Dacorogna (1992)](https://doi.org/10.1016/0025-5564%2892%2990040-4), [Dacorogna, Weissbaum and Arditi (1994)](https://doi.org/10.1016/0025-5564%2894%2990039-6). **At most three harvest ages** in a linear model with juveniles, adults and one more constraint: [Busoni and Matucci (1997)](https://doi.org/10.1016/S0025-5564%2897%2900011-4).
* **When one threshold is best if recruitment does not respond to fishing**: [Wang (2026)](https://arxiv.org/abs/2606.25288), [Wang and Yu (2026)](https://arxiv.org/abs/2607.03790), [Yu, Wang and Liang (2026)](https://doi.org/10.1155/ijde/2523535).
* **Slots and minimum sizes compared by computation**: [Ahrens and others (2019)](https://doi.org/10.1101/738708). **A large first size for plaice**, by computation: [van Gemert and Andersen (2018)](https://doi.org/10.1093/icesjms/fsx236).
* **A rule with three jumps in another problem**, a herd without natural reproduction: [Hritonenko and Yatsenko (2009)](https://doi.org/10.1142/S0218339009003034).

We found no earlier proof of the bound of three, of the exact condition, or of the simple test. Several of these papers were read only as abstracts. See [PRIOR_WORK.md](PRIOR_WORK.md).

## Limits

* One species, constant natural death rate, steady state, no costs, no error in measuring fish, no fish lost after release. Real slot rules are chosen for many other reasons.
* **The smooth formula of the paper.** For its numerics the paper replaces the jump in births at maturity by a smooth formula. In that formula, fish well below maturity have half the births per weight of mature fish, not zero. Our bound of three covers it. Our tests for one minimum size do not. The numbers of Table 1 of the paper fit this formula: with it our program matches the printed ratios within 0.002; with the stated model it differs from them by up to 0.019.
* **Size rules and steady states.** A rule written in sizes can have more than one steady state. We take the best one. In the example each rule of the table has only one (floating-point check by the second referee).
* The examples are chosen to show what can happen. They are not fitted to any stock.
* The interval program `cert.cpp` assumes that the C library computes `exp` and `log` with a relative error below $`10^{-12}`$. This was tested, not proved.

## Running the checks

From this folder run `bash verify.sh`. It needs `g++` and Python 3 with numpy, scipy and mpmath, no network, and takes about three minutes. `bash verify.sh full` adds the larger batches and takes about eight minutes. The expected outputs are in [checks/out/](checks/out/).

| Program in `checks/` | What it checks |
|---|---|
| `cert.cpp` | By interval arithmetic: the example above and two maturity examples over all food levels, and the two peaks at three food levels. |
| `iv_checks.py` | Plaice, the middle maturity example, and the limit size for plaice, by a second interval program. |
| `check_thm5_all_food.py` | An example in which every single size loses at every food level. |
| `example_table.py` | The table above, by a program that shares no code with the others. |
| `check_lp.py`, `check_general.py` | Number of switches and the exact condition against linear programmes written from the definition. |
| `condcheck.cpp`, `check_hp.py` | The exact condition in random cases; disagreements are decided with 60 digits. |
| `check_thm.py`, `check_dz.cpp` | Theorems 3, 4 and 5, and the formula for the food level. |
| `simulate.cpp` | The whole population over time, with births and food; the yield settles at the computed value. |
| `smooth_check.py` | The smooth birth formula, with both balances. |
| `gain_table.cpp`, `mono_m.cpp`, `table_check.py`, `check_many.py`, `check_lp_food.py` | Tables and tests quoted in the text; only in full mode. |

`verify.sh` also alters seven statements or programs, and each altered version must be rejected. One step in `cert.cpp`, a power in a bound, cannot be tested this way. It rests on the argument on paper, and the program says so.

**Random tests of the exact condition.** We ran 80,000 random cases. In 989 of them the solver returned no number, so nothing was tested. In the other 79,011 there were 12 disagreements. All 12 were recomputed with 60 digits, and all agree with the theorem.
