# One endemic level in a model with waning immunity and vaccination

**In short.** Some diseases stay in a population for ever, at a steady level. After an infection or a vaccination people are immune, but the immunity fades in steps. On each step they can be vaccinated again, more or less often. **Can the same disease, with the same rates, settle at two different levels?** In the model of Mohamed El Khalifi and Tom Britton (2023) the answer is no:

- **If the "effective reproduction number" is above 1, there is exactly one steady level with the disease.** (This is how many people one infected person infects on average, in a population that is vaccinated but still free of the disease.)
- **If it is 1 or less, there is none.**

This was **Conjecture 4.3** of the authors, for every number k > 2 of steps. It is proved here for all waning rates and all vaccination rates. It is only needed that people do not become harder to infect from step to step. The proof is short, and it is checked in Lean 4.

**What the authors had proved.** The same statement without vaccination, for every k (their Proposition 4.1), and with vaccination for k = 2 (their Proposition 4.2). **Close neighbour:** Sungwoo Kang ([Zenodo 24676856](https://doi.org/10.5281/zenodo.24676856), 30 November 2026, latest version [25528477](https://doi.org/10.5281/zenodo.25528477), 22 December 2026) studies another model of recurrent vaccination, where immunity fades along random curves. That paper proves that there is no endemic equilibrium at or below the threshold. Above it there is exactly one if people are vaccinated at a constant rate, or at fixed intervals (for these with a reservation that is stated there). It also has an example with three endemic equilibria. Its waning curves and infectious periods are much more general than here. But it covers the model here only if all vaccination rates are equal and there are no births and deaths. The theorem here needs births and deaths, so neither result contains the other.

This page is about the equations of a model. It says nothing about any real disease or vaccine, and it is not medical advice.

**An example you can check by hand.** Let immunity fade in k = 3 steps. The groups are

- $`r_0`$: fully immune,
- $`r_1`$: one third susceptible,
- $`r_2`$: two thirds susceptible,
- s: fully susceptible,
- i: infected.

In one unit of time a group loses its members at these rates (per person):

| | fades | is vaccinated, back to $`r_0`$ | dies | is infected | recovers, to $`r_0`$ |
|---|---:|---:|---:|---:|---:|
| $`r_0`$ | 6 | – | 1 | 0 | – |
| $`r_1`$ | 4 | 3 | 1 | λ/3 | – |
| $`r_2`$ | 1 | 4 | 1 | 2λ/3 | – |
| s | – | 1 | 1 | λ | – |
| i | – | – | 1 | – | 9 |

Everybody who dies is replaced by a newborn in s. The pressure of infection is λ = β · (infected share), and we take β = 27. The numbers are chosen for easy arithmetic, not for a real disease.

Now take 900 people: 300 in $`r_0`$, 200 in $`r_1`$, 100 in $`r_2`$, 200 in s and 100 infected. Then λ = 27/9 = 3, and every group gains as many people as it loses:

| | gains | loses |
|---|---|---|
| $`r_0`$ | 9·100 + 3·200 + 4·100 + 1·200 = 2100 | (6 + 1)·300 = 2100 |
| $`r_1`$ | 6·300 = 1800 | (4 + 3 + 1 + 1)·200 = 1800 |
| $`r_2`$ | 4·200 = 800 | (1 + 4 + 1 + 2)·100 = 800 |
| s | 1·900 + 1·100 = 1000 | (1 + 1 + 3)·200 = 1000 |
| i | 1·200 + 2·100 + 3·200 = 1000 | (9 + 1)·100 = 1000 |

So this is a steady level. **Why is there no other one?** Suppose that the pressure λ is held fixed from outside, and wait until the population has settled. How many people does one infected person infect then?

| λ | 0 | 1 | 2 | **3** | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| new infections per infected person | 1.8 | 1.39 | 1.15 | **1** | 0.89 | 0.81 | 0.74 |

At a steady level this number must be exactly 1. It always goes down when λ goes up, so it is 1 only once. The value at λ = 0 is the effective reproduction number, here 1.8. With β = 15 the whole second row is multiplied by 15/27. Then it starts at 1 and falls, so the disease has no steady level.

> **Checking status (23 December 2026):** short hand proof, with exact computer tests, **and the theorem and the conjecture are proved in Lean 4** ([lean/](lean/README.md)). The notes behind this page were refereed once, by a separate AI session with its own programs. That session found no error in the mathematics. It corrected the source: the notes had used the preprint, where the case without vaccination was still a conjecture. It also gave a shorter proof. This is the proof used here. It was worked through again line by line when this page was written. The text of this page was then refereed by another separate AI session. That session went through the proof by hand, compared the Lean definitions with the equations of the paper, compiled the Lean file a second time, and counted the equilibria of 150 random models with its own program. It found no error in the mathematics. It corrected the account of earlier work and some small points. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** we found no earlier proof of Conjecture 4.3. The closest older paper, by Reluga, Medlock and Perelson (2008), treats many levels of immunity, but without vaccination and without births and deaths, see "What was known". No list of papers that cite the source was available. GitHub code and issues were searched by arXiv number and authors on the same day, with nothing found. See [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## The source

M. El Khalifi and T. Britton, *Extending susceptible-infectious-recovered-susceptible epidemics to allow for gradual waning of immunity*, [J. R. Soc. Interface 20 (2023) 20230042](https://doi.org/10.1098/rsif.2023.0042), with a supplement (preprint: arXiv 2211.09062). The authors compare a model where immunity is lost in one leap with models where it fades in k steps. In Section 4.6 they write:

> In the model with vaccination, we only proved that $`R_\eta>1`$ is a necessary and sufficient condition for the existence of a unique endemic equilibrium to the system (4.7) in the case k = 2. We conjecture this to any k > 2.

> Conjecture 4.3. For any k > 2, the $`\mathrm{SIR}^{(k)}\mathrm S`$ model with vaccination (4.7) has a unique endemic equilibrium $`E_v^{k,*}=(\bar s^\eta,\bar i^\eta,\bar r_0^\eta,\dots,\bar r_{k-1}^\eta)`$ if and only if $`R_\eta>1`$.

An endemic equilibrium is a constant solution of (4.7) with i > 0. The equations and the formula for $`R_\eta`$ are in [PROOF.md](PROOF.md).

**What stands.** Everything. The conjecture was right.

## What is proved

**Theorem.** Let k ≥ 1. Let the transmission rate β, the recovery rate γ, the birth and death rate μ and all waning rates be positive. Let all vaccination rates be ≥ 0; each step may have its own. Let the susceptibilities of $`r_1,\dots,r_{k-1}`$ lie between 0 and 1 and not go down from step to step. (In the paper they are 1/k, 2/k, ….) Then

- for $`R_\eta>1`$ the model (4.7) has exactly one endemic equilibrium, and all its shares are positive;
- for $`R_\eta\le1`$ it has none.

The proof is about one page. It is in [PROOF.md](PROOF.md).

## How the proof works

Fix the pressure of infection λ. The equations are then linear, and they have exactly one solution. Let F(λ) be its mean susceptibility. An endemic equilibrium is a λ > 0 with $`F(\lambda)=1/R_0`$, where $`R_0=\beta/(\gamma+\mu)`$. So one has to show that F strictly goes down. There is a formula,

```math
F(\lambda)=\frac{B+(1-B)\,g}{1+\lambda B/(\gamma+\mu)},\qquad g=\frac\mu{\mu+\eta_s+\lambda},
```

where B is the mean susceptibility on the way from $`r_0`$ through the steps up to s, after a recovery or a vaccination.

- **B does not go up with λ.** More infections thin out the late steps more than the early ones, and the late steps are the more susceptible ones. This is Chebyshev's sum inequality.
- **λB goes up.** This follows from a sum that telescopes.
- So the numerator does not go up, and the denominator goes up.

## What is not proved

- **Nothing about stability.** We do not show that the disease tends to this level in the course of time, whether nearby or from any start.
- **Vaccination at once** (infinite rates), as in the "rational" scheme of the paper, and vaccination of newborns are not covered by the statement.
- **Births and deaths are assumed,** μ > 0.
- **The order of the susceptibilities is needed.** If they may go down and up again along the steps, there can be exactly three endemic equilibria. An example with k = 3, found by computer and checked with exact arithmetic, is in Section 6 of PROOF.md. It is not a case of the paper.

## A small remark on the proof of Proposition 4.1

The proposition is right. Its proof in the supplement uses that a certain function is concave. For some rates it is not, for example for k = 3, μ = 1, γ = 1000 and the waning rates 1000, 1, 5. A short argument repairs the proof: a weaker property is enough, and it always holds. See Section 7 of PROOF.md.

## What was known, and by whom

- **El Khalifi and Britton (2023):** the model with vaccination, the formula for $`R_\eta`$, Propositions 4.1 and 4.2, and the conjecture. For k = 1, the classical model, they cite H. W. Hethcote (1976, and 1978 with vaccination). For similar models with several immunity states they cite T. C. Reluga, J. Medlock and A. S. Perelson (2008) and J. Heffernan and M. Keeling (2009).
- **Reluga, Medlock and Perelson (2008),** [*Backward bifurcations and multiple equilibria in epidemic models with structured immunity*](https://doi.org/10.1016/j.jtbi.2008.01.014), J. Theor. Biol. 252, 155–165: a general model in which immunity fades step by step and an infection can lead to different levels of immunity. They leave out births, deaths and vaccination. They show that several endemic equilibria can exist, and give two conditions under which there is only one. If everybody is fully immune after an infection, as here, their second condition (Theorem 3) is satisfied, by our reading. So for our model without vaccination and without births and deaths, uniqueness is contained in their paper. The case with vaccination is not.
- **Waning without steps and without vaccination:** they cite H. R. Thieme and J. Yang (2002) and H. Inaba (2001). Kang traces the uniqueness back to W. O. Kermack and A. G. McKendrick (1932).
- **F. Foutel-Rodier, A. Charpentier and H. Guérin,** [arXiv:2306.13633](https://arxiv.org/abs/2306.13633): a model with recurrent vaccination, without births and deaths. Their Proposition 4 gives uniqueness if the immunity of everybody fades along the same fixed curve, or in one leap at a random time. Their proof for a fixed curve uses an inequality of Chebyshev's type in a similar way, and so does Kang.
- **Sungwoo Kang (2026),** see above: Theorem 3 there is the case of a constant vaccination rate, for random curves that do not go down.

## Check it yourself

```sh
sh check.sh        # a few seconds, needs Python 3.9
```

Set `PYTHON` to choose an interpreter.

[check.py](check.py) works with exact fractions. It checks the example in the equations (4.7). For 240 random models with 1 to 6 steps it compares the formula for F and the printed formulas (4.8) to (4.11) with a direct solution of the equations, and it counts the endemic equilibria with Sturm's theorem, above, at and below the threshold. It also checks the example with three equilibria and the remark on concavity ([check.out](check.out)). The programs test finitely many cases. The theorem rests on the proof. The Lean file and how to compile it are in [lean/](lean/README.md).

## Not checked

- **Not seen:** the original texts of Hethcote (1976, 1978), Heffernan and Keeling (2009), Thieme and Yang (2002), Inaba (2001) and Kermack and McKendrick (1932), and a paper of Le, King and Magpantay (J. Math. Biol. 83, 2021, 61) that compares models of imperfect immunity.
- The conjecture and the equations were compared with the web version of the paper at PubMed Central, not with the PDF of the journal. The remark on Proposition 4.1 was compared with the page image of the supplement.

## Use of AI

The notes, the programs, the Lean proof, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite El Khalifi and Britton for the model and the conjecture.
