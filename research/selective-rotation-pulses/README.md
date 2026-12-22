# Is a constant pulse the fastest way to turn one spin and leave another alone?

> **Checking status (22 December 2026): AI-generated, read by one AI referee, no human review.** The proofs were written by an AI agent (OpenAI GPT-6.3 Astra, via Codex) and refereed in a separate session by an AI from another vendor (Anthropic Claude). The referee went through every step, tried to beat the claimed minimum numerically, found no error in the mathematics and asked for seven corrections to scope, credit and wording, all applied since. The referee has not read the corrected text. The referee also wrote [region.md](region.md) (Theorem 3). A second Claude session checked it and filled one gap. **Lean checks only part of this:** at the offset $`\Delta=1/5`$ and for all angles up to $`\pi/200`$, two explicit pulses beat every constant pulse. That one of them is the fastest of all is proved on paper only.

**Not for small angles.** A selective pulse rotates one spin by a chosen angle and brings a second spin, with a slightly different frequency, back exactly to where it started. Ansel, Glaser and Sugny conjectured in 2021 that the fastest such pulse always has constant strength. We show that this fails when the rotation angle is small. A pulse in two pieces, first full strength one way and then a constant strength the other way, can take less than half the time.

**Where the conjecture survives.** It fails only at small angles. For the usual angles of 90° and 180° a constant pulse is still the fastest, for every offset the conjecture covers. The largest angle at which it can fail is about 33.03°, and for most offsets the limit is much lower. We give the exact range, and the exact minimum time for every offset and every signed area of the pulse.

**Links:** [proofs of Theorems 1 and 2](proof.md) · [Theorem 3, the exact range](region.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [scope of the Lean proofs](lean/faithfulness.md) · [referee report](audit-opus/AUDIT.md)

## In plain words

Two spins feel the same control field. The field can be switched freely between $`-1`$ and $`+1`$. The first spin is *resonant*: the field simply turns it about the $`x`$ axis, and its total angle is the *signed area* of the pulse, that is, strength times time, with the sign of the field. The second spin has an *offset* $`\Delta`$. It also turns steadily about the $`z`$ axis, even without any field. Under a constant field it turns about a tilted axis.

We want the first spin to end up rotated by an angle $`\varphi`$ and the second to end up not rotated at all. The second spin comes back whenever it has made a whole number of full turns about its tilted axis.

A constant pulse does this with one full turn. If $`\varphi`$ is small, its field must be weak, because the area is small. A weak field hardly helps the second spin, which must complete its turn at about its own slow speed $`\Delta`$. This takes a time of about $`2\pi/\Delta`$.

The two-piece pulse makes **two** full turns, but fast ones. At full strength the second spin turns at speed $`\sqrt{1+\Delta^2}`$, which is much faster than $`\Delta`$. One turn is made with the field pushing forward, and one with the field pushing backward at a slightly lower strength. The two areas almost cancel, and what is left over is exactly $`\varphi`$. For small angles and small offsets, two fast turns take less time than one slow turn.

## A worked example

Take $`\Delta=1/5`$ and $`\varphi=\pi/300`$, which is 0.6°. The largest field strength is 1.

| Pulse | Pieces, in order | Total time |
|---|---|---:|
| fastest constant | field 0.000333 | 31.4159 |
| four pieces at full strength | +1 for 7.1800, −1 for 4.0332, then both again | 22.4263 |
| **two pieces, the true minimum** | +1 for 6.1612, then −0.95844 for 6.4174 | **12.5786** |

**Check of the two-piece pulse.** The first piece takes the second spin through an angle $`\sqrt{1+0.04}\cdot6.16117=6.28319=2\pi`$. The second takes it through $`\sqrt{0.95844^2+0.04}\cdot6.41742=2\pi`$. So the second spin is back after each piece. The signed area is $`6.16117-0.958438\cdot6.417418=0.010472=\pi/300`$, as required.

The numbers are rounded. The exact pulses are given by the formulas below. Rounded pulse lengths meet the goal only approximately.

## Exact statements

The source is Quentin Ansel, Steffen J. Glaser and Dominique Sugny, [*Selective and robust time-optimal rotations of spin systems*](https://doi.org/10.1088/1751-8121/abdba1), *Journal of Physics A: Mathematical and Theoretical* 54 (2021), 085204, [arXiv:2010.12454](https://arxiv.org/abs/2010.12454). Conjecture 1 on [p. 9 of arXiv v2](https://arxiv.org/pdf/2010.12454v2#page=9) reads

> Time-optimal selective transformations are given by singular trajectories of Pontryagin Hamiltonian.

The quotation and equation numbers are from arXiv v2. We have not compared them with the journal text.

**What "singular" means here.** By Proposition 1 of the paper, a wholly singular field is constant. Section 2.2 lists three separate types of solutions: singular trajectories (i), regular trajectories (ii), and "Any concatenation of both solutions" (iii). Section 3.1 supports the conjecture by arguing against mixed pulses: "We also prove the non-optimality of S−B and B−S controls" (p. 10), where B is a piece at full strength and S a singular piece. The conclusion of the paper restates the claim as "time-optimal selective controls are given by constant controls of amplitude $`|\omega_S|<\omega_0`$". Our two-piece pulse is of type B−S. It is therefore a counterexample and not an instance of the conjecture.

**The model.** We use the rotations of Eq. (2) of the paper and one real field $`u(t)`$ along $`x`$ with $`|u|\le1`$. The resonant spin must end at the rotation by $`\varphi`$ about $`x`$, and the spin with offset $`\Delta>0`$ must end at the identity rotation. So the signed area must be $`\varphi+2\pi j`$ for some integer $`j`$. We scale the field bound $`\omega_0`$ to 1. For general $`\omega_0`$ replace $`\Delta`$ by $`\Delta/\omega_0`$ and multiply times by $`1/\omega_0`$. The *selective range* of the paper is $`\Delta<\Delta_0`$, where $`\Delta_0=\sqrt{4\pi^2-\varphi^2}/\varphi`$. Define

```math
w=\sqrt{1+\Delta^2},\qquad L=\frac{2\pi}{w},\qquad \tau(r)=\frac{\sqrt{4\pi^2-r^2}}{\Delta}.
```

Here $`L`$ is the time of one full turn of the detuned spin at full strength, and $`\tau(r)`$ is the time of one full turn with constant field and signed area $`r`$.

**Theorem 1.** Let $`9/50\le\Delta\le21/100`$ and $`0<\varphi\le\pi/200`$. This lies in the selective range.

* The fastest constant pulse takes $`\tau(\varphi)`$, among all signed areas $`\varphi+2\pi j`$ and all numbers of turns.
* *Two pieces.* Use field $`+1`$ for time $`L`$, then field $`(\varphi-L)/\tau(\varphi-L)`$ for time $`\tau(\varphi-L)`$. The signed area is exactly $`\varphi`$. The total time $`T_*=L+\tau(\varphi-L)`$ is the minimum over all measurable fields.
* *Four pieces at full strength.* Let $`B=2\pi+\varphi`$, $`c=-\cos(wB/4)/\Delta^2`$ and $`T_4=4(2\pi-\arccos c)/w`$. Use field $`+1`$ for $`(T_4+B)/4`$ and $`-1`$ for $`(T_4-B)/4`$, twice in total. The signed area is $`2\pi+\varphi`$.
* The times satisfy $`T_*<T_4<\tau(\varphi)`$.

**Theorem 2.** Let $`\Delta>0`$, and prescribe the signed area $`A`$ exactly. Write $`|A|=mL+r`$ with an integer $`m\ge0`$ and $`0\le r<L`$. The minimum time is

```math
F(A)=\begin{cases}mL & \text{if } r=0,\\ \min\{\,mL+\tau(r),\ (m+1)L+\tau(L-r)\,\} & \text{if } 0<r<L.\end{cases}
```

The minimum time for the two rotations is the smallest $`F(\varphi+2\pi j)`$ over all integers $`j`$. In words: use full turns at full strength, and at most one turn at lower strength. Round the number of full-strength turns down or up, whichever is faster. For $`\pi\le|A|\le L`$ this formula already follows from published results. See [Credit](#credit).

**Theorem 3.** Let $`0<\varphi<L`$, which is the selective range. A constant pulse is optimal for the two rotations **except** when

```math
0<\varphi<\min\Big\{\,2\pi\Big(1-\frac1w\Big),\ \ \frac{\pi(1-\sqrt3\,\Delta)}{w}\,\Big\}.
```

In this range the minimum is $`L+\tau(L-\varphi)`$, attained by the two-piece pulse. The range is empty for $`\Delta\ge1/\sqrt3\approx0.577`$. The bound on $`\varphi`$ is largest at $`\Delta=4\sqrt2-3\sqrt3\approx0.461`$, where it is $`\pi(1-\sqrt{2/3})\approx33.03^\circ`$.

| offset $`\Delta`$ | 0.05 | 0.1 | 0.2 | 0.3 | 0.4 | 0.461 | 0.5 | 0.55 | above 0.577 |
|---|---|---|---|---|---|---|---|---|---|
| constant loses below | 0.45° | 1.79° | 6.99° | 15.2° | 25.7° | 33.0° | 21.6° | 7.5° | never |

**One caution.** If the signed area is prescribed as exactly $`\varphi`$, as in the comparison of §3.1 of the paper, then the range in which the constant pulse loses is larger. The condition is then only $`\varphi<\pi(1-\sqrt3\,\Delta)/w`$. For $`\varphi=90^\circ`$ this holds when $`\Delta<0.2777`$. At such angles the same *rotation* is reached faster by a constant pulse that turns the other way, with area $`\varphi-2\pi`$, so the conjecture is not contradicted there. At 180° the constant pulse wins in both senses.

## Where the original argument breaks

* **Mixed pulses, Eqs. (37)–(40).** The paper compares a mixed pulse with the constant pulse and gives the singular piece the same strength $`\omega_S`$ as the constant pulse. But the singular piece may have a different strength, here even the opposite sign.
* **Four pieces, Eqs. (30)–(36).** Equations (34) and (35) require two cosines to vanish separately. Only a weighted sum of them has to vanish, and two nonzero terms can cancel.

The numerical tests in the paper are not affected. Figure 4 there fixes either $`\varphi=\pi`$ or $`\Delta=\sqrt3`$ (with field bound 1), and by Theorem 3 the constant pulse is optimal in both cases within the selective range.

## Credit

* **The question, the model, the constant pulse and both pulse patterns** are from Ansel, Glaser and Sugny. Equations (30) to (40) of their paper already contain the repeated pair of full-strength pieces and the mixed pulse whose pieces are full turns. They also argue there against both patterns and test the conjecture numerically. The same patterns are studied and rejected in [Quentin Ansel's 2018 thesis](https://theses.hal.science/tel-02015316), §5.4, and the conjecture is repeated in a [2022 talk](https://indico.math.cnrs.fr/event/7376/attachments/3218/4276/presentation_v2.pdf). What changes here is the choice of strengths and lengths within these patterns.
* **Part of Theorem 2 is known.** For $`\pi\le|A|\le L`$ the minimum follows from the distance formula of [Berestovskiĭ and Zubareva](https://doi.org/10.3103/S1055134416020012) (2016), together with the constant pulse of the source. The short derivation is in [PRIOR_WORK.md](PRIOR_WORK.md). It covers $`\varphi=\pi`$. When $`|A|`$ is a multiple of $`L`$, the formula is elementary. We found no earlier statement for the other areas, or of the general rule with full turns and rounding.
* **Full turns.** The idea of leaving an off-resonant spin unchanged by giving it whole turns is older. [Berman, Doolen and Tsifrinovich](https://arxiv.org/abs/quant-ph/9904105) call it the "$`2\pi k`$-method".
* **The first lead** for the four-piece pulse, with its extra full turn and the numbers of the example, came from an earlier AI literature search for this project. The two-piece pulse, the proofs and the Lean file are by the AI agent named above.

We found no earlier counterexample. Two sources stayed closed to us, the journal text and one full list of citing papers, so our search is incomplete and we do not claim to be first. See [PRIOR_WORK.md](PRIOR_WORK.md).

## Limits

* This is an idealised model: two spins, no relaxation, one real field, and a bound on its strength as the only limit on the hardware. Switching is instantaneous.
* Robustness is not considered. The paper treats robust pulses separately in §4, and we say nothing about that part. A two-piece pulse that is exact at one offset may do badly at nearby ones.
* The second spin must return exactly. We do not study approximate pulses, more than one detuned spin, or two control fields.
* This is a mathematical result. It is not advice for any scanner, any experiment or any medical use.

## What Lean proves and what it does not

Lean 4 with Mathlib checks this, for $`\Delta=1/5`$ and **every** angle $`0<\varphi\le\pi/200`$:

* the fastest constant pulse takes $`\tau(\varphi)`$, among all positive durations, all field strengths up to 1 and all windings;
* the two-piece pulse with signed area $`\varphi`$ and a four-piece pulse with signed area $`2\pi+\varphi`$ both meet the endpoint, and both are strictly faster than every constant pulse.

The Lean statements are about explicit unit quaternions, with an independent sign allowed for each spin. These parts are proved on paper only: the step from the differential equation to quaternions, the rectangle of offsets in Theorem 1, the formula for $`T_4`$, that the two-piece pulse is the fastest of all, Theorem 2 and Theorem 3. See [lean/faithfulness.md](lean/faithfulness.md).

## Running the checks

From this folder, run `bash verify.sh`. The first three programs need only Python 3.10 or later. Three more need numpy and scipy. The Lean step needs `lean` on the path (usually in `~/.elan/bin`) and a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) with a built Mathlib. Its place is read from the variable `FC`, and the default is `~/lean/formal-conjectures`. We used Lean 4.33.1. The script says which steps it skips. To use another Python, set `PYTHON`.

| Command | What it checks |
|---|---|
| `python3 checks/check.py` | The worked example with rigorous rational bounds: the four-piece pulse, the fastest constant and the two-piece time. That the two-piece time is the minimum relies on Theorem 2. |
| `python3 checks/mutate.py` | That six damaged certificates are rejected. |
| `python3 checks/region_check.py` | Theorem 3 against a list of all candidates from Theorem 2, at 16,376 points with 60 digits, and that four slightly wrong ranges are noticed. |
| `python3 recompute.py`, `steps.py`, `region.py` in `audit-opus/` | The referee's own recomputation of the example, random tests of the inequalities in the proofs, and Theorem 3 at 60,000 random points. Needs numpy and scipy. |
| `bash lean/check.sh` | Compiles the Lean file and compares the axioms used. Only `propext`, `Classical.choice` and `Quot.sound` occur. |
| `bash verify.sh` | All of the above. |

Two longer programs are not part of `verify.sh`. `audit-opus/optimise.py` and `checks/optimise_region.py` look for faster pulses from random starts, the first for Theorem 2 and the second for Theorem 3. Neither found one. They take several minutes, and their outputs are in the `.out` files next to them. All programs in `audit-opus/` use floating-point numbers, so they are tests and not proofs.
