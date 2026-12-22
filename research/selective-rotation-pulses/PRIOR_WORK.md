# Prior work and credit

Checked 22 December 2026. We found no earlier counterexample to the conjecture and no announced attempt at one. This verdict is **uncertain**, for two reasons only: the publisher's site refused access to the journal text, and the full OpenAlex list of 20 citing works could not be read. Part of Theorem 2 follows from earlier work, as explained below. We make no priority claim.

## The source

Quentin Ansel, Steffen J. Glaser and Dominique Sugny, [*Selective and robust time-optimal rotations of spin systems*](https://doi.org/10.1088/1751-8121/abdba1), *Journal of Physics A: Mathematical and Theoretical* 54, no. 8 (2021), 085204, [arXiv:2010.12454](https://arxiv.org/abs/2010.12454). We read arXiv v1 and v2, not the journal text.

* **The constant pulse** and its time are in Eqs. (9)–(12), and the conjecture is on p. 9.
* **The four-piece pattern** is in [§3.1, Eqs. (30)–(36)](https://arxiv.org/pdf/2010.12454v2#page=12): two equal pairs of full-strength pieces, each pair a half turn of the detuned spin. The authors reject it because (34) and (35) ask for two cosines to vanish. We keep the pattern, let the two terms cancel instead, and use the signed area $`2\pi+\varphi`$.
* **The mixed pattern** is in Eqs. (37)–(40): a full-strength piece and a singular piece, each a whole number of turns. The authors reject it after giving the singular piece the same strength as the constant pulse. We let its strength be free.
* **Numerical work.** Figure 4 shows a numerical search at $`\varphi=\pi`$ and at $`\Delta=\sqrt3`$. It agrees with the constant pulse, and so do our theorems at these values.

**The same authors before and after.**

* Quentin Ansel's thesis, [*Optimal control of inhomogeneous spin ensembles: applications in NMR and quantum optics*](https://theses.hal.science/tel-02015316) (2018), §5.4, studies both patterns. Proposition 8 says that full-strength pulses with one, two or three switches do not improve on the constant pulse. Equations (5.36)–(5.40) treat the repeated pair, and margin note 47 treats a full-strength piece followed by a constant piece. There the constant piece again has the strength of the constant pulse it is compared with. The summary conjectures that the optimal solution is a constant pulse.
* A [2022 talk](https://indico.math.cnrs.fr/event/7376/attachments/3218/4276/presentation_v2.pdf) (slide 33) repeats the conjecture. Its Proposition 3 lists the patterns B−B, B−B−B, B−B−B−B, S−B, B−S−B and longer ones as not time-optimal in the selective case.

So both patterns are due to these authors. New here are the strengths and lengths that make them faster than every constant pulse, and the proof of the exact minimum.

## Which part of Theorem 2 was already known

Let $`L=2\pi/\sqrt{1+\Delta^2}`$. For **$`\pi\le|A|\le L`$** the minimum time is $`\sqrt{4\pi^2-A^2}/\Delta`$. This range is nonempty when $`\Delta\le\sqrt3`$. Here the lower bound follows from

> V. N. Berestovskiĭ and I. A. Zubareva, [*Sub-Riemannian distance in the Lie groups SU(2) and SO(3)*](https://doi.org/10.3103/S1055134416020012), *Siberian Advances in Mathematics* 26, no. 2 (2016), 77–89, [arXiv:1411.4718](https://arxiv.org/abs/1411.4718), Theorem 2(2) and Theorem 3(2).

They compute the length of the shortest path between two rotations when, at each moment, one may only turn about axes in a fixed plane of the moving frame. For a rotation by $`\theta\in[0,\pi]`$ about an axis perpendicular to that plane, the length is $`\sqrt{\theta(4\pi-\theta)}`$.

**The derivation.** Let $`U`$ be the rotation of the detuned spin, $`X`$ and $`Z`$ the generators of the rotations about $`x`$ and $`z`$, and $`a(t)=\int_0^t u`$. Put $`V=U^{-1}e^{aX}`$. From $`\dot U=(uX+\Delta Z)U`$ we get

```math
V^{-1}\dot V=-\Delta\,e^{-aX}Z\,e^{aX}.
```

The right side is a turn at speed $`\Delta`$ about an axis perpendicular to $`x`$. So $`V`$ is an allowed path of length $`\Delta T`$. It ends at $`V(T)=e^{AX}`$, because $`U(T)=I`$. For $`\pi\le|A|\le L`$ this is a rotation by $`\theta=2\pi-|A|\in[0,\pi]`$. Hence

```math
\Delta T\ \ge\ \sqrt{\theta(4\pi-\theta)}=\sqrt{4\pi^2-A^2}.
```

The constant pulse of the source attains this bound, and $`|A|\le L`$ says exactly that its field is at most 1. The bound depends only on the rotation $`e^{AX}`$, so the pulse is also fastest among all signed areas $`A+2\pi j`$. $`\square`$

We did not find this derivation in print. It covers $`\varphi=\pi`$ for every selective offset, and more generally the angles in part (b) of [Theorem 3](region.md) with $`\varphi\ge2\pi-L`$. There it confirms independently that a constant pulse is optimal.

**When $`|A|`$ is a multiple of $`L`$**, the bound $`T\ge|A|`$ is attained by turns at full strength. This is elementary.

**What we add** is the rest: all other signed areas, the proof that a fastest pulse can be built from full turns of the detuned spin, that at most one of them is below full strength, the choice between rounding down and up, and the exact range in which the conjecture fails. For these the distance formula is not enough, because it lets the axis change direction arbitrarily fast.

## Full turns as a tool

G. P. Berman, G. D. Doolen and V. I. Tsifrinovich, *Quantum computation as a dynamical process*, *Computer Physics Communications* 127 (2000), 91–99, [arXiv:quant-ph/9904105](https://arxiv.org/abs/quant-ph/9904105), choose the strength of a constant pulse so that an off-resonant spin makes $`k`$ full turns, Eqs. (39)–(42). They call this the "$`2\pi k`$-method" and refer to earlier papers of theirs. They do not combine pulses of opposite sign or ask for the shortest time.

## Related problems with other conditions

* **Selective transfer of a state.** L. Van Damme, Q. Ansel, S. J. Glaser and D. Sugny, [*Time-optimal selective pulses of two uncoupled spin-1/2 particles*](https://doi.org/10.1103/PhysRevA.98.043421), *Physical Review A* 98 (2018), 043421, [arXiv:1810.07134](https://arxiv.org/abs/1810.07134). They find optimal pulses with regular and singular pieces. Only the final direction of each spin is prescribed, not the whole rotation. See also Quentin Ansel, Etienne Dionis and Dominique Sugny, [arXiv:2306.10735](https://arxiv.org/abs/2306.10735).
* **Two spins with different couplings to the field.** Yunlan Ji, Ji Bian, Min Jiang, Domenico D'Alessandro and Xinhua Peng, [arXiv:1810.07905](https://arxiv.org/abs/1810.07905), use a field with three components.
* **Two control fields.** Tian-Ming Zhang, Re-Bing Wu, Fei-Hao Zhang, Tzyh-Jong Tarn and Gui-Lu Long, [arXiv:1607.03213](https://arxiv.org/abs/1607.03213), compute selective pulses numerically.
* **Very short pulses with waiting times.** Mark D. Bowdrey and Jonathan A. Jones, [arXiv:quant-ph/0606220](https://arxiv.org/abs/quant-ph/0606220).
* **Robustness against offset errors.** Shingo Kukita, Haruki Kiya and Yasushi Kondo, [arXiv:2405.11170](https://arxiv.org/abs/2405.11170).
* **Shortest paths of bounded curvature on a sphere** (Dubins paths). Linhong Li, Qi Feng, Yangang Liang and Kebo Li, [arXiv:2601.01174](https://arxiv.org/abs/2601.01174). The mathematics is close, but there is no condition on the signed area.

None of these contains the comparison with constant pulses made here.

## How we searched

We looked at the works that cite the 2021 paper in Semantic Scholar (14 records) and OpenCitations (15 records). OpenAlex reports 20, but its list could not be fetched because of a rate limit. Crossref shows no correction to the paper. We also searched arXiv, the French thesis server, Zenodo, DataCite, MathOverflow, public GitHub pages and several lists of recent AI results, by title, number, authors and topic. Code search on GitHub was not available to us. Work in other words, or work that is not indexed, could have been missed.

## How this work came about

An earlier AI literature search for this project found the conjecture and suggested the four-piece pulse with its extra full turn and the numerical example. A second AI agent found the two-piece pulse, proved Theorems 1 and 2, and wrote the exact check and the Lean file. The AI referee found and proved Theorem 3. The agent that prepared this page checked that proof and completed it.
