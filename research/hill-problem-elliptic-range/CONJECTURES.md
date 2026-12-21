# Patterns, evidence and limits

| Pattern | Status and evidence |
|---|---|
| The scaled indices split at cubic order near zero. | **Proved** in [§4](proof.md). For $\epsilon=h^{3/2}/\sqrt2$ the common first terms are $1-\pi^2\epsilon^2/2$, with opposite cubic coefficients $\pm\pi^2\sqrt{135}/8$. [Exact arithmetic](expansion.py) checks the averages and both return blocks. |
| Two simple elliptic rotations exist and increase at small positive height. | **Proved** by (9). Their expansions are $\epsilon/2\mp\sqrt{135}\epsilon^2/16+O(\epsilon^3)$. With the smaller index first, the second rotation as a function of the first is strictly concave there, by differentiating the analytic expansions. The [band proof](base/proof.md) also proves strict concavity on its own band. |
| Both regularized position projections are invertible on either simple real plane away from a locally finite set. | **Proved** in §§4–5. The scaled absolute slopes approach $\sqrt{15/9}$ at P and $\sqrt{9/15}$ at C. At a given section the two slopes exchange between roots and blocks by symplectic orthogonality as in [base §4](base/proof.md). |
| Exceptional heights cannot accumulate at zero or at any finite positive height. | **Proved** in §5 for the fifteen analytic tests. The simultaneous-resonance exclusion is separate and depends on $q$. |
| Symmetry type depends on $q$ modulo four for either selected rotation. | **Proved under the theorem hypotheses** in §§6–8. Opposite amplitudes are exchanged by the vertical half turn and represent time translates exactly for even $q$. The companion may be hyperbolic. |
| Almost every candidate pair survives the companion exclusion at large denominator on each fixed interval of positive variation. | **Proved** in §9. The excluded proportion is $O_J(q^{-1/6})$ even including the finitely many cut heights. In particular every sufficiently large denominator occurs. |
| The symmetry prediction might persist beyond the nondegeneracy and companion hypotheses. | **Conjectural only.** See [Aydin–Batkhin §2.4.2](https://arxiv.org/pdf/2410.21245#page=12), their numerical examples and the cases proved here. Those cases support the parity pattern. They provide no local existence proof at a double zero of the shooting factors. |

The probe quoted in [TARGET.md](TARGET.md) suggests a hyperbolic
companion at $h=0.8$ and nonreal indices at $h=1.5$. These are supplied
numerical observations, unneeded and not certified here. No claim of
global monotonicity, a global sign for curvature, absence of simultaneous
resonances, or a finite number of exceptional heights on the entire
unbounded axis is made.
