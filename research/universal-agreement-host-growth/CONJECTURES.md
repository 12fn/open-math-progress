# Patterns and evidence

* **Proved.** The unrestricted threshold satisfies $\ln n(k)=\Theta((\ln k)^2/\ln\ln k)$. The two constructions in [§§3–4](proof.md) show that the best guaranteed size at order $n$ is $`\exp(\Theta(\sqrt{\ln n\,\ln\ln n}))`$. For the lower direction of this last statement substitute $`k=\lfloor\exp(c\sqrt{\ln n\,\ln\ln n})\rfloor`$ in §4 for sufficiently small fixed $c>0$ and extend the host.
* **Proved.** For caterpillars the exponential base is $1+\sqrt2$. See [§1](proof.md), including matching opponents. The hypothesis that caterpillars have optimal growth order is therefore false.
* **Refuted.** Unconditional multiplication under substitution and constant-factor conversion of an unrooted agreement to a rooted one both fail. See the examples in [§5](proof.md#5-limits-and-verification).
* **Answered.** Does $\ln n(k)\ln\ln k/(\ln k)^2$ converge? The lower limit is at least $1/12$ and the upper limit is at most $45$. This page stops there. A [later page](../universal-agreement-host-leading-constant/README.md) proves that it converges to $`1/2`$.
