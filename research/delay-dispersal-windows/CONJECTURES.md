# Open points

Nothing on this page is proved unless it says so. No name is attached to any of these statements.

## 1. Is $`W(n)=n-1`$?

$`W(n)`$ is the largest number of windows for $`n`$ patches with equal mortality, symmetric $`S`$ with positive entries and mean c > mean m.

* **Proved:** $`W(n)\ge n-1`$, $`W(2)=1`$ and $`W(n)\le n(n+3)/4`$. So $`W(3)`$ is 2, 3 or 4.
* **Pattern, not proved:** $`W(n)=n-1`$. The evidence is for $`n=3`$ only.

**Evidence for $`n=3`$, in the limit of weak dispersal.** The program [limit_climb.py](checks/limit_climb.py) looks for the best parameters by random climbing. Three windows need a positive score. With 20 restarts the best score was about −0.804 ([output](checks/limit_climb_n3.log)). The same program does find three windows for $`n=4`$ and $`n=5`$ with 4 restarts each: best scores 0.269 ([output](checks/limit_climb_n4.log)) and 0.218 ([output](checks/limit_climb_n5.log)). So it is able to find them where they exist.

**Evidence for $`n=3`$, by the referee.** A separate random search found no third window, in the limit (5.6 million systems) or away from it (5.7 million systems). See the [report](audit/AUDIT.md). That program is not published here.

**Not tested:** $`n=4`$ with four windows.

## 2. The limit of weak dispersal

In this limit the largest number of windows is $`n-1`$ or $`n`$ (proved, [Section 4](proof.md#4-many-patches-equal-mortality)). We expect $`n-1`$.

## 3. Ring and lattice dispersal

What happens if individuals move only to neighbouring patches? Theorem 4 covers a common pool only. We have no evidence either way.

## 4. A condition for general symmetric $`S`$

Which property of a symmetric $`S`$ forces a single switch at equal mortality? Proposition 2 gives only a test that guarantees a second window. Positive semidefinite $`S`$, or patches that are all equivalent, are not enough (Theorem 4).

## 5. Formula (19)

We prove nothing about formula (19) as printed. In 3000 broad random cases with mean c > mean m it changed sign once each time, while $`\ln\lambda`$ changed sign three times in 49 of them. In 3000 cases aimed at double windows it changed sign three times in 63, and $`\ln\lambda`$ in 1514 ([check_formula19.py](checks/check_formula19.py)). Whether it can change sign more often than three times is open.

## Guesses that turned out not to hold

* "Equal mortality forces a single switch for any number of patches." It does so for two patches with symmetric $`S`$. It fails from three patches on.
* "At most $`\lceil n/2\rceil`$ windows at equal mortality." Four patches can have three (certified example).
