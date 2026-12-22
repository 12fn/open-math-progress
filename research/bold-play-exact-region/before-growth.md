# What if success is checked before the target grows?

> **Status: written by an AI referee and checked by three more AI sessions. No human review, not in Lean.** Anthropic Claude, the referee, wrote the argument. An OpenAI Codex session wrote it out in full as below and tested it in exact arithmetic. A second Claude session, from the same vendor as the referee, then went through every step and searched for counterexamples with another program. It found no gap. A third Claude session, on our other machine, followed the proof and ran its own exact search. It found no gap either.

**Result.** Keep the parameters of [Theorem 1](proof.md). Test success against the current target immediately after a bet. If play continues, multiply the target by $`g=1+\alpha`$. Bold now stakes $`\min(f,(1-f)/r)`$. It is optimal at every starting fortune exactly when

```math
 b\ge r\quad\text{or}\quad q^2B_w(d)\ge w(2w-1).
```

Here $`B_w`$ still denotes the success probability in the **original** game, with growth before the test.

## Changing units

Write $`F=gf`$ and $`S=gs`$. The constraint becomes $`0\le S\le F`$ and the bold stake becomes $`\min(F,(g-F)/r)`$. The amounts just after the bet, in units of the current target, are

```math
 x=f+rs=(F+rS)/g,\qquad y=f-s=(F-S)/g.
```

A win succeeds at $`x\ge1`$. A loss leaves $`y<1`$. After a miss the new fortune in the next target's units is $`x/g`$ or $`y/g`$, so the next scaled state is exactly $`x`$ or $`y`$. In particular every miss puts the game below one in scaled units.

For $`F<1`$ this is the original game, including all feasible actions. Every failure of the test therefore transfers, by dividing the starting fortune and first stake by $`g`$. This scaling for small starts also appears in the [earlier proof](../bold-play-under-inflation/proof.md).

## The extra starting fortunes

Assume the test holds. Only the initial state can have $`1\le F<g`$ while play is live. At such a state bold hits on a win and leaves $`z=(F-b)/(rb)`$ on a loss. Since $`b+rb=g`$, we have $`t\le z<1`$, where $`t=(1-b)/(rb)`$. Thus the bold value at this start is $`w+qB(z)`$, with $`B=B_w`$. We use this expression separately from the absorbing value $`B(1)=1`$.

For every first bet, $`F=b(x+ry)`$ with $`0\le y\le x`$. By Theorem 1 the best continuation after a miss is bold. We must show

```math
 wB(x)+qB(y)\le w+qB(z).
\qquad\text{(A)}
```

**A win hits.** If $`x\ge1`$, the parent identity gives $`y\le z`$. Apply monotonicity.

**Both outcomes below the split.** If $`x<b`$, both continuation values are at most $`B(b)=w`$.

**Both at or above the split, with no hit.** Write $`x=b+rbu`$, $`y=b+rbv`$ with $`0\le v\le u<t`$. Then

```math
 z=\alpha/r+h,\qquad h=b(u+rv)<1.
```

By (1) in the [main proof](proof.md), the left side of (A) is $`w+q[wB(u)+qB(v)]`$. Inequality (3) at the ordinary parent $`h`$ bounds the bracket by $`B(h)\le B(z)`$.

**One outcome on either side.** Let $`b\le x<1`$ and $`y<b`$. Write $`x=b+rbu`$, $`y=bv`$, with $`0\le u<t`$ and $`0\le v<1`$. The parent identity gives

```math
 z=bk,\qquad k=u+v-t.
```

Since $`z\ge t>0`$ and $`u<t`$, we have $`0\le k<v<1`$. Applying (1) at both children and at $`z`$, the left side of (A) minus the right is

```math
 wq\,[B(u)+B(v)-1-B(k)].
```

When $`b<r`$, §§5–6 of the main proof give $`A=D=0`$ in the notation of (5). For $`u+v<1`$, superadditivity bounds the sum by $`B(u+v)\le1`$. Otherwise the overflow bound gives at most $`1+B(u+v-1)\le1+B(k)`$.

When $`b\ge r`$, first use $`P=B_p`$, where $`p=1/(1+r)`$, $`Q=1-p`$. By (6), with $`L=b/r`$,

```math
 g[P(u)+P(v)-1]\le u+v-1-\alpha
 \le k-\alpha L\le gP(k).
```

The middle inequality follows from $`1-t=\alpha/(rb)\ge\alpha L`$. This proves (A) at $`p`$. To transfer it, let $`H`$ be the zero-inflation bold function at $`w`$. By (7), monotonicity, (8) and the high branch of $`H`$,

```math
 \begin{aligned}
 wB(x)+qB(y)&\le H(pP(x)+QP(y))\\
 &\le H(p+QP(z))=w+qB(z).
 \end{aligned}
```

This step uses the high branch of $`H`$ on the whole unit interval. Applying the high branch of the original $`B`$ at the extra starting state would be invalid.

These cases prove (A). Conditioning on the first stake also covers randomized choices, since the continuation bound holds for every history. This completes the proof.

## Checks

Neither program below uses the referee's code. They support the proof and do not replace it.

* [timing.py](checks/timing.py), by the Codex session, is in exact arithmetic. It carries cash and the growing target separately. It checks the change of units, all four cases above and the transfer of a failure. For twelve games that pass the test it checks 1,552 first bets, some of them starting exactly at $`F=1`$.
* [one_step.py](checks/one_step.py), by the second Claude session, is in floating point. For random games that pass the test it looks for a first bet that beats bold, both at the extra starting fortunes and in the original game. It tries the outcomes most likely to break the claim, which sit on the jumps of $`B`$. Three longer runs, each with 500 games and all pairs among 280 jumps, also found none. All payouts in these runs are above 0.15.
