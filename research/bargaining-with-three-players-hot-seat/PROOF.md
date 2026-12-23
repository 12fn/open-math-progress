# Proofs: bargaining with the proposer in the hot seat

## 1. The game

**Rules** (Driesen 2021, Section 2). The players propose in a fixed rotating order. The proposer offers a division of a pie of size 1. The others answer at the same time. If all accept, the division is carried out and the game ends. If not, then with probability δ everybody stays, and with probability 1 − δ the proposer is out and gets 0. In both cases the next player proposes. A single remaining player gets the whole pie. Here 0 < δ < 1.

**Utility.** A share s is worth u(s) to every player. We assume that u is continuous, strictly increasing and strictly concave on [0, 1], with u(0) = 0 and u(1) = 1. Two consequences are used often:

```math
u(s)>s\quad(0<s<1),\qquad u(\lambda s+1-\lambda)>\lambda u(s)+1-\lambda\quad(0<\lambda<1,\ 0\le s<1).\qquad(1)
```

**One-shot deviations.** To see that strategies form an SPE, it is enough that no player gains by changing a single action. The paper shows this in Section 2.2. The argument only needs that payoffs are bounded by 1, and that the probability that the game is still going on after t rejections tends to 0 for t → ∞, whatever the players do. With two players this probability is at most $`\delta^t`$. With three players at most one of them can be out by then, so it is at most $`\delta^t+t\,\delta^{t-1}(1-\delta)`$. So the principle holds for u too.

Strategies are pure, as in the paper.

## 2. Two players: preparations

**The symmetric equilibrium.** The function u(y) − δu(1 − y) is continuous and strictly increasing, from −δ to 1. So there is exactly one y in (0, 1) with

```math
u(y)=\delta u(1-y)+1-\delta .\qquad(2)
```

Put $`W_0=u(1-y)`$ and $`W_1=u(y)`$. Strategies: the proposer always offers y, and the responder accepts exactly if the offer is at least y. *This is an SPE.* A responder who rejects gets $`\delta W_0+1-\delta=W_1`$, the same as from the offer y. A proposer who offers more gets less. A proposer who offers less is rejected and gets $`\delta W_1`$. By (1), $`W_0+W_1>y+(1-y)=1`$. With $`W_1=\delta W_0+1-\delta`$ this gives

```math
W_0>\frac\delta{1+\delta},\qquad\text{hence}\qquad\delta W_1=\delta^2W_0+\delta(1-\delta)<W_0 .\qquad(3)
```

**Bounds for all equilibria.** Both players have the same u, and after any history with both players present the game is the same up to names. Let M and m be the supremum and the infimum of the proposer's payoff over all SPE. By the symmetric equilibrium, $`m\le W_0\le M`$.

A responder who rejects gets δ times a proposer's payoff in some SPE, plus 1 − δ. This is between δm + 1 − δ and δM + 1 − δ. Hence, in every SPE:

- (i) A responder gets at least δm + 1 − δ.
- (ii) An offer that is worth more than δM + 1 − δ to the responder is accepted.
- (iii) A responder gets at most δM + 1 − δ. This is clear if the offer is rejected. If an offer worth more were accepted, then by (ii) the proposer could offer a little less, which would be accepted too.

Define b and c in [0, 1] by

```math
u(b)=\delta m+1-\delta,\qquad u(1-c)=\delta M+1-\delta .
```

**Claim.** $`M\le u(1-b)`$ and $`m\ge u(c)`$.

*Proof.* By (ii) a proposer can get u(c − ε) for every small ε > 0 (if c > 0), so $`m\ge u(c)`$. For c = 0 this is trivial. Now take any SPE and its first round. If the offer is accepted, the responder has at least the share b by (i), and the proposer gets at most u(1 − b). If it is rejected, the proposer gets δ times a responder's payoff, at most δ(δM + 1 − δ) by (iii). So

```math
M\le\max\{u(1-b),\ \delta^2M+\delta(1-\delta)\}.
```

If M were at most the second term, then $`M\le\delta/(1+\delta)`$, against $`M\ge W_0`$ and (3). So $`M\le u(1-b)`$. ∎

## 3. Theorem 1: when are the payoffs unique?

Let v = 1 − u. This function is strictly decreasing from 1 to 0. Let

```math
P(t)=v(t)\,v(1-t)=(1-u(t))(1-u(1-t)),\qquad P(t)=P(1-t).
```

**Theorem 1.** The SPE payoffs of the two-player game are unique for every δ in (0, 1) if and only if P is strictly increasing on [0, 1/2].

*Proof of "if".* From the definitions and the claim,

```math
v(b)=\delta(1-m)\le\delta v(c),\qquad v(1-c)=\delta(1-M)\ge\delta v(1-b).
```

So

```math
P(b)=v(b)\,v(1-b)\ \le\ \delta v(c)\,v(1-b)\ \le\ v(c)\,v(1-c)=P(c).\qquad(4)
```

Suppose that m < M. Then $`u(c)\le m<M\le u(1-b)`$, so c < 1 − b. Also u(1 − c) ≥ 1 − δ > 0, so c < 1 and v(c) > 0. Then $`v(b)\le\delta v(c)<v(c)`$, so c < b. Together c < min(b, 1 − b) ≤ 1/2. As P is strictly increasing on [0, 1/2] and symmetric, P(c) < P(min(b, 1 − b)) = P(b), against (4). So m = M. The proposer's payoff is unique, and by (i) and (iii) the responder's payoff is δM + 1 − δ.

*Proof of "only if".* Let P not be strictly increasing on [0, 1/2]. Then there are $`0<c<b\le1/2`$ with P(c) = P(b). Indeed there are s < t in [0, 1/2] with P(s) ≥ P(t). As P(0) = 0 and P is positive inside, s > 0. If P(s) = P(t), take c = s and b = t. If P(s) > P(t) > 0 = P(0), then by continuity P(c) = P(t) for some c in (0, s), and we take b = t. Put

```math
\delta=\frac{v(b)}{v(c)}=\frac{v(1-c)}{v(1-b)} .
```

The two quotients are equal because P(b) = P(c), and δ is in (0, 1) because v is strictly decreasing and v(b) > 0. Consider these strategies for Ann and Bob:

- Ann always offers b to Bob, and accepts exactly the offers of at least 1 − c.
- Bob always offers 1 − c to Ann, and accepts exactly the offers of at least b.

*The responders.* If Bob rejects, Bob gets δu(c) + 1 − δ = 1 − δv(c) = 1 − v(b) = u(b). If Ann rejects, Ann gets δu(1 − b) + 1 − δ = 1 − δv(1 − b) = 1 − v(1 − c) = u(1 − c). So the acceptance rules are optimal.

*The proposers.* To offer more is worse for the proposer. To offer less leads to a rejection. Then Ann gets δu(1 − c), and Bob gets δu(b). By (1)

```math
u(b)=\delta u(c)+1-\delta\le u(\delta c+1-\delta),\qquad u(1-c)=\delta u(1-b)+1-\delta\le u(\delta(1-b)+1-\delta)=u(1-\delta b).
```

So 1 − b ≥ δ(1 − c) and c ≥ δb. As u is concave with u(0) = 0, this gives u(1 − b) ≥ u(δ(1 − c)) ≥ δu(1 − c) and u(c) ≥ u(δb) ≥ δu(b). So a rejection is not better for a proposer.

Hence this is an SPE. Ann gets u(1 − b) as proposer, and Bob gets u(c) as proposer. As c < b ≤ 1/2 ≤ 1 − b, these are different. With the names exchanged we get another SPE, so the payoff of a proposer is not unique. ∎

### Utility functions with the condition

**(a) If log(1 − u) is strictly concave on [0, 1), the condition holds.** Then log P(t) = log v(t) + log v(1 − t) is strictly concave on (0, 1) and symmetric about 1/2, so it is strictly increasing on (0, 1/2]. And P(0) = 0.

- $`u(s)=2s-s^2`$: here $`v(s)=(1-s)^2`$.
- $`u(s)=(1-e^{-as})/(1-e^{-a})`$ with a > 0: v(s) is a constant times $`e^{-as}-e^{-a}`$, and (log v)′ = $`-a/(1-e^{-a(1-s)})`$ is strictly decreasing.

**(b) Power functions $`u(s)=s^p`$ with 0 < p < 1.** For 0 < t < 1

```math
(\log P)'(t)=\frac{p\,(1-t)^{p-1}}{1-(1-t)^p}-\frac{p\,t^{p-1}}{1-t^p}.
```

We show that this is positive for 0 < t < 1/2. All denominators are positive. Take reciprocals of the two fractions (without p):

```math
\frac{1-t^p}{t^{p-1}}=t^{1-p}-t,\qquad \frac{1-(1-t)^p}{(1-t)^{p-1}}=(1-t)^{1-p}-(1-t).
```

So the claim is that $`\varphi(t)=t^q-(1-t)^q+1-2t`$ is positive on (0, 1/2), where q = 1 − p. We have φ(0) = φ(1/2) = 0 and

```math
\varphi''(t)=-q(1-q)\bigl(t^{q-2}-(1-t)^{q-2}\bigr)<0\qquad(0<t<1/2).
```

So φ is strictly concave on [0, 1/2] with zeros at both ends, and it is positive between them.

## 4. The example, and δ → 1

**The example.** The values are u = 0, 11/20, 17/20, 19/20, 1 at s = 0, 3/10, 1/2, 7/10, 1. With b = 1/2 and c = 3/10

```math
v(b)=\tfrac3{20},\quad v(c)=\tfrac9{20},\quad v(1-c)=\tfrac1{20},\quad v(1-b)=\tfrac3{20},\qquad P(b)=P(c)=\tfrac9{400},\quad\delta=\tfrac13 .
```

*A function u through these points.* Let u′ take the values 2, 5/3, 1, 1/3, 1/12 at the five points. Between two neighbouring points, with derivative p on the left and q on the right, let

```math
u'=p-(p-q)\,\tau^k,\qquad k=\frac{\sigma-q}{p-\sigma},
```

where τ runs from 0 to 1 over the interval and σ is the slope of the chord. The mean of u′ is $`p-(p-q)/(k+1)=\sigma`$, so u has the right values. The slopes of the chords are 11/6, 3/2, 1/2, 1/6, each strictly between its p and q. So k = 1, 3, 1/3, 1/2, and u′ is continuous, positive and strictly decreasing.

*Three equilibria.* The proposer's payoffs 17/20 (Ann) and 11/20 (Bob) differ. If the symmetric equilibrium had one of these payoffs, then 1 − y would be 1/2 or 3/10. But (2) fails for y = 1/2 (it would say 17/20 = 19/20) and for y = 7/10 (it would say 19/20 = 17/20). So for Ann as first proposer there are at least three different payoffs, all with immediate agreement.

**What happens for δ → 1.** The symmetric equilibrium tends to equal shares, which is the Nash bargaining solution. For the others:

**Proposition 3.** Let 0 < t* < 1/2, and let P be strictly increasing on an interval to the left of t* and strictly decreasing on an interval to the right of it. Then for every δ close enough to 1 there is an SPE with immediate agreement in which the proposer's payoffs are close to u(1 − t*) for one player and to u(t*) for the other.

*Proof.* For c slightly smaller than t* there is exactly one b = b(c) slightly larger than t* with P(b) = P(c). It depends continuously on c and tends to t* as c → t*. So δ(c) = v(b(c))/v(c) is continuous, smaller than 1, and tends to 1. By the intermediate value theorem it takes all values close to 1, with c and b arbitrarily close to t*. Now use the SPE from the proof of Theorem 1, with the payoffs u(1 − b) and u(c). ∎

*A case.* Let $`u(s)=1-\frac1{10}(1-s)-\frac9{10}(1-s)^{10}`$. Then $`v(s)=w(1-s)`$ with $`w(r)=(r+9r^{10})/10`$. We have

```math
w(\tfrac14)\,w(\tfrac34)=0.0031\ldots\ >\ 0.0025\ldots=w(\tfrac12)^2 ,
```

so P(1/4) > P(1/2). P is a polynomial that is not constant, with P(0) = 0. So its largest value on [0, 1/2] is taken inside, and P increases strictly before this point and decreases strictly after it for a while. Numerically t* = 0.114, with the payoffs 0.989 and 0.643. So for δ → 1 there are SPE that do not come close to equal shares.

## 5. Three players

Number the players 0, 1, 2 by the rounds until it is their turn to propose. So 0 is the proposer.

**A linear system.** For numbers $`a_0,a_1`$ let $`V(a)=(V_0,V_1,V_2)`$ be the solution of

```math
V_0=\delta V_2,\qquad V_1=\delta V_0+(1-\delta)a_0,\qquad V_2=\delta V_1+(1-\delta)a_1 .\qquad(5)
```

It is unique: $`(1-\delta^3)V_0=\delta(1-\delta)(\delta a_0+a_1)`$. All three values are strictly increasing in $`a_0`$ and in $`a_1`$. The sum of the equations gives $`V_0+V_1+V_2=a_0+a_1`$.

*Meaning.* Suppose that nobody agrees as long as three players are left, and that afterwards the new proposer gets $`a_0`$ and the other one $`a_1`$. Then the expected payoffs are V(a). This is the system (3) and Lemma 2 of the paper for n = 3.

**Disagreement utilities.** Let $`W=(W_0,W_1)`$ be the payoffs of the symmetric two-player equilibrium of Section 2, and $`q=V(W)`$. These are the utilities from perpetual disagreement in the sense of the paper.

**Theorem 2.** For every δ in (0, 1) there is an SPE of the three-player game with immediate agreement in which the responders get exactly $`q_1`$ and $`q_2`$, and the proposer gets $`u(1-s_1-s_2)>q_0`$, where $`u(s_k)=q_k`$.

*Proof.* **Phase D.** As long as three players are left, both responders reject every offer (and proposers offer anything). When two are left, they play the symmetric two-player equilibrium. The payoffs are q. This is an SPE: one responder alone cannot make an offer pass, so accepting changes nothing, and the proposer gets the same from every offer.

**Shares.** In phase D the final shares are random. Sooner or later somebody is out, and then the shares are 1 − y and y for the remaining two and 0 for the third one. Let $`E_k`$ be the expected share of player k. Then E = V(1 − y, y), so $`E_0+E_1+E_2=1`$. The share of every player takes different values with positive probability (0 is one of them). As u is strictly concave, $`q_k<u(E_k)`$. So $`s_k=u^{-1}(q_k)<E_k`$ for all k, and

```math
1-s_1-s_2>1-E_1-E_2=E_0>s_0 .\qquad(6)
```

**The strategies.** In the first round the proposer offers the shares $`s_1`$ and $`s_2`$ to players 1 and 2. Player k = 1, 2 accepts exactly if the own share is at least $`s_k`$. After any rejection the players go over to phase D.

*A responder.* If the other one rejects, the answer makes no difference. If the other one accepts, then rejecting gives $`\delta q_{k-1}+(1-\delta)W_{k-1}=q_k=u(s_k)`$. So it is optimal to accept exactly if the share is at least $`s_k`$.

*The proposer.* An accepted offer leaves at most $`1-s_1-s_2`$. A rejected one gives $`\delta q_2=q_0`$, which is less than $`u(1-s_1-s_2)`$ by (6). ∎

**Addition.** If P is strictly increasing on [0, 1/2], then no SPE of the three-player game gives player k less than $`q_k`$.

*Proof.* By Theorem 1 every SPE gives the payoffs W once two players are left. Player k can reject every offer and ask for the whole pie as long as three players are left, and follow the equilibrium afterwards. If this demand is accepted at some time, the payoff is 1. Otherwise it is as in (5) with a = W. So the player gets at least $`q_k`$. ∎

## 6. Disagreement also among the last two

This section is about another reading of the words "perpetual disagreement", which is not the one of the paper. If two players never agree, the proposer gets $`w_0=\delta/(1+\delta)`$ and the responder $`w_1=1/(1+\delta)`$ (Lemma 1 of the paper; here only the whole pie or nothing is won, so u plays no role). Let p = V(w).

**Proposition 4.** (a) In every SPE with two players the proposer gets strictly more than $`w_0`$ and the responder strictly more than $`w_1`$, by a margin that depends only on u and δ. (b) So every SPE with three players gives player k strictly more than $`p_k`$.

*Proof.* (a) Let m, M, b, c be as in Section 2. We have b > 0, since u(b) ≥ 1 − δ > 0. From $`M\le u(1-b)`$ and (1)

```math
u(1-c)=\delta M+1-\delta\le\delta u(1-b)+1-\delta<u(\delta(1-b)+1-\delta)=u(1-\delta b).
```

So c > δb, and $`m\ge u(c)>u(\delta b)\ge\delta u(b)=\delta^2m+\delta(1-\delta)`$. This gives $`m>\delta/(1+\delta)=w_0`$. The responder gets at least $`\delta m+1-\delta>\delta w_0+1-\delta=w_1`$.

(b) As in the addition above, player k can secure $`V_k(m,\ \delta m+1-\delta)`$. This is more than $`V_k(w)=p_k`$, because $`V_k`$ is strictly increasing in both numbers. ∎
