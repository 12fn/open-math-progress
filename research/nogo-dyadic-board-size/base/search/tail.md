# Why the exploratory two-Left tail also halves the gap

This optional note concerns only the abstract graph in Section 2 of
[proof.md](../proof.md). No grid embedding of the tail is needed.

Let $V$ designate a $D$ end extended by two adjacent Left vertices
$S,T'$ in the order $D-S-T'$. Write $P'_n=G_n(F,V)$ and
$Z'_n=G_n(M,V)$ using the same conventions as in the proof. Then
$P'_n=1+x_n$ and $Z'_n=1$ for $n\ge1$. Thus the tail seen in the
exploration increases the chain value by 1.

Use $P'_0=1$ (the edge $S-T'$). We include $H_V(n)\succeq1$ in the
induction. The only changed cut conventions are as follows.

* $I_V(0)$ is the path $D-S-T'$ of value $1/2$ by reflection of
  $G_1(F,M)$. In $I_V(j)$ for $j>0$, Right plays the separator
  **opposite** the tail, leaving $Z'_j$.
* $J_V(k)=P'_k$, including $k=0$, since removing the terminal
  separator leaves the Left edge.
* $H_V(0)$ is the path $A-D-S-T'$. Right at $D$ leaves 1.
  Left at $A$ leaves 1 as well. Thus $H_V(0)\succeq1$. For $j>0$,
  Right at the separator by the single Left end of $H_V(j)$ leaves
  $Z'_j$, and Left at the single end leaves $P'_j$.
* Right at the separator touching $S$ leaves a single Left vertex
  $T'$ in addition to the usual missing-end graph. Left at $T'$
  leaves the original graph with condition $D$. Left at $S$ removes
  the tail and its separator, leaving condition $F$.

Proceed at each $n$ in the order $Z'_n,P'_n,H_V(n)$. All unprimed facts
are already proved in Section 2. As there, $k,j$ count blocks before
and after the block played in the orientation under discussion.

For $Z'_n$, no Right option is $\le1$. Separator moves leave
$U_i+1$ by induction, including $i=n$. After an $E$ move to
$H_M(k)+H_V(j)$, if $k>0$ Left can make the first component
$\approx1/2$, giving a total $>1$. Otherwise Left has a move in the
second to at least 1. No Left option is $\ge1$. At $B$ the result is
$I_V(j)$ with either value $1/2$ or a reply to 1. At $A$ from the
missing side, $k>0$ and Right replies in $H_V(j)$ to 1, leaving
a total $\approx1/2$. From the tail side the result is
$P'_k-1+H_M(j)$, equal to $x_k$ for $j=0$ and admitting a reply
to a game $\approx x_k$ otherwise. Playing $S$ leaves a game
$\approx1/2$, and $T'$ leaves zero. This last move also prevents
$Z'_n\le0$, so (1) gives equality with 1.

For $P'_n$, separator options are $\approx3/2$, the first exactly
$3/2$. The $E$ options are $\succeq3/2$. Left at $B$ gives
$P_k+I_V(j)$ with value $x_k+1/2$ or a reply to $x_k+1$.
At $A$ from the full side Right can reply to a total $\preceq1$.
From the tail side the result is $P'_k-1+H_F(j)$. For $j>0$ Right
can reply to a game $\approx x_k+1/2$. For $j=0$ the value is
$1+x_{n-1}$. Playing $S$ leaves a game $\approx1$, and playing $T'$
leaves $P_n$. The two exact endpoints $1+x_{n-1}$ and $3/2$ are
the canonical options of $1+x_n$, and the exclusions prove equality.

Finally, Left at the single end of $H_V(n)$ leaves $P'_n$. The
separator next to it leaves $Z'_n$ if taken by Right. Other separator
moves leave $1+H_M(n)$ at the tail or $Z'_i+H_M(n-i)$ internally,
both $\succeq1$. After Right at $E$, Left has the same reply as in
Section 2 giving $H_V(k)+H_F(j)\succeq3/2$. This proves the remaining
bound and closes the induction.
