# A one-pass test for the repetition-bounded stack

This answers [Khan, §9(5)](https://arxiv.org/pdf/2609.05681v1#page=19).
The characterization and minimality already appear in
[Zixuan He, Theorem 2, p. 4](https://worldresearchstate.com/research/papers/WRS-P000403/v/1/paper.pdf#page=4).
We give a proof by extending the input one letter at a time. Its key lemma describes
the **set of values already in the output** at every prefix.

## Theorem

Fix a positive integer $m$. For every finite word $w$ over a totally ordered
alphabet, $s_m(w)$ is weakly increasing if and only if $w$ avoids both

```math
231 \qquad\text{and}\qquad 2^{m+1}1 .
```

Occurrences are subsequences, with arbitrary gaps and all indicated equalities.
A $231$ is a choice of positions with values $a,c,b$ in that order and
$`b<a<c`$. The other pattern is $m+1$ occurrences of one value $a$, followed
by a value $`b<a`$. The exponent denotes repetition. The theorem includes the
empty word.

## The machine

We use [Definition 2.1, p. 3](https://arxiv.org/pdf/2609.05681v1#page=3).
Read stacks from top to bottom. For a pending input letter $x$, pop the top
$y$ to the output and retry the same $x$ if either $`y<x`$, or $y=x$ and
the equal run at the top has length $m$. Otherwise push $x$ and advance,
also pushing if the stack is empty. After the last input, append the stack
in top-to-bottom order to the output.

The stack is always weakly increasing from top to bottom, with at most $m$
copies of any value. Indeed, both assertions hold initially and survive
deletion of the top. At a push, all remaining entries are at least $x$.
If $x$ is present, all copies form the initial run, which must have length
less than $m$ for the push to occur. This proves both assertions inductively.
Retries terminate since each pop shortens the stack. Each consumed
occurrence is in exactly one of the output and the stack, because a pop
only transfers an occurrence.

## What has left the stack?

For a prefix $p$, let $O(p)$ be the output after pushing its last letter,
before any drain or inspection of the next letter, and $S(p)$ the stack
then. Both are empty for $p$ empty. Write $`\#_a(p)`$ for the number of
occurrences of $a$ in $p$.

**Prefix lemma.** A value $a$ occurs in $O(p)$ if and only if at least
one of the following holds.

1. Some occurrence of $a$ in $p$ precedes a strictly larger value $c$ in $p$.
2. $`\#_a(p)>m`$.

For necessity, consider a pop of $a$ during the scan of $p$. A strictly
larger trigger gives the first condition. An equal trigger finds $m$ older
copies on the stack, so counting the trigger gives the second condition.
The trigger is itself consumed by the end of $p$.

Conversely, at the push of $c>a$ no earlier $a$ can remain in the stack,
since the entire stack below the new $c$ is at least $c$. Thus the first
condition forces an emission of $a$. Under the second condition the stack
cannot hold all the copies, so conservation gives the same conclusion. This
proves the lemma without assuming that either word is sorted.

## Inserting the next letter

Write $O=O(p)$ and split $S(p)=LR$ where $L$ consists of exactly the entries
popped while processing a new $x$. The rest is $R$. Draining at the two
successive prefixes gives

```math
s_m(p)=OLR,\qquad s_m(px)=OLxR .
```

Every letter of $L$ is at most $x$ by the pop rule. Every letter of $R$ is
at least $x$ by the push rule. All old letters keep their relative order.
Consequently $s_m(px)$ is sorted precisely when $s_m(p)$ is sorted and
every letter in $O$ is at most $x$.

On the pattern side an occurrence gained in passing from $p$ to $px$ must
end with $x$. A new $231$ is possible precisely when some $a>x$ satisfies
the first condition of the prefix lemma. A new $2^{m+1}1$ is possible
precisely when some $a>x$ satisfies the second. Thus avoidance at $px$ is
equivalent to avoidance at $p$ and the very same condition on $O$. Both
sortedness of the pass and avoidance hold at the empty prefix. Induction
proves the theorem. $\square$

## The recursive criterion

Here is the direct connection with [Corollary 7.7, p. 11](https://arxiv.org/pdf/2609.05681v1#page=11).
Write a nonempty word as $pMq$ at its **last** occurrence of its maximum
$M$. The theorem is equivalent to the following recursion, starting with
the empty word sortable.

- Both $p$ and $q$ must be one-pass sortable.
- If $q$ is nonempty, then $`\#_M(p)+1\le m`$.
- For every $a$ in $p$ with $`a<M`$ and every $b$ in $q$, one must have $a\le b$.

Indeed, occurrences internal to the two pieces persist. An excess of
maxima before a nonempty $q$ gives the repeated pattern, and $a>b$ in the
last condition gives $a,M,b$. Conversely, neither pattern can end at $M$.
So a pattern external to the two pieces must end in $q$ and start before
$q$. If its first value is $M$, only the repeated pattern is possible and
the count condition fails. Otherwise the first value belongs to $p$, is
less than $M$, and exceeds the last value, violating the last condition.
This proves the recursion in both directions.

To recover the paper's blocks, group consecutive maxima as

```math
w=G_0M^{c_1}G_1\cdots M^{c_\ell}G_\ell,\qquad
C_i=\sum_{j=1}^i c_j,\qquad C_0=0 .
```

Each $c_i>0$, all letters of the gaps are below $M$, and only the outer
gaps can be empty. Apply the last-maximum recursion repeatedly to the
left prefix until no $M$ remains.

1. A count test arises exactly at the last copy of a run with nonempty
   $G_i$, and reads $C_i\le m$. In the notation of the paper,
   $r_0=0$ and $r_i=\min(r_{i-1}+c_i,m)$, so $r_i=\min(C_i,m)$ by
   induction. Hence $r_{i-1}+c_i\le m$ is equivalent to $C_i\le m$.
   If $C_{i-1}\ge m$, both fail since $c_i>0$. Otherwise the left
   sides agree. Overflow at a final run with empty trailing gap is harmless.
2. The comparison tests order every earlier nonempty gap below or equal
   to every later nonempty gap, letter by letter. This is equivalent to
   comparing the maximum and minimum at consecutive nonempty gaps, by
   transitivity through the intervening nonempty gaps. No extremum of
   an empty gap is needed.
3. The remaining subproblems are exactly the individual $G_i$.

These are conditions (1)–(3) of Corollary 7.7.

**Output formula used for the optional certificates.** Split instead at
each individual $M$, allowing empty gaps. Each gap contributes its own
pass output in order. Immediately after the $i$-th separator has cleared
the preceding gap, it contributes one extra $M$ if $i>m$, and none
otherwise. Append $\min(m,k)$ maxima at the end for $k$ separators.

To see this, after each separator is pushed the stack consists solely
of maxima. During the next gap, its smaller letters behave just as on
an empty initial stack. Whenever the gap's own stack empties, an exposed
$M$ allows exactly the same push as an empty stack. It also cannot
lengthen a smaller top run. The next separator, or the final drain,
pops all surviving gap letters in order, completing the gap's pass.
Starting with zero maxima, the first $m$ separators each add one to the
stack if present. Each subsequent separator pops one maximum and pushes
one back. This proves the formula, including the case of a final empty
gap.

## Minimality and endpoints

Each word realizing either displayed pattern on exactly its specified
positions fails the test. Any proper subsequence of $231$ has length at
most two. A proper subsequence of $2^{m+1}1$ has length less than $m+2$
and uses at most two values, so it contains neither obstruction. Conversely
every failure contains one of these failures as a subsequence. Thus the
displayed patterns are exactly the subsequence-minimal failures up to
increasing relabelling, whenever the alphabet can realize them.

At $m=1$ the second obstruction is $221$. For $m>|w|$ the stack can never
reach capacity and the repeated obstruction is too long. All these passes
are identical to the unlimited process, giving $231$ alone. The same
length argument proves minimality there. These are the two endpoints of
[Defant and Kravitz, arXiv Proposition 5.1](https://arxiv.org/pdf/1809.09158#page=16).
The repeated pattern tests equality and depends on $m$, as allowed in
Khan's question and outside the multiplicity-blind tests of Corollary 7.9.
