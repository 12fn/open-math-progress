# Simple permutations sortable by two pop stacks in parallel with a bypass

A proof of the conjecture of Cioni, Ferrari and Smith
(*Sorting permutations using a pop stack with a bypass*, arXiv:2503.08285v1, §9.2;
Discrete Math. 349 (2026) 114964).

## 0. Statement

**The machine** (§8 of the paper). The input is a permutation π = π_1 ⋯ π_n, read left to right.
There are two pop stacks S_1, S_2 and an output. The operations are

* PUSH_j: put the next input entry on top of S_j;
* POP_j: pour the whole content of S_j into the output, top entry first;
* BYPASS: send the next input entry directly to the output.

π is *sortable* if some sequence of operations ends with all entries in the output in the order
1, 2, …, n.

**Simple permutations.** An *interval* of π is a set of contiguous positions whose values form a set
of consecutive integers. Intervals of size 0, 1 and n are trivial; π is *simple* if it has no other
interval.

**Fibonacci numbers.** F_0 = 0, F_1 = 1, F_k = F_{k−1} + F_{k−2} (the paper's convention, §4).

**Conjecture (Cioni–Ferrari–Smith).** Let a_n be the number of simple permutations of size n that
are sortable by the machine. Then a_0 = a_1 = 1, a_2 = 2, a_n = F_{2n−5} − 1 if n ≥ 3 is odd and
a_n = F_{2n−5} if n > 3 is even.

**Theorem.** The conjecture is true. Precisely, for every n ≥ 3,

    a_n = F_{2n−5} − [n odd],

equivalently

    Σ_{n≥3} a_n x^n = x^3(1−x)/(1−3x+x^2) − x^3 − x^5/(1−x^2)
                    = x^4 (2 − 2x + x^2) / ((1−x^2)(1−3x+x^2)).

(The values a_0 = a_1 = 1 and a_2 = 2 are trivial: every permutation of size at most 2 is simple and
sortable.)

The proof works directly with the machine. It does not use the pattern characterisation
(Proposition 8.2 of the paper); by that proposition, a_n is also the number of simple permutations in
Av(2341, 25314, 42513, 42531, 45213, 45231, 52314, 642135, 642153).

Outline: §1 a canonical run of the machine; §2 a description of all possible intervals of a sortable
permutation in terms of that run; §3 an encoding of sortable permutations by words, and the exact
set of words of the simple ones; §4 the count. §5 lists the computer checks (none is needed for the
proof).

Notation: [i, j] and (i, j) etc. denote intervals of integers; [P] is 1 if P holds and 0 otherwise.

---

## 1. The canonical run

**Lemma 1.1.** In a run of the machine whose final output is 1 2 ⋯ n, at every moment the output is
1 2 ⋯ j for some j, and the content of each stack, read from top to bottom, is a sequence of
consecutive increasing integers. In particular the entries in a stack were pushed in decreasing
order, each one less than the previous.

*Proof.* The output only grows at its end, so it is always a prefix of 1 2 ⋯ n. Every stack that is
nonempty at some moment is popped later. When a stack is popped its content, top to bottom, is
appended to the output, so it is j+1, j+2, …, j+k. The content of a stack at any earlier moment after
its previous pop is a bottom segment of this. ∎

**The canonical run.** A *state* is a triple (o; A; B) where o ≥ 0 is an integer and A, B (the
*stacks*) are finite sets of consecutive integers, possibly empty; the *top* of a stack is its
minimum. The *mode* is the number of nonempty stacks. In mode 1 the nonempty stack is always called
B. The initial state is (0; ∅; ∅). The entry x = π_t is processed as follows.

1. If x = o+1: bypass x; o ← o+1. (*l-move*)
2. Otherwise, in mode 0: push x on an empty stack; B ← {x}. (*n-move*)
3. Otherwise, in mode 1:
   if x = min B − 1, push x on B (*b-move*);
   if x < min B − 1, push x on the empty stack, which becomes A (*d-move*);
   if x > max B, push x on the empty stack and rename: A ← B, B ← {x} (*u-move*).
4. Otherwise, in mode 2: if x = min A − 1 push x on A (*a-move*); if x = min B − 1 push x on B
   (*b-move*); if neither holds the run is *stuck*.
5. Forced pops: while the lowest nonempty stack S (A if A ≠ ∅, else B) has min S = o+1, pop S and
   put o ← max S. (After a pop in mode 2 the remaining stack is called B.)

"Time t" means: after π_1, …, π_t have been processed, forced pops included. The following
invariants hold at every time (induction on t; each is immediate from the rules).

* (I1) The output is 1 2 ⋯ o, and the set of read values is the disjoint union [1, o] ⊔ A ⊔ B.
* (I2) A and B are sets of consecutive integers whose elements were pushed in decreasing order, and
  every element of A is smaller than every element of B. (A d-move pushes x < min B − 1, a u-move
  pushes x > max B; a b-move in mode 2 pushes the unread value min B − 1, which is therefore larger
  than max A.)
* (I3) If the mode is not 0, the lowest nonempty stack S satisfies min S > o+1. (Rule 5 pops as long
  as min S = o+1; and min S ≥ o+1 always, since pushed entries are unread, hence > o, and rule 1
  takes precedence over pushing.)

In rule 3 the three cases are exhaustive: x is unread, so x > o and x ∉ B; and x ≠ o+1.
If the run is never stuck, then at time n all values are read, so by (I3) no stack is nonempty and by
(I1) the output is 1 2 ⋯ n. So a canonical run that is never stuck is a sorting run of the machine.

**Gaps.** By (I1), (I2) the unread values at time t are split by the read ones into the following
sets of consecutive integers, called *gaps*:

* mode 0: T = (o, n];
* mode 1: G = (o, min B) and H = (max B, n];
* mode 2: g0 = (o, min A), g1 = (max A, min B), g2 = (max B, n].

G (in mode 1) and g0 (in mode 2) are called the *bottom gap*; by (I3) the bottom gap is nonempty.

**Legal entries.** Reading the rules off, the entries that can be processed at a given time, and the
resulting moves, are exactly:

| mode | entry | move |
|---|---|---|
| 0 | min T | l |
| 0 | any other element of T | n |
| 1 | min G | l |
| 1 | max G, if \|G\| ≥ 2 | b |
| 1 | an element of G other than min G, max G | d |
| 1 | any element of H | u |
| 2 | min g0 | l |
| 2 | max g0, if \|g0\| ≥ 2 | a |
| 2 | max g1, if g1 ≠ ∅ | b |

(In mode 2 every other entry makes the run stuck.) The effect of the moves on the gaps:

* l removes the minimum of the bottom gap (of T in mode 0). If the bottom gap becomes empty there
  are forced pops: in mode 1, B is popped and the mode becomes 0 with T = H; in mode 2, A is popped;
  then, if g1 ≠ ∅, the mode becomes 1 with G = g1, H = g2, and if g1 = ∅, B is popped as well and
  the mode becomes 0 with T = g2.
* n with entry x: mode 1, G = (o, x) ≠ ∅, H = (x, n].
* b removes max G (mode 1, G stays nonempty) or max g1 (mode 2). a removes max g0 (g0 stays
  nonempty).
* d with entry x: mode 2, g0 = (o, x) ≠ ∅, g1 = (x, min B) ≠ ∅, g2 = H.
* u with entry x: mode 2, g0 = G, g1 = (max B_old, x) (possibly empty), g2 = (x, n].

In particular *forced pops occur only after l-moves*, and:

* (I4) if S is a stack at time t, with content S(t), then S is popped at the first time t′ > t at
  which all values smaller than min S(t) have been read.

*Proof of (I4).* Elements never move between stacks, and after time t only values smaller than
min S(t) are pushed on S. Consider a step t′ > t at the beginning of which S is still present, at
the moment when π_{t′} has been read (rules 1–4) and the forced pops of rule 5 have not yet been
made; let S′ be the content of S at that moment. (I1) and (I2) hold at that moment as well; only (I3)
can fail there. The values smaller than min S′ are all read iff
those smaller than min S(t) are, the difference being contained in S′. If they are all read, each
of them lies in [1, o] or in the stack below S, by (I1) and (I2); so the stack below S, if there is
one, has minimum o+1 and is popped by rule 5, and after that min S′ = o+1 and S is popped. If one of
them is unread, S is not popped in this step, because a pop of S requires min S′ = o+1, i.e. that
all smaller values are in the output.

**Lemma 1.2.** π is sortable if and only if its canonical run is never stuck.

*Proof.* "If" was shown above. Conversely let R be a run of the machine that sorts π, and suppose the
canonical run is stuck on the entry x = π_{t+1}, in the state (o; A; B) of time t. Then A, B ≠ ∅ and
x ∉ {o+1, min A − 1, min B − 1}. Look at R just after it has read x.

By (I1) and (I3), o+1 is unread at time t, and x ≠ o+1, so R has not read o+1 yet and o+1 is not in the
output of R; by Lemma 1.1 the output of R is 1 ⋯ j with j ≤ o. The elements of A ∪ B ∪ {x} are
read and larger than o (for x: x is unread at time t, so x > o). Hence in R they are all in the
stacks. By Lemma 1.1 each stack S of R is a set of consecutive
integers pushed in decreasing order.

*No stack S of R meets both A and B.* Otherwise S ⊇ [max A, min B]. All elements of S are read, and
the values strictly between max A and min B are unread at time t, so they are contained in {x}. If
x lies strictly between, then S contains min B > x > max A, pushed in decreasing order, so x was
pushed before max A, which is false, x being the last entry read. So min B = max A + 1, and min B
was pushed before max A. At the moment the canonical run processed y = max A, the stack B already
contained min B = y+1, and it was its top (the elements of B are pushed in decreasing order, min B
is the smallest of them). The canonical rules then either bypass y (rule 1) or push y on that same stack
(rule 3, first case, or rule 4; the name A or B that this stack carried at that moment is
irrelevant). Elements never move from one stack to another, so in both cases y is not, at time t,
in a stack different from the one containing min B. But y ∈ A. Contradiction.

Since A, B ≠ ∅ and R has two stacks, one stack S_A of R contains A and the other, S_B, contains B
(if A met both stacks of R, the one meeting B would meet both A and B).
The entry x is the top, hence the minimum, of one of them. If x ∈ S_A then S_A ⊇ [x, min A] and
x < min A; the values in (x, min A) are larger than o and smaller than min A, hence unread at time t
and different from x; so there are none and x = min A − 1. If x ∈ S_B then S_B ⊇ [x, min B]; if
x < max A then max A ∈ S_B, contradicting the previous paragraph; so x > max A and the values in
(x, min B) lie in g1, are unread and different from x; so x = min B − 1. Both conclusions
contradict the choice of x. ∎

From now on "π is sortable" is used in the form "the canonical run of π is never stuck", and all
statements about modes, moves, stacks and gaps refer to the canonical run.

---

## 2. Intervals of a sortable permutation

A *bond* is a pair of adjacent entries π_i, π_{i+1} with |π_i − π_{i+1}| = 1.

**Theorem 2.1.** Let π be sortable of size n ≥ 3. Then π is **not** simple if and only if at least
one of the following holds.

* (N0) For some 1 ≤ t < n the mode at time t is 0 (equivalently {π_1, …, π_t} = [1, t]).
* (N1) π has a bond.
* (N2) For some t with 2 ≤ t < π^{−1}(1), the set {π_1, …, π_t} consists of consecutive integers.
* (N3) For some 1 ≤ t < n the mode at time t is 1, the bottom gap G at time t has |G| ≥ 2, and
  {π_{t+1}, …, π_{t+|G|}} = G.

*Proof.* Each condition gives a nontrivial interval: (N0) the first t positions if t ≥ 2, and the
positions 2, …, n if t = 1 (then π_1 = 1 and n − 1 ≥ 2); (N1) a bond is an interval of size 2 < n;
(N2) the first t positions, t < n; (N3) the positions t+1, …, t+|G|, of size |G| ≥ 2, and
|G| < n because B ≠ ∅.

Conversely let J be an interval with 2 ≤ |J| < n, occupying the positions p, …, q, with set of
values V = [u, v], and assume that (N1) fails. We show that (N0), (N2) or (N3) holds. Consider
time p − 1. The elements of V are unread and consecutive, so V is contained in one gap, and the
entries π_p, …, π_q are exactly the elements of V.

**Mode 2 at time p − 1.** The legal entries are min g0, max g0, max g1, so V ⊆ g0 or V ⊆ g1.

* V ⊆ g1. Then π_p = max g1, a b-move; at time p the mode is still 2 and g0 is unchanged, so the
  only legal entry in g1 is the new max g1 = π_p − 1. As π_{p+1} ∈ V ⊆ g1, this is a bond.
  Contradiction.
* V ⊆ g0. As long as an entry of J is still to come, g0 is nonempty, the mode is 2, and the entry
  read is the minimum or the maximum of the current g0 (a set of consecutive integers). If
  V ≠ g0(p−1), then V misses max g0(p−1) or min g0(p−1). In the first case no entry of J is the
  maximum of the current g0 (the first such entry would be max g0(p−1)); so π_p, π_{p+1} are
  successive minima, π_{p+1} = π_p + 1, a bond. The second case is symmetric. If V = g0(p−1), then
  before π_{q−1} is read the current g0 has exactly two elements, which are consecutive integers,
  and π_{q−1}, π_q are these two: a bond. Contradiction in all cases.

**Mode 1 at time p − 1**, with state (o; ∅; B) and gaps G, H. Then V ⊆ H or V ⊆ G.

* V ⊆ H. Then π_p is a u-move; at time p the mode is 2 and the new gaps g1, g2 partition
  H ∖ {π_p}. The only legal entry in g1 ∪ g2 is max g1 = π_p − 1, so π_{p+1} = π_p − 1, a bond.
  Contradiction.
* V ⊆ G. By (I4), B is popped at the first time τ at which all of G is read (the values smaller
  than min B that are unread at time p − 1 are those of G). As V ⊆ G is read at the positions
  p, …, q, we have q ≤ τ. Note that the first push on B after time p − 1, if any, is the value
  min B(p−1) − 1 = max G. Three subcases.

  (γ) min G ∈ V and max G ∈ V. Then V = G and (N3) holds with t = p − 1.

  (α) max G ∉ V. Then no entry of J is pushed on B, and B is not popped at or before time q
  (max G is still unread).
  - If also min G ∉ V: the value o+1 = min G stays unread during the positions p, …, q, so no entry
    of J is bypassed and nothing is popped; all entries of J are pushed on the stack other than B.
    So π_p is a d-move creating A = {π_p} and π_{p+1} is pushed on A: π_{p+1} = π_p − 1, a bond.
    Contradiction.
  - If min G ∈ V: V = [o+1, v] with v < max G. The entries of J are legal entries that are not
    b-moves and not u-moves (u-moves have values in H). If none of them is a d-move, the mode is 1
    during the whole of J (the mode can leave 1 only by a d-move, a u-move, or the pop of B), so all
    entries of J are l-moves and π_{p+1} = π_p + 1: a bond. Otherwise let π_{p1} = x1 be the first
    d-move among them, and o1 ≥ o the value of o at time p1 − 1. It creates g0 = (o1, x1) ≠ ∅, and
    g0 ⊆ V. From time p1 on the mode is 2 until g0 is exhausted, and each entry of J read meanwhile
    is min g0 or max g0 (pushes on B are excluded). Every element of g0 lies in V, hence is read by
    time q; so the entries π_{p1+1}, …, π_{p1+|g0|} are exactly the elements of g0 and
    p1 + |g0| ≤ q. If |g0| = 1, then π_{p1+1} = x1 − 1: a bond. If |g0| ≥ 2, the last two of these
    entries are the two elements of a set of two consecutive integers: a bond. Contradiction.

  (β) max G ∈ V and min G ∉ V. As o+1 = min G is unread during J, nothing is bypassed or popped
  during J: every entry of J is pushed, either on B or on the other stack. Not all are pushed on B
  (otherwise π_{p+1} = π_p − 1, a bond). So some entry of J is a d-move, creating a stack A that is
  still there at time q, and at time q the elements of V are distributed between A and B, with
  A ⊆ V. Now V ∪ B(p−1) = [u, max B] is a set of consecutive integers (because max V = max G =
  min B(p−1) − 1), and it equals A(q) ⊔ B(q). By (I2) this forces g1 = ∅ at time q. From time q on,
  the mode is 2 with g1 = ∅, so the only legal entries are those of g0, until g0 is exhausted; at
  that time A is popped and, as g1 = ∅, B is popped too. So this is the time τ, and all entries
  π_{q+1}, …, π_τ lie in g0(q) ⊆ G. The entries π_p, …, π_q lie in V ⊆ G. Hence π_p, …, π_τ all
  lie in G; since all of G is read by time τ and none of it before time p, {π_p, …, π_τ} = G and
  (N3) holds with t = p − 1 (|G| ≥ |J| ≥ 2).

**Mode 0 at time p − 1.** If p − 1 ≥ 1 then (N0) holds with t = p − 1. If p = 1, J is the set of the
first q positions, 2 ≤ q < n. If 1 ∈ V then V = [1, q], the mode at time q is 0, and (N0) holds.
Otherwise q < π^{−1}(1) and (N2) holds. ∎

**Annotated letters.** To each entry we attach a *letter*: the name of its move, where an l-move
followed by exactly one (resp. two) forced pops is written l′ (resp. l″), and an l-move without pop
is written l. So the letters are n, d, u, a, b, l, l′, l″. Recall that only l-moves are followed by
pops. The *word* of a sortable π is w(π) = w_1 ⋯ w_n, w_t the letter of π_t.

**Lemma 2.2 (bonds).** Let π be sortable with word w. The entries π_i, π_{i+1} form a bond if and
only if (w_i, w_{i+1}) is one of the following pairs:

1. (l, l), (l, l′), (l, l″);
2. (a, a), (a, l′), (a, l″);
3. (b, b);
4. (b, l′) where the b-move is made in mode 1;
5. (n, b), (n, l′), and (n, u) where the u-move creates an empty gap g1;
6. (d, a), (d, l′), and (d, b) where the b-move empties g1;
7. (u, b).

*Proof.* Put y = π_i and consider the state at time i. A bond means that π_{i+1} is y − 1 or y + 1,
so that value must be unread and legal. We go through the letters of y.

* y = l (no pop). Then y = o. y − 1 is read. y + 1 is the minimum of the bottom gap (of T in mode
  0), and an entry equal to that minimum is an l-move (with or without pops). So: bond ⇔ w_{i+1}
  ∈ {l, l′, l″}.
* y = l′ or l″. y − 1 is read; y + 1 is the minimum of the stack just popped, read. No bond.
* y = a. y = min A; y + 1 is read. y − 1 = max g0 (g0 ≠ ∅). It is legal; it is an a-move if
  |g0| ≥ 2 and an l-move exhausting g0 (hence l′ or l″) if |g0| = 1. Conversely an l′ or l″ right
  after a exhausts g0, so |g0| = 1 and its value is y − 1. So: bond ⇔ w_{i+1} ∈ {a, l′, l″}.
* y = b in mode 2. y = min B; y + 1 is read. If g1 ≠ ∅, y − 1 = max g1, legal, a b-move; if
  g1 = ∅, y − 1 = max A is read and no b-move is legal. So: bond ⇔ w_{i+1} = b.
* y = b in mode 1. y − 1 = max G (G ≠ ∅): a b-move if |G| ≥ 2, the letter l′ if |G| = 1 (B is
  popped). Conversely l′ right after this b exhausts G. So: bond ⇔ w_{i+1} ∈ {b, l′}.
* y = n. Mode 1, B = {y}. y − 1 = max G: as in the previous case, b or l′. y + 1 = min H if H ≠ ∅;
  an entry in H is a u-move and its gap g1 = (y, π_{i+1}) is empty exactly when π_{i+1} = y + 1.
  So: bond ⇔ w_{i+1} ∈ {b, l′} or w_{i+1} is a u-move with empty g1.
* y = d. Mode 2, A = {y}, g0 ≠ ∅ ≠ g1. y − 1 = max g0: an a-move if |g0| ≥ 2, the letter l′ if
  |g0| = 1 (not l″, as g1 ≠ ∅). y + 1 = min g1 is legal iff it is max g1, i.e. |g1| = 1, and then it
  is a b-move emptying g1; conversely a b-move right after d that empties g1 has value y + 1.
* y = u. Mode 2, B = {y}. y + 1 is in g2 or does not exist: not legal. If g1 ≠ ∅, y − 1 = max g1, a
  b-move; if g1 = ∅ no b-move is legal and y − 1 is read. So: bond ⇔ w_{i+1} = b. ∎

**Lemma 2.3.** Let π be sortable. Condition (N3) is equivalent to the negation of

* (S3) for every time t (1 ≤ t < n) at which the mode is 1 and |G| ≥ 2, a u-move occurs after time t
  and before the stack B that is single at time t is popped.

*Proof.* Fix t with mode 1 and |G| ≥ 2, where G = G(t), H = H(t), and let τ be the time at which B
is popped, i.e. (I4) the first time at which all of G is read. If {π_{t+1}, …, π_{t+|G|}} = G then
τ = t + |G|, and none of the entries π_{t+1}, …, π_τ is a u-move: a u-move is made in mode 1, the
single stack at that moment is B (B is present until time τ), and its entry is larger than max B,
hence not in G. Conversely suppose that no u-move
occurs at the times t+1, …, τ, and suppose some entry in this range is not in G; take the first one,
π_{t′}. It lies in H. At time t′ − 1 the stack B is still present. If the mode is 1, π_{t′} is a
u-move: excluded. If the mode is 2, the second stack was created after time t by a d-move (u-moves
are excluded), so B is the upper stack, and every legal entry is smaller than min B, so not in H.
Contradiction. Hence π_{t+1}, …, π_τ all lie in G, and as before {π_{t+1}, …, π_τ} = G with
τ = t + |G|. ∎

---

## 3. Words

Let Λ = {n, d, u, a, b, l, l′, l″}. The letters change the mode as follows (from the rules of §1):

| letter | mode before → mode after |
|---|---|
| n | 0 → 1 |
| d, u | 1 → 2 |
| a | 2 → 2 |
| b | 1 → 1, 2 → 2 |
| l | 0 → 0, 1 → 1, 2 → 2 |
| l′ | 1 → 0, 2 → 1 |
| l″ | 2 → 0 |

A word w ∈ Λ^n is *well formed* if, starting from μ_0 = 0, every letter is applied in a mode in
which it is allowed, giving modes μ_0, μ_1, …, μ_n, and μ_n = 0.

**Size annotation.** For a well-formed word w define vectors σ_0, …, σ_n of nonnegative integers
(σ_t has 1, 2, 3 components when μ_t = 0, 1, 2, written (T), (G, H), (g0, g1, g2)) by σ_n = (0) and
the backward rules, for the letter w_t:

| w_t | σ_t | σ_{t−1} |
|---|---|---|
| n | (G, H) | (G + H + 1) |
| l, mode 0 | (T) | (T + 1) |
| l, mode 1 | (G, H) | (G + 1, H) |
| l, mode 2 | (g0, g1, g2) | (g0 + 1, g1, g2) |
| l′, mode 1 → 0 | (T) | (1, T) |
| l′, mode 2 → 1 | (G, H) | (1, G, H) |
| l″ | (T) | (1, 0, T) |
| a | (g0, g1, g2) | (g0 + 1, g1, g2) |
| b, mode 1 | (G, H) | (G + 1, H) |
| b, mode 2 | (g0, g1, g2) | (g0, g1 + 1, g2) |
| d | (g0, g1, g2) | (g0 + g1 + 1, g2) |
| u | (g0, g1, g2) | (g0, g1 + g2 + 1) |

**Lemma 3.1 (words ↔ sortable permutations).**

(a) If π is sortable, then w(π) is well formed, its size annotation gives the sizes of the gaps of
the canonical run of π at each time, and it satisfies

* (L3) for every letter w_t = d, the component g1 of σ_t is at least 1.

(b) π ↦ w(π) is a bijection from the sortable permutations of size n onto the well-formed words of
length n satisfying (L3).

(c) In every well-formed word, the first component of σ_t is at least 1 whenever 1 ≤ t < n and
μ_t ≥ 1.

*Proof.* (c) Let 1 ≤ t < n with μ_t ≥ 1; we use induction on n − t. If μ_t = 1 the next letter is
l, b (first component of σ_t is one more than a nonnegative integer), l′ (it is 1), d (it is
g0 + g1 + 1 ≥ 1) or u (it equals the first component of σ_{t+1}, and μ_{t+1} = 2, t + 1 < n since
μ_n = 0; use induction). If μ_t = 2 the next letter is l or a (one more than a nonnegative integer),
l′ or l″ (it is 1), or b (it equals the first component of σ_{t+1}, with μ_{t+1} = 2 and t+1 < n;
induction).

(a) Well-formedness is the table of mode changes. At time n the mode is 0 and T = ∅. The effects of
the moves on the gaps listed in §1 say precisely that the sizes of the gaps at time t − 1 are
obtained from those at time t by the backward rule of the letter w_t. (For instance, for l′ in mode
2: before the move g0 has one element, and g1, g2 become G, H.) So the annotation gives the sizes of
the gaps. A d-move creates a nonempty g1: (L3).

(b) *Injectivity.* By (a) the word determines the sizes of all gaps at all times. Then the entries
are determined one after the other, together with the states: an entry with letter l, l′, l″ is
o + 1; with letter a it is min A − 1; with letter b it is min B − 1; with letter n or d it is
o + γ + 1, where γ is the size of the new bottom gap (first component of σ_t); with letter u it is
max B + γ + 1 where γ is the size of the new g1 (second component of σ_t). The new state follows
from the rules.

*Surjectivity.* Let w be well formed with (L3). Define entries x_1, …, x_n and states by the
formulas just given, starting from (0; ∅; ∅), the pops being those prescribed by the letters (l′ in
mode 1: pop B; l′ in mode 2: pop A; l″: pop A, then B; a pop of S puts o ← max S). Each backward rule increases the sum of the components by
exactly 1, so σ_0 = (n), the size of T = (0, n] in the initial state. We claim, by
induction on t, that after t steps: the state has mode μ_t; x_1, …, x_t are distinct elements of
[1, n] and form the set [1, o] ⊔ A ⊔ B with A, B sets of consecutive integers, A below B; the sizes
of its gaps (computed in [1, n]) are the components of σ_t; and the canonical run, in the state of
step t − 1, processes x_t by the move and the pops of the letter w_t. Granting this, at step n the
mode is 0 and T has size 0, so x is a permutation of [1, n], its canonical run is never stuck, and
its word is w.

The induction step is a direct check for each letter, using the backward rules, (c) and (L3). In
every case, when the mode after the step is 1 or 2, the bottom gap after the step has size ≥ 1 by
(c), so the canonical run makes no forced pop other than those of the letters l′, l″. We
write σ_{t−1}, σ_t as in the table.

* n: T = G + H + 1 and G ≥ 1 by (c) (here t < n since μ_t = 1). x = o + G + 1 lies in (o+1, n], so
  it is unread and not o + 1: an n-move. The new gaps (o, x), (x, n] have sizes G and T − G − 1 = H,
  and there is no pop as G ≥ 1.
* l (no pop): x = o + 1. In modes 1, 2 the bottom gap had size σ_t-value + 1 ≥ 2 by (c), so it
  stays nonempty: no pop. In mode 0 nothing to check.
* l′ in mode 1: the bottom gap G had size 1, so x = o + 1 exhausts it and B is popped; T = H.
* l′ in mode 2: g0 had size 1; x = o + 1 exhausts it and A is popped; the gap g1, of size
  G(σ_t) ≥ 1 by (c) (t < n since μ_t = 1), is nonempty, so B is not popped.
* l″: g0 had size 1 and g1 size 0: A and then B are popped.
* a: g0 had size g0(σ_t) + 1 ≥ 2 by (c), so x = min A − 1 = max g0 is not min g0: an a-move.
* b in mode 1: G had size ≥ 2 by (c), so x = max G ≠ min G: a b-move, no pop.
  b in mode 2: g1 had size ≥ 1, so x = min B − 1 = max g1 is unread, and it is not o + 1 since it
  is larger than max A: a b-move.
* d: G(σ_{t−1}) = g0 + g1 + 1 with g0 ≥ 1 by (c) and g1 ≥ 1 by (L3). x = o + g0 + 1 is an element
  of the gap G that is neither its minimum nor its maximum: a d-move; the new gaps have sizes
  g0, g1, and g2 = H is unchanged.
* u: H(σ_{t−1}) = g1 + g2 + 1, x = max B + g1 + 1 ∈ H: a u-move; new gaps of sizes G = g0, g1, g2. ∎

**Blocks.** Call a word over {l, a, b} *Smirnov* if no two adjacent letters are equal. Let

* C = the set of nonempty Smirnov words whose first letter is not b and whose last letter is not b;
* C° = the set of Smirnov words, the empty word included, whose first letter is not a and whose last
  letter is not b.

Define:

* a *U-block*: u l′, or u v b l′ with v ∈ C;
* a *D-block*: d v b l′ with v ∈ C°;
* a *tenure word*: a finite sequence, possibly empty, of letters l, letters b and D-blocks, in
  which no two letters l are adjacent and no two letters b are adjacent;
* a *final block*: (F1) a U-block followed by l′; (F2a) u l″; (F2b) u v b l″ with v ∈ C.

Let W_n be the set of words of length n of the form

    n T_0 U_1 T_1 U_2 T_2 ⋯ U_{r−1} T_{r−1} Φ        (r ≥ 1)

where the T_i are tenure words, the U_i are U-blocks and Φ is a final block, subject to

* (i) T_0 does not begin with the letter b;
* (ii) if r = 1 and T_0 is empty, then Φ ≠ u l″ and Φ is not of the form u (ab)^j a b l″, j ≥ 0.

A word has at most one such factorisation: after the first letter, read from left to right; a
letter l or b is a tenure letter; a letter d opens a D-block, which ends at the next l′; a letter u
opens a U-block or final block, which ends at the next l′ or l″; a letter l′ that does not close a
block is the last letter of a final block of type (F1).

**Theorem 3.2 (factorisation).** For n ≥ 3, π ↦ w(π) is a bijection from the simple sortable
permutations of size n onto W_n.

*Proof.* By Theorem 2.1 and Lemma 2.3, a sortable π of size n ≥ 3 is simple iff (N0), (N1), (N2)
fail and (S3) holds.

**Part 1: if π is simple and sortable, then w = w(π) ∈ W_n.**

*Step 1.* w_1 = n; otherwise π_1 = 1 and (N0) holds with t = 1.

*Step 2 (what follows a mode-1 time).* Let t < n be a time of mode 1, with single stack X. We
claim that w_{t+1} w_{t+2} ⋯ = T R, where T is a sequence of letters l, b and of blocks of the form
d v l′ with v a word over {l, a, b}; after each of these letters and blocks the mode is 1 with the
same single stack X; and either R begins with u, or T is empty and R = l′ is the last letter of w.

Indeed the possible letters in mode 1 are l, b, d, u, l′. After l or b the mode is 1 with the same
stack. After d the mode is 2 and X is the upper stack; the letters are then l, a, b until the first
l′ or l″. If it is l″, X is popped without any u-move since the time just before the d-move, at
which the mode was 1 and |G| ≥ 3 (a d-move creates two nonempty gaps inside G): this contradicts
(S3). So the block is d v l′, the lower stack is popped, and the mode is 1 again with single stack
X. Repeating, we reach either a letter u, or a letter l′ in mode 1; the latter pops X and leads to
mode 0, hence it is the last letter of w, by the failure of (N0). In that case, if T were nonempty,
then at time t we would have |G| ≥ 2 (each letter or block of T reads at least one element of G,
and the final l′ reads one more), and X is popped without any u-move after time t: this contradicts
(S3). So T is empty.

*Step 3 (what follows a u-move).* After a u-move the mode is 2 and the letters are l, a, b until
the first l′ or l″. If it is l″, the mode is 0 and the word ends ((N0) fails). If it is l′, the
mode is 1.

*Step 4 (shape).* By Steps 1–3, w = n T_0 B_1 T_1 B_2 ⋯, where each B_i = u v_i λ_i with v_i a word
over {l, a, b} and λ_i ∈ {l′, l″}, each T_i is as in Step 2, and the word ends either with a block
B_r with λ_r = l″, or with a block B_r with λ_r = l′ followed by the single letter l′. There is at
least one block (r ≥ 1): otherwise w = n l′ and n = 2.

*Step 5 (no bond).* We now use Lemma 2.2: w contains none of the pairs listed there.

Inside a block d v l′ or u v λ: v is Smirnov (pairs 1, 2, 3); the last letter of v is not l and not
a (pairs (l, l′), (l, l″), (a, l′), (a, l″)), so v is empty or ends with b.
- For a block d v l′: v is not empty (pair (d, l′)), so v = v° b with v° Smirnov not ending with b;
  and v° does not begin with a (pair (d, a)). So v° ∈ C° and the block is a D-block.
- For a block u v λ: v does not begin with b (pair (u, b)). So either v is empty, or v = v° b with
  v° nonempty, Smirnov, not beginning with b and not ending with b, i.e. v° ∈ C.
  If λ = l′ this is a U-block. If λ = l″, the gap g1 is empty when l″ is read; either it was empty
  from the u-move on, then v contains no b, so v is empty and the block is u l″ (F2a); or v contains
  a b and the block is u v° b l″ (F2b).

In the sequences T_i there are no adjacent l l or b b (pairs 1, 3), so they are tenure words, and
T_0 does not begin with b (pair (n, b)): condition (i). If r = 1 and T_0 is empty, the word is n Φ;
Φ = u l″ is impossible, because its u-move creates an empty g1 (pair (n, u) of item 5). So far
w has the required form and satisfies (i) and the first half of (ii).

*Step 6 ((N2) fails).* Suppose r = 1, T_0 empty and Φ = u (ab)^j a b l″. No letter before the last
one is an l-move, so π^{−1}(1) = n; at time n − 1 all read values are in the two stacks and g1 is
empty (the last letter is l″), so {π_1, …, π_{n−1}} = A ⊔ B is a set of consecutive integers, and
n − 1 ≥ 2: (N2) holds, a contradiction. This gives the second half of (ii). So w ∈ W_n.

**Part 2: every w ∈ W_n is the word of a simple sortable permutation.**

Let w ∈ W_n, factorised as above. Following the table of mode changes: the mode is 1 after n, stays
1 along tenure letters, is 2 inside D-blocks, U-blocks and final blocks and returns to 1 after the l′
closing a D-block or a U-block; the final block ends in mode 0. So w is well formed, and
μ_t ≥ 1 for 0 < t < n.

*(L3).* Let w_t = d. Its D-block is d v b l′, and after the closing l′ the mode is 1 at a time < n,
so by Lemma 3.1(c) and the backward rule for l′ the component g1 is ≥ 1 just before l′. Going
backward through b v, the component g1 does not decrease. So g1 ≥ 1 at all times inside the
D-block, in particular at time t.

By Lemma 3.1(b), w = w(π) for a unique sortable π, and by Lemma 3.1(a) the components of the σ_t are
the sizes of the gaps of its canonical run. We record, by the same backward argument:

* (★) inside a D-block, a U-block, or a final block of type (F1), g1 ≠ ∅ at all times after the
  opening letter and before the closing l′; inside a final block u v b l″ (F2b), g1 ≠ ∅ at all
  times from the u-move until just before the last b, and g1 = ∅ after that b (backward rule of
  l″); inside u l″ (F2a), g1 = ∅.

We check that π is simple.

*(N0) fails*: μ_t ≥ 1 for 0 < t < n.

*(N1) fails.* We verify that no pair of adjacent letters of w is in the list of Lemma 2.2.
- Pairs inside a block, after its first letter: the letters of v b are Smirnov (v does not end with
  b), so no (l, l), (a, a), (b, b); the closing l′ or l″ is preceded by b, and this b-move is made
  in mode 2, so pairs (l, l′), (l, l″), (a, l′), (a, l″) and item 4 do not occur.
- Pairs (d, ·): the next letter is not a and not l′; it is l (not in the list) or b, and in the
  latter case, whether this b is the first letter of v or the b after an empty v, it does not
  empty g1 by (★).
- Pairs (u, ·): the next letter is l′ or l″ (not in the list), or the first letter of v ∈ C, which
  is not b.
- Pairs inside a tenure word, or between a tenure word and the adjacent blocks: (l, l) and (b, b)
  are excluded by definition; (l, b), (b, l), (l, d), (b, d), (l, u), (b, u) and all pairs
  beginning with l′ are not in the list. A tenure letter b (made in mode 1) is never followed by l′ or l″, because a tenure
  word is followed by a block, which begins with u.
- Pairs (n, ·): the next letter is the first letter of T_0, i.e. l, or d, but not b by (i); or, if
  T_0 is empty, the letter u of U_1 or of Φ. In the latter case g1 is nonempty after this u-move
  by (★), except for Φ = u l″ with r = 1, which is excluded by (ii). The next letter is not l′.
- The pair (l′, l′) at the end of a final block of type (F1) is not in the list.

*(S3) holds.* The times 1 ≤ t < n of mode 1 are: the times inside the tenure words T_0, …, T_{r−1}
(including their beginnings, and the times just after the l′ closing a D-block), and, for a final
block of type (F1), the time just before the last letter. At the latter time |G| = 1 (backward rule
of l′), so nothing is required. For a time t inside a tenure word T_i, the stack X single at time t
stays in place until the end of T_i (letters l, b cause no pop, and the l′ closing a D-block pops
the lower stack only), and the next letter after T_i is a u-move. So (S3) holds.

*(N2) fails.* The value 1 is the first l-move (letters l, l′, l″), so we look at the times
2 ≤ t < t_1, where t_1 is the position of the first such letter. If w_2 = l there is nothing to
check. Otherwise w_2 = d (T_0 begins with a D-block) or w_2 = u (T_0 is empty), and t_1 lies inside
that block, at the latest at its closing letter. For 2 ≤ t < t_1 the mode is 2 and o = 0, so
{π_1, …, π_t} = A ⊔ B, which is a set of consecutive integers iff g1 = ∅ at time t. By (★) this
does not happen in a D-block, in a U-block, or in a final block of type (F1); the block u l″ after
n is excluded by (ii); in a final block Φ = u v b l″ (so r = 1 and T_0 is empty) it happens only at
time n − 1, and n − 1 < t_1 iff v contains no letter l; a word of C without l is of the form
(ab)^j a, and this is excluded by (ii).

So π is simple (Theorem 2.1, Lemma 2.3) and w(π) = w.

**Conclusion.** By Part 1, w maps the simple sortable permutations of size n into W_n; this map is
injective by Lemma 3.1(b), and onto W_n by Part 2. ∎

---

## 4. Counting W_n

Let x mark the length of words.

**Smirnov words.** For m ≥ 1 let e_m (resp. f_m) be the number of Smirnov words of length m over
{l, a, b} with a prescribed first letter and a prescribed last letter, when these two letters are
equal (resp. different). Removing the last letter gives e_1 = 1, f_1 = 0 and, for m ≥ 2,
e_m = 2 f_{m−1}, f_m = e_{m−1} + f_{m−1}. With E = Σ e_m x^m and F = Σ f_m x^m,

    E = x + 2xF,   F = x(E + F),

hence

    E = x(1−x)/((1+x)(1−2x)),   F = x^2/((1+x)(1−2x)),   E + F = x/((1+x)(1−2x)).

* C: first letter in {l, a}, last letter in {l, a}: 2 e_m + 2 f_m words of length m ≥ 1, so
  C(x) = 2(E + F) = 2x/((1+x)(1−2x)).
* C°: the empty word, and first letter in {l, b}, last letter in {l, a}: e_m + 3 f_m words of
  length m ≥ 1, so C°(x) = 1 + E + 3F = ((1+x)(1−2x) + x(1−x) + 3x^2)/((1+x)(1−2x))
  = 1/((1+x)(1−2x)).

**Blocks.**

    U(x) = x^2 + x^3 C(x) = x^2 (1−x)/((1+x)(1−2x)),          (U-blocks)
    D(x) = x^3 C°(x)      = x^3/((1+x)(1−2x)).                 (D-blocks)

**Tenure words.** Let 𝒯 be the generating function of all tenure words and Y that of the tenure
words beginning with l; by the symmetry l ↔ b, Y also counts those beginning with b. Splitting by
the first letter or block,

    𝒯 = 1 + 2Y + D𝒯,      Y = x (1 + Y + D𝒯)

(after a first letter l comes nothing, a tenure word beginning with b, or a D-block followed by an
arbitrary tenure word). So Y = x(1 + D𝒯)/(1−x), 𝒯 = (1 + D𝒯)(1+x)/(1−x), and

    𝒯 = (1+x)/(1 − x − (1+x)D) = (1+x)(1−2x)/(1 − 3x + 2x^2 − x^3),
    Y = x𝒯/(1+x).

The tenure words not beginning with b are counted by

    𝒯_0 = 𝒯 − Y = 𝒯/(1+x) = (1−2x)/(1 − 3x + 2x^2 − x^3).

**Final blocks.**

    Φ(x) = x U(x) + x^2 + x^3 C(x) = (1 + x) U(x) = x^2 (1−x)/(1−2x).

**Assembly.** By the uniqueness of the factorisation, the words n T_0 U_1 T_1 ⋯ U_{r−1} T_{r−1} Φ
(r ≥ 1) satisfying (i) are counted by x 𝒯_0 Φ / (1 − U𝒯). Now

    1 − U𝒯 = (1 − 3x + 2x^2 − x^3 − x^2(1−x))/(1 − 3x + 2x^2 − x^3)
           = (1 − 3x + x^2)/(1 − 3x + 2x^2 − x^3),

so

    x 𝒯_0 Φ/(1 − U𝒯) = x · (1−2x) · x^2(1−x)/(1−2x) · 1/(1 − 3x + x^2) = x^3 (1−x)/(1 − 3x + x^2).

Condition (ii) removes the words n u l″ (length 3) and n u (ab)^j a b l″ (length 2j + 5, j ≥ 0),
each of which is among the words just counted, exactly once. Therefore

    Σ_{n≥3} |W_n| x^n = x^3 (1−x)/(1 − 3x + x^2) − x^3 − x^5/(1−x^2).

**Fibonacci.** From F_{k+2} = 3F_k − F_{k−2} and F_1 = 1, F_3 = 2 we get
(1 − 3x + x^2) Σ_{m≥0} F_{2m+1} x^m = F_1 + (F_3 − 3F_1) x = 1 − x, i.e.

    x^3 (1−x)/(1 − 3x + x^2) = Σ_{n≥3} F_{2n−5} x^n.

Hence |W_3| = F_1 − 1 = 0 and, for n ≥ 4, |W_n| = F_{2n−5} − [n odd]; in one formula
|W_n| = F_{2n−5} − [n odd] for all n ≥ 3. With Theorem 3.2 this proves the Theorem:

    a_n = F_{2n−5} − [n odd]   (n ≥ 3).

(The "−1 for odd n" comes from the words n u (ab)^j a b l″. They are the words of the permutations
of odd size n = 2j + 5 = 2k + 1 given by π = k+1, 2k+1, k, 2k, k−1, 2k−1, …, 2, k+2, 1, for
instance 35241 and 4736251, whose first n − 1 entries form an interval.) ∎

---

## 5. Computer checks (not used in the proof)

All in `scripts/`; logs in `logs/`.

| what | script | range |
|---|---|---|
| Lemma 1.2: canonical run succeeds ⇔ some run of the machine sorts π (exhaustive search over runs) ⇔ π ∈ Av(B) (Prop. 8.2 of the paper) | `check_machine.py` | all permutations, n ≤ 8 (runs), n ≤ 9 (patterns) |
| Lemma 3.1: decoding, size annotation, and the count of well-formed words with (L3) | `check_structure.py` | all sortable π, n ≤ 12 (count of words: n ≤ 9) |
| Lemma 2.2 (bond table), Theorem 2.1 (N0–N3), Lemma 2.3 | `check_structure.py` | all sortable π, n ≤ 12 |
| Theorem 3.2: the decoded words of W_n are exactly the simple permutations of Av(B), found independently by brute force (`simples.c`, pattern containment) | `check_grammar.py` | n ≤ 14 |
| §4: the series, by exact integer power-series arithmetic | `count.py` | n ≤ 300 |
