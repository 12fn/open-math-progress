# Counting signed words that reach the identity by cdr

**Theorem.** Let $`a(n)`$ count the signed permutations in Definition 5.3
of Adamyk et al. that are cdr-sortable. Then

```math
(a(7),a(8),a(9),a(10)) =
(216716,\ 3509912,\ 63560355,\ 1274757190).
```

This is a computer-assisted finite theorem. There are two separate ways to
verify it below. The first constructs the exact set from scratch and the
second checks a proposed characteristic function. Neither requires trusting
the program that generated the certificates.

## 1. Moves on words

We use the inverse-image word of [Adamyk et al., §§1 and 5](https://arxiv.org/pdf/1410.2353v4).
Every ordering of the magnitudes $`1,\ldots,n`$, with independent signs,
specifies one signed permutation. Indeed these are the preimages of the
positive numbers, and the preimages of their negatives are forced by
negating the given ones. Write $`I_n=[1,\ldots,n]`$ and let $`F`$
reverse and negate a word. Thus $`F^2`$ is the identity and
$`F(UV)=F(V)F(U)`$. Spaces in word formulas indicate concatenation.

For $`1\le k<n`$ the two copies of context $`k`$ are on the letters
of magnitudes $`k,k+1`$. The lower magnitude has its pointer on the
right when positive, the higher one on the left when positive. Changing
the sign changes the side and negates the pointer. This applies the
displayed formulas for $`\lambda,\rho`$ on p. 5 to the internal pointers
only, each having two occurrences counting signs. The sentence there
about the sides at $`\pm1,\pm n`$ needs this qualification. For example, when $`n\ge2`$,
$`-1`$ has context 1 on the left, as required for the first move in
Example 5.12, and $`-n`$ has context $`n-1`$ on the right. Both endpoint
conventions are tested by the [OEIS example at length two](https://oeis.org/A260511).
No boundary context is allowed. See also the proof of Theorem 5.11, p. 21.

Two occurrences of opposite sign, as required in Definition 5.1, therefore
have just the following forms. Here $`x`$ occurs before $`y`$ and the
order within the displayed unordered pair is arbitrary.

| occurrences | $`\{x,y\}`$ | input | output |
|---|---|---|---|
| both right | $`\{k,-(k+1)\}`$ | $`L\ x\ M\ y\ R`$ | $`L\ x\ F(M y)\ R`$ |
| both left | $`\{-k,k+1\}`$ | $`L\ x\ M\ y\ R`$ | $`L\ F(x M)\ y\ R`$ |

The blocks $`L,M,R`$ may be empty. All magnitudes are preserved. Call
$`(k,k+1)`$ and $`(-(k+1),-k)`$ **adjacencies**. Equivalently the two
successive signed letters satisfy $`a_{i+1}=a_i+1`$, as in Definition 1.3.

## 2. First verification by inverse moves

**Inverse rule.** In a word $`v`$, choose an adjacency $`a,b`$ and its
intervening gap $`g`$. Choose any of the other gaps $`t`$, including
either end of the word. Apply $`F`$ between $`g`$ and $`t`$. The set
of words obtained in this way is exactly the set of one-step predecessors
of $`v`$.

*Proof.* The right-pointer move makes the pair $`x,-y`$, an adjacency.
Its left cut is now the gap in that pair. The left-pointer move makes
$`-x,y`$, an adjacency with the right cut in the pair. The other cut
is distinct because at least one letter was reversed. Reapplying $`F`$
on the same interval recovers the predecessor.

Conversely, when $`t>g`$ write the input to the inverse rule as
$`L\ a\ b\ M\ R`$, cutting after $`M`$. The new word is
$`L\ a\ F(M)\ {-b}\ R`$. The letters $`a,-b`$ form a right-pointer
pair for either sign of the original adjacency. The legal forward move
recovers $`v`$. For $`t<g`$ write $`v=L\ M\ a\ b\ R`$ and cut before
$`M`$. The result $`L\ {-a}\ F(M)\ b\ R`$ has the left-pointer pair
$`-a,b`$ that restores $`v`$. This includes single-letter reversals. ∎

For each length independently, begin with reached set $`D=\{I_n\}`$ and
pending set $`P=D`$. Take a nonempty batch $`B\subseteq P`$. If $`Q`$
is the union of its one-step predecessor sets, replace

```math
(D,P)\longmapsto (D\cup Q,\ (P\setminus B)\cup(Q\setminus D)).
```

The right-hand side uses the old $`D`$. Every reached state is sortable
by construction, including the seed by the empty sequence. The processed
set $`D\setminus P`$ gains exactly $`B`$ and loses nothing at each
update. All predecessors of a processed state are in $`D`$.
Since only $`2^n n!`$ valid words exist, the updates terminate. Once
$`P=\varnothing`$, the reached set contains the identity and is closed
under predecessors. Induction on the length of a sorting sequence shows
that it contains every sortable state. This proves equality without any
assumption about the absence of cycles.

### Realization in check.cpp

A row is an unsigned word in lexicographic order. A sign code $`s`$
has bit $`k-1`$ set exactly when **magnitude** $`k`$ is negative.
Each row has a reached and a pending bitmap. Decoding an unsigned rank
chooses among the unused magnitudes in increasing order. With $`j`$
letters left, each choice has exactly $`(j-1)!`$ completions. This
explains division with remainder in `decode` and the inverse sum in
`encode`, which counts smaller letters to the right. The checker also
tests every rank round trip. Rank zero and sign zero encode $`I_n`$.

A batch is the pending bitmap of a single row copied out and cleared
before expanding. Thus new work at that rank survives. Repeated scans
stop after a scan with no batch. In `expand` the gap test takes ascending
consecutive magnitudes with both sign bits clear or descending consecutive
magnitudes with both set. It ranges over all other cuts. The unsigned
interval is reversed and its magnitudes have their sign bits toggled by
XOR. Inserting a previously unseen bit into both maps realizes the update
above. Duplicate ways to generate one word never count it twice.

For $`n\le10`$ a row occupies at most 16 words of 64 bits in this
checker. The fixed signs on an adjacency leave at most $`2^{10-2}=256`$
possibilities. Row offsets in the internal bitmap are less than
$`10!\cdot16=58{,}060{,}800`$. Ranks and these offsets fit signed
32-bit integers. The bit offset within a 64-bit word is always between
0 and 63, and the bit-setting operand is unsigned 64-bit. Counts use
64-bit unsigned integers. The search likewise uses 64-bit totals and
size-based byte offsets. These bounds refer to the specified range
and the 64-bit build in RESULT.md.

## 3. Second verification by local equations

**Strict progress.** In a right-pointer move one has $`x+1=-y`$
and $`y+1=-x`$. The old cut just after $`x`$ cannot break an adjacency
because its next letter would have to be $`-y`$, yet the unique letter
of that magnitude is $`y`$. The same argument after $`y`$ uses $`-x`$.
For left pointers $`y-1=-x`$ and $`x-1=-y`$, excluding old adjacencies
at the cuts immediately before $`y`$ and $`x`$. An outer cut breaks
nothing. Inside the reversed block any pair $`a,a+1`$ becomes
$`-(a+1),-a`$, still an adjacency. The inverse-rule proof exhibited a new
adjacency at a cut in both cases. Hence the number of adjacencies
strictly increases, and for $`n\ge1`$ every path has length at most
$`n-1`$.

For a proposed bit $`b(w)`$ on each valid word, check

```math
b(w)=[w=I_n]\ \lor\ \bigvee_{w\to v} b(v).
\qquad\text{(1)}
```

Any actual path to the identity forces its starting bit to be one by
backward induction. Conversely, from a marked nonidentity word (1) gives
a marked successor. Strict progress precludes continuing forever, so
the identity must be reached. For the negative cases, (1) directly ensures
that the zero set excludes the identity and is forward closed. The bits therefore supply witnesses for
all yes instances, by taking any first move with a set destination bit,
and simultaneous exclusion certificates for all no instances.

### Realization in local.py

The Python checker reads one full layer at a time into a dictionary with
keys generated by `itertools.permutations`. It uses neither C++ ranking
routine. A row is a nonnegative integer with bit $`s`$ for word $`s`$.
For each choice of a positive letter and a negative letter with consecutive
magnitudes, it tests both possible positional orders through their
indices in the word. If the positive magnitude is smaller both cuts
are on the right, otherwise both are on the left. The destination row is
the corresponding unsigned interval reversal at unchanged length.
For each such candidate it pulls the destination bitmap back along
$`s\mapsto s\mathbin{\mathrm{XOR}}\delta`$, where $`\delta`$
selects the magnitudes inside the interval, then intersects with
the two required sign conditions. Union with the identity bit and all
other candidates gives exactly the right side of (1).

To see the bitmap calculation explicitly, toggling sign coordinate
$`k`$, numbered from zero, exchanges indices $`s`$ and $`s+2^k`$
for every $`s`$ with that coordinate zero. If $`H`$ selects these
lower indices and $`d=2^k`$, the integer expression
`((win & H) << d) | ((win >> d) & H)` exchanges precisely those bits.
Every exchanged pair lies within the row. The Python complement in
$`H`$ has ones beyond the row but no higher bits of a valid row can
contribute. Candidate results are also masked by the finite negative
selector. Composing the exchanges for the set bits of $`\delta`$
gives the required XOR. The checker compares the entire integer, including
zero padding, then independently recomputes the histogram and total.

## 4. How the proposed bits were obtained

For completeness, the forward search uses the following reduction. Fix an
adjacency with magnitudes $`k,k+1`$. Contract it by erasing the letter of
magnitude $`k+1`$, keeping the signed $`k`$, and lowering all larger
magnitudes by one without changing their signs. Its inverse expands
$`+k`$ to $`k,k+1`$ and $`-k`$ to $`-(k+1),-k`$, increasing larger
magnitudes by one.

**Contraction preserves and reflects sortability.** The pointer internal
to this pair is unusable because its signs agree. At the two outer ends
of the expanded block the remaining pointers are those of the contracted
letter, with internal context indices below $`k`$ unchanged and indices
at least $`k`$ in the contracted word increased by one in the expansion.
Indeed for the positive block the outer sides carry the predecessor
context of $`k`$ and the successor context of $`k+1`$ when present.
The negative block reverses these sides and signs. All other letters
have the same corresponding pointers under this relabelling. Thus legal
contexts correspond bijectively and neither cut splits the block.
A reversal that contains the block reverses and negates it into the
opposite expansion. A reversal disjoint from it leaves it intact.
Every step therefore commutes with expansion, in both directions, and
identity expands to identity. Iterating proves the claim, including when
a move creates more than one adjacency.

For each unsigned ordering, `search.cpp` considers every sign mask. It
accepts the identity directly and otherwise tries the opposite signs of
each consecutive pair of magnitudes. After the indicated forward move
it contracts the freshly made pair and reads the previously computed
length $`n-1`$ bit. The order of the surviving magnitudes is ranked by
counting unused smaller entries, skipping the erased one. The sign code
is XORed with the interval mask and the erased bit is deleted. These
operations are exactly contraction. At length one only $`[1]`$ is accepted.
Induction on length now proves the recurrence. Both verification methods
in §§2–3 work at fixed length and bypass this reduction.

## 5. Certificate and finite conclusion

In `truth.bin` concatenate lengths 1 through 10. Within a length, store
the unsigned rows in lexicographic order, each in
$`\lceil 2^n/8\rceil`$ bytes, little-endian, with bit zero at the low
end. Unused high bits are zero. No hashing or sampling is involved.

In `counts.txt`, `P n a b c0 ... cn` records the numbers of marked words
whose first two magnitudes are $`a,b`$ by number of negative letters
$`0,\ldots,n`$. The missing second magnitude at length one is encoded
as 0. After the lexicographically ordered prefixes, `T n total` gives
the row sum over all prefixes and weights. The prefixes and weights
partition the words. Both checkers reject missing or extra data.

The following is the output of the exhaustive counts, with the size of
the input space alongside. Both independent checks accepted the entire
bit table and all histogram cells. See [README.md](README.md) for replay.

| $`n`$ | $`2^n n!`$ | $`a(n)`$ |
|---:|---:|---:|
|1|2|1|
|2|8|3|
|3|48|15|
|4|384|120|
|5|3840|1227|
|6|46080|15188|
|7|645120|216716|
|8|10321920|3509912|
|9|185794560|63560355|
|10|3715891200|1274757190|

The last four rows prove the stated finite result. ∎
