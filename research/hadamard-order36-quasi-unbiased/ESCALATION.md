# Assessment

**DONE.** The requested pair exists. The proof in Lean gives eight
mutually quasi-unbiased Hadamard matrices of order 36 at (9,144). The
prescribed-first-matrix optimum is also eight. I consider the existence
question closed, and the unrestricted optimization considerably harder.

**Harder follow-up.** Determine the unrestricted maximum. The first
unresolved decision from below is whether nine such matrices can coexist.
Every family of nine would have to avoid the first certified matrix, even
up to signed row and column equivalence. Indeed a common signed column
permutation and separate signed row permutations preserve all the required
absolute cross entries and can carry an equivalent member to the prescribed
one.

**Single best lead.** Search other ternary self-dual codes of length 36.
Section 3 of [proof.md](proof.md) shows that every family embeds in one.
For any one code, group full-support words modulo sign and split by parity.
Within one parity the possible distances are multiples of six. This follows
from self-orthogonality and the even difference in the counts of minus signs.
After identifying antipodes, different lines can therefore conflict across
bases only at distance 6 or 30. Enumerate orthogonal bases as in the
fixed-matrix checker, join disjoint bases without these conflicts, and
search for a 9-clique. Codes of minimum distance at least nine remove
the conflict test because differences and sums are also codewords.
A global exclusion needs coverage of all relevant codes or a stronger
structural bound. Neither follows from the search on this one code.
