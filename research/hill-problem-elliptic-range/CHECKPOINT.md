# Checkpoint, 21 December 2026 (Denver)

**DONE for [TARGET.md](TARGET.md).** There was no earlier checkpoint in
this directory. The prior-work check (unpublished note) came first. No existing
settlement surfaced. The OpenAlex reverse query was rate limited, so I
checked the 20 individual citing records identified from the supplied
searches. Some overlap checks were metadata only. I found the band proof,
scripts, certificates and Lean files in the supplied tree. The mentioned
audit-opus/AUDIT.md and limits.log were absent here and are unnecessary
for the proof.

## State and evidence

[README.md](README.md) summarizes [proof.md](proof.md). The main
change from the proposed plan was to compute the splitting analytically
at the regular endpoint of the scaled linear equation,
$\epsilon=h^{3/2}/\sqrt2=0$. The two rotations differ at second
order there. In scaled position and momentum coordinates the two
limiting slope magnitudes are $\sqrt{15/9}$ at P and $\sqrt{9/15}$
at C. Fifteen analytic functions of $\epsilon$ detect the exclusions.
For curvature use the derivative numerator of the squared sum of
the derivative ratio and its reciprocal. This has a polynomial formula
in the quadratic data and their derivatives. Its nonidentity follows
from the splitting. Finiteness holds even down to height zero.

The companion column is used as a basis vector. Its vanishing would
imply a forbidden return under the $`q`$th power. The physical argument
uses every C event for clearance, every shorter return count for
minimality, and three limiting P vertices and one C point for affine
independence. The chord count and inclusion–exclusion give (17) with
$4+m_J(2^{\omega(q)}+6q^{2/3})$ error including the companion losses.
All parts of the success rule have proofs.

* [verification.log](verification.log) records the exact expansion check
  and sequential Lean 4.33.1 replay. All seven Lean files passed.
  The 37 printed dependency reports use only standard axioms.
* [band.log](band.log) records the optional independent verification with
  both supplied ODE integrators, the two interpolation methods and direct
  slope tests. [FORMAL.md](FORMAL.md) maps the checks to the proof and
  lists the parts that are on paper. Reproduction commands are in
  [README.md](README.md).
* No changes were made inside base/. The new proof is self-contained
  mathematically and does not need a numerical search. There is no
  full Lean theorem or claim of external refereeing.

## Shortcuts and limitations

A global pair of analytic angles would require ellipticity across
all the cuts. There is no such hypothesis. The scalar term in the
averaged return at order two also fails to separate the indices.
Keeping the cubic term via the inverse identity resolves that degeneracy.
The local band proof's uniform graph derivative bound would require
extra work at endpoints with singular graph coordinates. The lattice
argument only uses distinct chord slopes and total variation. Counting
the half turn alone could miss shorter odd factors of the period.
The primitive-root test rules them out. The development checks needed
minor Lean fixes for type inference in real interval filters and
normalization of a finite sum. All were repaired and replayed.

## Remaining steps

No unresolved step is known for the requested theorem. A fresh review
can start with (5)–(9) for the sign and scale, (11)–(14) for curvature
and reversibility, then the physical argument in §§7–8. The supplied
band replay provides an alternative nonidentity witness. Extensions
outside this task would require new work. For example, at a simultaneous
zero of both projected factors one would need to analyze the higher-order
two-variable shooting equations. The current proof makes no prediction
there. No continuation or optimality of the error term was sought.
