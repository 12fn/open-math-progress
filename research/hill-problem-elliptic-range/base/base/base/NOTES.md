# Work log (UTC, 2026-12-21 on the workspace clock)

03:03–03:05. Read Aydin & Batkhin arXiv:2410.21245v2, especially
§§2.1–2.4, before using the probe numbers. The shortlist asks for the
apocentre family only. Equations (6),(7),(9), Step 5 and the lead-in to
§2.4.2 conflict with the printed labels in the conjecture. Use the two
vertical planes. Only SHORTLIST.md and NOVELTY.md are present in scout.
No external numerical packages needed. systemd scope test succeeded.

Plan: use complex Hopf coordinates in a rotating gauge, sections both at
the apex and at the regularized collision, reversibility to reduce to one
apex-to-collision fundamental matrix. Validate only linear data and its
parameter derivative, then use analytic division and IFT to obtain the
nonlinear families. No existence claim checked yet.

03:07. probe.py (classical RK4 in KS time) refined the target and
suggested four slope bounds. The scout's slope was not specified as
dS/dΓ. For that particular derivative I get about 0.19949. check.py
passed at the first bracket, using Taylor series in tan(φ/2), complex
Cauchy tails and integer intervals. The certificate includes guesses for
the partial transfer and its h derivative from the probe. Next: a second
validated integration in KS time, starting at collision, event correction,
and independent tests of the resonance and both families. Need to audit
all formulas and prove the analytic argument in full before calling done.

03:11. verify.py passed with Γ differentiation, a Picard enclosure,
Taylor-Lagrange remainder, event isolation for V=0 and adjugate inversion.
The time derivative of the event is included. Both checkers agree on all
bounds. Compiled the abstract analytic IFT and primitive period theorems
in Lean. Initial attempts at calculus rewrites had typeclass and projection
inference errors, resolved by explicit composition and convert!. The kernel
reports only the three permitted dependencies. A full mechanization of the
analytic KS flow, interval implementations and all geometric conclusions
is beyond this formal component. Next: write the proof, test mutations,
audit, repeat priority check.

03:20. Both checkers accepted the certificate and rejected the two
mutations in mutate.py (perturbed derivative and failed bracket).
Wrote proof.md with the KS lift, section charts, integer-integration
bounds, analytic continuation, clearance and period proof. Added Lean
results on unique crossing, the two-return block, position projection
and simultaneous clearance. A broad simp rewrite initially broke the
linear block proof. Applying congruence before simplification fixed it.
The formal fragment compiles with only the allowed dependencies.

Priority recheck under way. arXiv shows v2. OpenAlex reverse query got
HTTP 429. Retrieved the 17 individual records identified by the scout
and confirmed they cite the source. Consulted OpenCitations, Semantic
Scholar, literature, OEIS, MathOverflow and public AI-work lists. The
armchair repository screen found no target, other screens ongoing.

03:25. Finished PRIOR.md, README.md, CONJECTURES.md and ESCALATION.md.
No already-settling result surfaced in the recheck. All six repository
screens completed, including open-math-agents and armchair-mathematics.
No downloaded corpus retained. Final probe replay (now deriving the
bracket from the Newton estimate) matched certificate.txt byte for byte.
Removed an apex-only diagnostic from collision output. Rechecked the
trace identity in §3, made the half-angle tail constants executable
with exact rational comparisons, and reran mutate.py. Both positive
and all four negative tests passed. Lean recheck passed. Current result
is the full local apocentre branch plus a distinct near-origin branch,
using the two vertical planes. No explicit amplitude range or global
continuation has been established.
