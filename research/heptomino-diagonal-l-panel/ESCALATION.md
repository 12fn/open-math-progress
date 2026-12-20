# Assessment

**DONE.** The 135-tile construction answers the record question directly. Exhaustion of all smaller candidates proves optimality. The enumeration at equality and the 24 explicit solutions agree. The remaining distinction is verification level, since the exhaustive upper bound on the number of solutions is computer-assisted outside Lean.

The most useful lead was to cut on four consecutive diagonals. The tile spans exactly five. This forces the assignment of every tile to one sweep and turns the middle into a test of complementary sets of cells.

**Harder follow-up.** Determine the full set of integer pairs `0 < w < W` admitting such a tiling by this heptomino, with no area cap. For each fixed arm width the interface away from the ends and turn suggests a finite-state approach. A uniform characterization as the width varies would go beyond the finite minimum computation.
