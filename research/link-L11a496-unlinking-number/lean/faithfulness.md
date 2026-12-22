# What Lean checks

Run from the task directory with the prebuilt Mathlib in the specified FC checkout.

~~~bash
export FC=~/lean/formal-conjectures
systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 bash lean/run.sh
systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 python -B lean/mutate.py
~~~

The runner reads the checkout's toolchain file and adds the existing package
build directories to `LEAN_PATH`. It runs Lean 4.33.1 on [Verify.lean](Verify.lean).
Everything is in namespace `L496`. Large closed computations use
`decide +kernel`. The file prints the dependencies of the principal
theorems. The only axioms reported are `propext`, `Classical.choice` and
`Quot.sound` or subsets. The mutation test first compiles the unchanged
file, then checks that the indicated computed propositions become false
under four separate corruptions. It runs on temporary files under `lean/`.

## Correspondence with the proof and literature

- `pd` transcribes `pd_notation_vector` of
  [L11a496{0,0}](https://knotinfo.org/linkinfo/results.php?searchmode=singleknot&desktopmode=0&mobilemode=0&submittype=singleknot&singleknot=L11a496%7B0%2C0%7D)
  in [LinkInfo order](https://knotinfo.org/linkinfo/descriptions/pd_notation_vector.html).
  `initial` contains the three cyclic label intervals. `checkPD` checks
  that each row connects consecutive labels on each strand, with an
  unambiguous overpass direction, that the incoming labels cover all
  visits exactly once, and that every edge occurs once over and once
  under. `connectedPD` checks the two component adjacencies that suffice
  for connectedness. `Row.pos` means the fourth label precedes the
  second along its strand.
- `checkRegions` verifies that the two partitions into cyclic lists
  follow the four counterclockwise corners of every row, the Euler
  count and the distinctness of opposite faces.
  `incidence` is an endpoint difference on the white graph. `G` sums
  the outer products, `matrix` omits the last white region, and `minors`
  uses the symmetric three-by-three determinant formula.
  This is the lattice in [McCoy–Park §2](https://arxiv.org/pdf/2603.10732v2#page=3).
  `sigma` uses the [Gordon–Litherland formula in Bulai §2.2](https://arxiv.org/pdf/1701.01386v1#page=4)
  for this coloring. `diagram` proves the diagram checks, the list of
  positive rows, rank, matrix, minors and numerical signature formula.
- `Seven` is an integer vector indexed by `Fin 7`. `D` is its ordinary
  dot product, and `paired` identifies coordinates 0–2 with 3–5 in order.
  This is [McCoy–Park Theorem 6(ii)](https://arxiv.org/pdf/2603.10732v2#page=4)
  in its supplied orthonormal basis with one-based indices shifted by one.
  `Fits` asks only for three such vectors with six prescribed dot
  products. These are necessary for the embedded basis. We do not
  require the additional clause (i). `compress` proves that dropping
  the duplicates gives the form `B` on `Vec` with weights 2,2,2,1.
- `nonembedding`, `noFit` and `latticeFromPD` quantify over unbounded
  integers. Lean uses a short variant of the argument in [§2](../proof.md).
  If the fourth entry of $`x`$ vanishes, the first three entries of
  $`x-z`$ would have squares summing to seven, since
  $`B(x-z,x-z)=4+7+4=15`$ and $`z_4^2=1`$.
  `impossibleSeven` rules this out by bounding each square. Hence the
  fourth entry of each short vector consumes its full square length.
  The resulting product cannot be zero. `latticeFromPD` takes the
  six entries of the actual computed `G` as arguments to `Fits`.
- `movie` gives complete directed sides of the disks in [§4](../proof.md).
  `corners` constructs signed turns. `legal` verifies the live projection
  is connected, that each side is present, that the turns actually close
  a face of the correct size with distinct corners and visits, and that
  the switched heights allow the move. `applyMove` deletes visits for I
  and II, and transposes visits on the three sides for III. `replay`
  requires three empty lists. `upper` proves these checks and the
  distinct four-switch count. This implementation uses cyclic lists.
  [check.py](../check.py) independently updates a matching of darts.
- `milnorData` checks the inputs for [§3](../proof.md) directly on
  the original diagram. Every row meets the middle component.
  `mixed` gives signed row numbers. `passages` orders mixed
  underpasses along the middle component. The symbols $`\pm1,\pm2`$
  stand for signed meridians of $`A,C`$, respectively. `coeffXY`
  sums the products of signs over all ordered $`A,C`$ letter pairs
  with $`A`$ earlier. That is the coefficient of $`XY`$ in the
  [nonrepeating Magnus expansion](https://arxiv.org/pdf/math/0510507v3#page=9).
  Python accumulates prefix coefficients instead.

## Formal boundary

`endpoints` proves a **conditional** statement about two natural numbers
$`c,u`$. Its hypotheses are the trace inequality, the geometric meaning
of a valid unlinking movie, the signed signature bound in the nullity-zero
case, and the implication from equality to the paired Gram representation
in dimension seven. The last implication specializes McCoy–Park Theorem
6(ii) to three pairs. Applying [Nagel–Owens Corollary 3](https://arxiv.org/pdf/1503.03092v2#page=2)
and the root argument in the paper gives the same implication.

The identification with the named link, the geometry of planar diagrams
and moves, the branched cover, nonsplitting, signature theorem, immersed
disks, lattice obstruction theorem and Milnor theory are mathematical
steps in [proof.md](../proof.md). Lean has no definition here of isotopy
or smooth four-manifolds. It does not assert those topological inputs as
new axioms. The separate enumeration counts in the JSON are verified by
Python and derived by hand in the paper.
