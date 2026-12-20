# Assessment

**DONE.** The requested threshold was 23. The two labelled trees in
[RESULT.md](RESULT.md) have a checked path of length 24 and the lower
bound 24 was certified from both ends. I regard the pair question as
fully settled by computation. The 66-shape check also settles the diameter,
radius and classification of the extremal pairs. The main remaining trust issue is that the
exhaustive arrays are checked by compiled code outside the Lean kernel.

The most useful idea is to remove label choices within each source
cherry, then number the resulting multiset trees by unordered root splits.
This makes it possible to stream every contracted-edge resolution and
check a distance array with one byte per vertex.

The natural harder question is the exact diameter on 14 leaves,
$G_{12}$. I would first seek a lower-bound witness using a source
with many cherries. A full upper bound would need to handle the less
symmetric shapes too. For those, a concrete next step is to partition
the distance arrays by root split and stream block updates, using
wider indices.
