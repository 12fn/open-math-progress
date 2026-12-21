# Formalized part of the proof

Run from the project root. The script invokes the installed Lean 4.33.1 directly with the prebuilt Mathlib search path.

~~~bash
export FC="$HOME/lean/formal-conjectures"
python3 -B lean/generate.py | cmp lean/Joined.lean -
bash scope.sh bash lean/check.sh
~~~

[Joined.lean](Joined.lean) is self-contained apart from Mathlib. The optional comparison rebuilds its text from [Glue.lean](Glue.lean), the normalized row certificates and the boundary lists. The exact computation uses kernel reduction and a proof that insertion sort preserves the multiset. It requires no sorting correctness theorem. Identical sorted lists suffice. The [axiom summaries](verified.txt) contain only propext, Classical.choice and Quot.sound.

* A key consists of a distance index and a signed integer start. For each row, *keys* computes its three contributions from the coded distances, offsets and cut choices. The finite lists also include the singletons at the index of the equally spaced distance.
* *Band* compares arbitrary integer weights on the resulting keys with the rectangular range of keys, up to a difference of two boundary terms. *Band.join* adds lengths. *Band.copies* uses induction and *Band.close* cancels the boundary for periodic weights.
* *Exact* states equality to the rectangle on arbitrary weights after reducing starts modulo the specified length. The indicator of any one key gives its exact multiplicity. The two *all_lengths* theorems check the arithmetic choice of lengths and this equality for the two joined families. The six *fixed* theorems do the same for the individual lists by direct reduction, including the shift 5 variant in residue 15 at the lower threshold.

The formalization covers the normalized color counts. Its natural-number indices and encoded data are checked for validity separately. The translation from distances to keys, ordinary complements, exceptional small witnesses and orbit obstruction are justified in the paper proof with exact Python checks where indicated. The prescribed-shift maximum as a whole has no Lean formalization here.
