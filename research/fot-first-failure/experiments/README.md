# Search notes

These scripts are for discovery only. The proof checkers in the parent directory use the actual designs and verify them independently. From this directory run one process at a time with a memory limit and set TMPDIR to the working directory when compiling.

* find36.py solves the mixed-pair orbit exact cover for §4. build31.py finds a packing for §7 using a fixed cyclic action of order three and two base partitions into triples.
* explore28.py constructs a 28-vertex design. Forgetting vertex 27 yields the 27-vertex packing used for §8. hit28.cpp and input28 explore the two-extra-core version at 30. Tested center choices admitted small covers.
* random27.cpp searches the three-extra-core model. Supply a nonempty command argument. Input consists of the first 64 lines of input27 followed by one line with the count and indices of the exceptional vertices, then the count and indices of the full exceptions. The first column of each block line is ignored. The final certified choice is reproduced below. The search pruning is separate from the proof, so always run the two check30 files on the resulting candidate.
* multi.cpp is an exploratory extension of the six-part refuter to queries that require simultaneous contacts to a set of cores. A node limit is mandatory as the second argument. No claim in proof.md uses this file.

```sh
export TMPDIR="$PWD"
g++ -std=c++20 -O3 -o random27 random27.cpp
{ head -n 64 input27; echo '10 4 7 10 11 12 13 14 17 19 22 5 4 10 12 14 17'; } | ./random27 test
```
