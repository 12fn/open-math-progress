# Certificates

* [schedule.xml](schedule.xml) contains the 325 directed games in RobinX solution format.
* [lower.txt](lower.txt) supplies the list of odd sets to both tree readers and the independently checkable base price bound.
* [tree.txt.xz](tree.txt.xz) is the complete case proof for 10,850, with 25,909 nodes including 12,955 leaves.

The tree needs the sets in `lower.txt`. Encoding and soundness are in [proof.md](../proof.md). Run `bash check.sh` from the parent directory to check both endpoints without regenerating the search.
