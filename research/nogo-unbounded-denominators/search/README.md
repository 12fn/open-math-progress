# Exploratory scripts

These are discovery tools, outside the trust base of the proof and checkers.
All paths below start at the project root. Run sequentially.

~~~sh
export PYTHONDONTWRITEBYTECODE=1
systemd-run --user --scope -q -p MemoryMax=6G python search/explore.py
for n in 2 3 4 5
do
    systemd-run --user --scope -q -p MemoryMax=6G python search/tree.py "$n" "$((7-n))"
done
systemd-run --user --scope -q -p MemoryMax=6G python search/fam.py
~~~

The first experiment tries colored paths through length 13, with Left at
the first point by color symmetry. The second tries small rooted trees
and repeated extensions. In its output L and R specify the vertex color,
parentheses group children and x denotes the insertion site for the
preceding tree. The script filters by denominators after two, three and
four extensions. The third script focuses on L(L(L(R(x)),R)).
Removing the two-vertex initial tail led to the chain proved in Section 2.

The estimates from cgt.py use game comparison, dominance and bypassing
reversible moves. They are heuristic search output for present purposes.
No completeness, minimum-size result or claim about other families is made.
