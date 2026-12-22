# Adding a column to a Latin tableau

We prove [Conjecture 6.2 of Daugherty, Fahnestock, Huxtable, Larson, Al Munayes and Peacock](https://arxiv.org/pdf/2610.29291v1#page=12) by a reversible construction. Write $h=\mu'_1$ and $n_i=\mu_i$. For each $`k\in\{h,h+1\}`$ we give an injection from the Latin tableaux of shape $\mu$ to those of shape $(1)^k+\mu$.

A Latin tableau here has each row $i$ a permutation of $`[n_i]=\{1,\ldots,n_i\}`$, with distinct entries in each column. These are the tableaux of conjugate type in Definition 2.5. Indeed the prescribed number of 1s forces a 1 in every row. Inductively the rows shorter than $s$ are already full of smaller entries, and there are exactly as many copies of $s$ as there are remaining rows, each taking at most one. The converse follows by counting each symbol in the row permutations. All positions and labels are fixed.

## Preparing the new column

If there is no input tableau the inequality is immediate. Otherwise take an input $U$. For every $j\ge 1$,

```math
\#\{i:n_i<j\}\le j-1.\qquad\text{(1)}
```

Indeed the first entries of these rows in $U$ are distinct elements of $[j-1]$.

Insert a new column, numbered 0, to the left of the old columns $1,2,\ldots$. Temporarily use the alphabet $`\{0,\ldots,n_i\}`$ in row $i$. Put 1 in column 0 of every row and replace each old 1 by 0. Keep all other entries. Every row is now a permutation of its enlarged alphabet and each old column still has distinct entries. The only possible repetitions are in column 0.

We will make column 0 distinct in stages $j=h,h-1,\ldots,2$. At the start of stage $j$ it contains $j$ copies of 1 and one copy of each of $j+1,\ldots,h$. Throughout, the row permutations and distinctness in every old column are preserved.

## One stage

Call the $j$ rows with 1 in column 0 **roots**, and call a row **short** if $`n_i<j`$. Make a directed graph on the rows. Put an arrow $i\to l$ when some old column has $j$ in row $i$ and 1 in row $l$.

Every row has at most one predecessor. There is at most one old column where it has 1, and that column has at most one $j$. Likewise every row has at most one successor. A root has no predecessor.

For each root $`r`$ let $`S_r`$ consist of all rows reachable from $`r`$, including $`r`$. These sets are disjoint. In fact, from a reached row one can follow the unique predecessors back along any path that reached it, terminating at its root. Thus the root is determined by the row. Also **no arrow crosses the boundary of $`S_r`$ in either direction**. Closure under successors is the definition of reachability. The predecessor of any reached nonroot is already in $`S_r`$, and the root has none.

By (1), fewer than $j$ rows are short. At least one of the $j$ disjoint sets $S_r$ therefore contains no short row. Choose the topmost root with this property and put $S=S_r$.

**Interchange 1 and $`j`$ in all rows in $`S`$, including column 0.** Both symbols belong to every switched row's alphabet, so the rows remain permutations. In an old column containing both symbols, their two rows are joined by an arrow. Either both entries switch or neither does. In an old column containing only one of the symbols, changing it cannot cause a repetition. Hence all old columns remain proper.

Only $r$ changes its entry in column 0. It is the only root in $S$, and column 0 previously contained no $j$. Thus this step replaces one 1 there by $j$, as required for the next stage.

## Reversibility

In the result of this stage, the unique $`j`$ in column 0 identifies $`r`$. Form arrows using **1 to $`j`$** in the old columns of the result. The set reachable from $`r`$ is exactly $`S`$. Indeed each original arrow inside $`S`$ is reproduced in the same direction, since both endpoints switched. There is no new arrow out of $`S`$. Such an arrow would have a switched 1 and an unswitched $`j`$ in the same old column, which would have had two copies of $`j`$ before the switch.

Thus we can find the switched rows from the result alone and undo the stage by the same interchange. This inverse works for any eligible choice of root. Undo the stages in order $2,3,\ldots,h$, delete column 0 and restore each 0 to 1 to recover $U$.

## Both target shapes

At the end, column 0 contains precisely $1,\ldots,h$ once each. For $k=h$ keep these rows. For $k=h+1$ append a single cell containing 0 at the bottom of column 0. This is allowed because column 0 has no 0. In either case add 1 to **every** entry to return to the paper's labels. The result has shape $(1)^k+\mu$, the required row alphabets and distinct entries in every column. The last relabelling and possible singleton are easily undone before decoding.

This is an injection in each case, proving

```math
LT((1)^k+\mu)\ \ge\ LT(\mu).
```

For $h=1$ no switches are needed. With the optional empty-shape convention, $h=0$ also works by keeping the empty tableau or appending the singleton. The proof used only positivity of the existing row lengths, so it applies in particular to every partition. $\square$
