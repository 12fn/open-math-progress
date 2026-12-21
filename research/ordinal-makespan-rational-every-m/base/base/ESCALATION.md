# DONE

Both fixed-machine optima are proved. I see no remaining mathematical step for the two requested cases. The main residual uncertainty is bibliographic priority. A reader auditing the result should first compare the per-job quantifiers in Jobs.lean with the paper model, then inspect the two final IsLeast statements and their axiom reports.

**Best lead for extension.** After a forced prefix, find a packable size pattern with several plateaus and a small positive amount of free space. Fill the free space with equal jobs to bound that machine's total pick count. Conservation can then force another early pick on a different machine. The five-machine construction uses this twice with the same prefix at rank 27, once with a long suffix and once with 79 more jobs.

**Harder follow-up.** Determine the exact best single-solution ratio for six identical machines. Try matching the forced prefixes from the residual-space tests with a schedule whose prefix caps are affine after finitely many jumps. For each exceptional machine such a cap leaves a finite linear expression in selected job sizes. Proving it valid for every offline packing is the main step to generalize. The broader question of an optimal rule for every machine count from Liu, Sidney and van Vliet remains beyond these results.
