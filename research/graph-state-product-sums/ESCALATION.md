# DONE

Item 6 asks for explicit sums. The construction gives all three requested lengths and improves the two larger ones. I regard the upper-bound task as settled with high confidence. The proof uses only the labeled representatives, and the Lean checks independently establish the existence statements. The priority of the individual improvements is less clear, especially for 19.

**Best lead.** A controlled sign between two parities can cancel four edges at once. Choose its support so the modified graph has a large independent set, while the two parity conditions leave a different independent set free in the correction. This gives 16 + 16 terms for 586 and 32 + 32 for 3718. The two-basis projection version in [proof.md](proof.md) also produced exact ranks elsewhere.

**Harder follow-up.** What are the minimum complex ranks of these three states? I would start with 586 and ask whether rank 20 is possible. The new lower bound there is 20 against an upper bound of 32. At 20, each of the five cuts can afford at most four dimensions in the wrong parity. If a cut has no terms wholly in the correct parity, inequality (3) must be tight with all four dimensions used. Analyzing near equality jointly on the overlapping cuts could constrain the possible factors. The present counting proof loses all force at 20. I do not see a routine path to optimality by extending the search alone.
