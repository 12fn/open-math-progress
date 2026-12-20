# DONE

The precise target was an example of value 12. The 42-vertex example passes direct graph replay and the Lean word-game check. Two further examples give 13 and 14. I consider the finite target fully settled.

**Best lead for a further finite search.** Start with the verified 52-vertex witness in [proof.md](proof.md) and try extensions and insertions along its spine, caching values on unchanged subintervals. For a proposed value 15, at least one option must have value 14. Testing parents of an actual value-14 position supplies that one option by construction. The remaining test is coverage of 0 through 13 and exclusion of 15. Failure with this one child would leave other value-14 children available.

**Harder question.** Can one give a family of caterpillars with unbounded normal-play 0.33 values, as in Beaudou et al., Conjecture 26? Unboundedness would imply every smaller target is attained, since mex supplies an option at each smaller value and connected induced subtrees of caterpillars are caterpillars. Indeed the surviving spine is an interval with pendant leaves, or the survivor is a singleton. The finite search gives no construction that preserves coverage of the lower values as the target grows. I do not consider the general question close to settled on this evidence.
