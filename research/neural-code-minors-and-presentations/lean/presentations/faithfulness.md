# How the Lean theorems model Question 7.3

The section numbers §1 to §5 are those of [universal-presentations.md](../../universal-presentations.md). The reference is [R. Amzi Jeffs, *Morphisms of Neural Codes*, arXiv:1806.02014v3](https://arxiv.org/pdf/1806.02014), specifically Definitions 1.1–1.2 and Question 7.3. All names below are in the Lean namespace `Neural`.

| Formal object | Meaning |
|---|---|
| `Code α`, `↥D` | A family of sets of neurons and its subtype of actual words. A function on the subtype has no unconstrained off-code values. |
| `Finite α` | A finite ground set, equivalent to a numbered set by relabeling. Inverse images of tests relabel with the tested subsets. Option adds one fresh neuron. Unused labels are allowed. |
| `Simplicial` | Downward closure under every subset, including the empty one. The void family is allowed. The target chain is nonempty. Any candidate over it is nonvoid, as is the cone used against it. |
| `IntersectionComplete` | Binary intersection closure as in the converse proof of Lemma 3.12, equivalent to nonempty finite intersection closure. Even a convention requiring the full ground set for a nullary intersection would include the chain. |
| `Trunk` | The empty subset of the word subtype or the containment test for an arbitrary subset of the ambient neurons. This includes the full trunk. |
| `Morph`, `Iso` | Preimages of **all** trunks are trunks. An inverse must also pull trunks back to trunks. No appeal to Proposition 2.5 as an unchecked premise. |
| `Universal f` | For every finite neuron type, every downward closed family on it and every onto morphism $`g`$ to the same target, there exists exactly one function $`h`$ on words satisfying both the morphism condition and $`g=f\circ h`$. No surjectivity premise on $`h`$. |
| `HasPresentation C` | The entire existential assertion of Question 7.3, including the universal property. In the paper proof the word “presentation” alone denotes just an onto morphism from a complex. |
| `chain` | Subsets of Bool with true present only if false is present. With false labeled 1 and true labeled 2 these are exactly the three words in §1. |
| `Weak f` | The same test as `Universal f` with ordinary existence replacing unique existence. |

In **Universal.lean**, `separates` constructs the cone argument of §2 with `project` taking the retained subset as a parameter. `reflects` proves order reflection, and `classification` gives the equivalence with isomorphism for any finite simplicial source. The target can even have arbitrary ground type in this equivalence. `chain_complete`, `chain_total` and `chain_no_presentation` establish the negative instance. The latter pulls back the three ordered words and obtains two incomparable singleton faces. `jeffs_negative` negates the full assertion over finite targets.

In **Weak.lean**, `Pattern`, `signature`, and `family` implement $`P,E,K`$ of §3. The subtype order is inclusion. `cuts` iterates (1), `principal` proves (2), and `minimum` supplies the least word of a nonempty trunk. `decoder` constructs $`F`$. `requirements` and `patterns` implement (3) and the deletion argument. `weak_presentation` quantifies over all competing sources and constructs the lift. The existence statement allows the empty family as explained in §3.

The direct endomorphism proof in §1 and the optional optimization in §4 are paper arguments. Lean proves the negative conclusion by §2 independently of §1. It does not call Python or rely on the certificates. There is no large finite proof by evaluation. The script `lean/check.sh` compiles both modules and checks the reported dependencies of the five main theorems. Only `propext`, `Classical.choice` and `Quot.sound` occur.
