# Open questions

We state no conjecture. These questions are left open by this page, and we make no prediction about the answers.

1. **Locally perfect codes.** The second half of [Question 7.2.5](https://www.math.cmu.edu/~amzij/pdf/Amzi_Jeffs_Thesis.pdf#page=176) in Jeffs's dissertation asks whether locally perfect codes form a minor-closed family. In that notion the links of missing faces must be *convex union representable*: they must record the overlaps of convex open sets whose union is convex. Our method for locally great codes used duplicated neurons. This suggests a smaller question. Duplicate vertices of a complex, where copies of one vertex may lie in a common face. Can a complex that is not convex union representable become so? In the other direction there is no difficulty, since one can repeat the convex sets. A first test is the dunce hat of [deletion.md](deletion.md) with vertex 1 doubled, which is collapsible.

2. **Minimal complexes.** [Question 7.2.2](https://www.math.cmu.edu/~amzij/pdf/Amzi_Jeffs_Thesis.pdf#page=175) of the dissertation asks: "Let C be an intersection complete code. Among all simplicial complexes that C is a minor of, is there a unique minimal one (with respect to minors)?" Our results on presentations do not answer it. A lift need not be onto, so it need not show that one complex is a minor of the other.

3. **Which sequences occur?** The counts in an interval of codes can have any number of peaks. We do not know which sequences of numbers occur as the counts of an interval, or as the counts of all minors of one code.

4. **How few words?** Is there a locally great code with fewer than 51 words for which deleting one neuron gives a code that is not locally great? For the number of neurons the answer is in [extensions.md](extensions.md#the-number-of-neurons-is-the-smallest-possible).

5. **How many copies?** By [the theorem on duplicated vertices](deletion.md#duplicating-vertices), every contractible complex becomes collapsible after its vertices are duplicated enough times. Our proof gives no bound on the number of copies in terms of the size of the complex. What can be said about it?
