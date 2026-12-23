# Prior work and credit

Checked 23 December 2026. We found no earlier proof of the general statement. Not finding one is not proof that none exists, and we make no priority claim. One closely related paper could not be read, see the end.

## Known before, and not ours

* **The question and the configuration.** They are due to C. Laflamme and I. Szalkai, *Counting simplexes in R³*, *Electron. J. Combin.* 5 (1998), #R40, [doi:10.37236/1378](https://doi.org/10.37236/1378). They settled rank 3 and drew three of the four optimal sets of 7 vectors. The fourth is on [a separate page](all-minimisers.md).
* **Rank 4 over the reals, $`m\ge24`$.** B. Szalkai and I. Szalkai, *Counting minimal reactions with specific conditions in R⁴*, *J. Math. Chem.* 49 (2011), 1071–1085, [doi:10.1007/s10910-010-9798-8](https://doi.org/10.1007/s10910-010-9798-8).
* **The exception at six vectors in rank 3.** The 2011 paper excludes $`|H|=6`$ from the rank 3 theorem and thanks P. Sellers for pointing out the error. We found neither the value 7 nor the configuration for six vectors written out there.
* **The survey.** B. Szalkai and I. Szalkai, *Simplexes and their applications – a short survey*, *Miskolc Math. Notes* 14 (2013), 279–290, [doi:10.18514/MMN.2013.479](https://doi.org/10.18514/MMN.2013.479), lists the general problem (Conjecture 1) and its matroid version (Problem 2) as open. It also credits P. Sellers with a missing configuration for 3, 4 or 7 vectors.
* **Rank 3, $`m\ge8`$, beyond vectors.** I. Szalkai and Zs. Tuza, *Minimum number of affine simplices of given dimension*, *Discrete Appl. Math.* 180 (2015), 141–149, [doi:10.1016/j.dam.2014.07.025](https://doi.org/10.1016/j.dam.2014.07.025), [arXiv:1309.6491](https://arxiv.org/abs/1309.6491), state the rank 3 minimum for $`m\ge8`$ and note that the proof works for linear hypergraphs. They also treat a related problem under a stronger general-position condition.
* **The matroid question and the bound $`m-n`$.** Gy. Dósa, I. Szalkai and C. Laflamme, *The maximum and minimum number of circuits and bases of matroids*, *Pure Math. Appl. (PU.M.A.)* 15 (2004), no. 4, 383–392. They solved the question when loops or parallel elements are allowed, and proved that every matroid has at least $`m-n`$ circuits. That is our inequality for $`q=2`$.
* **Vectors with parallel pairs allowed.** C. Laflamme and I. Szalkai, *Counting simplexes in Rⁿ*, *Hung. J. Ind. Chem.* 23 (1995), 237–240.
* **The conjecture for large sets.** I. Szalkai's 2014 dissertation at the University of Pannonia, [doi:10.18136/PE.2014.547](https://doi.org/10.18136/PE.2014.547), states the conjecture for sufficiently large sets (Conjecture 4.27, in Hungarian). This is the form confirmed here.

## Nearby

* The fewest minimal codewords of a projective code is a dual question. It is studied by R. dela Cruz, M. Kiermaier, S. Kurz and A. Wassermann, *On the minimum number of minimal codewords*, *Adv. Math. Commun.* 17 (2023), 333–341, [doi:10.3934/amc.2020130](https://doi.org/10.3934/amc.2020130), [arXiv:1912.09804](https://arxiv.org/abs/1912.09804).
* A. Alahmadi, R. E. L. Aldred, R. dela Cruz, S. Ok, P. Solé and C. Thomassen, *The minimum number of minimal codewords in an [n,k]-code and in graphic codes*, *Discrete Appl. Math.* 184 (2015), 32–39, [doi:10.1016/j.dam.2014.11.015](https://doi.org/10.1016/j.dam.2014.11.015). **We have not read this paper, not even its abstract. We cannot exclude an overlap with the inequality $`c(M)\ge\binom q2m-\binom{q+1}3n`$.**

## What we add, as far as we found

* The inequality for every $`q\ge3`$ and every simple matroid.
* The least number for every rank $`n\ge5`$, for rank 4 with $`m<24`$, and for all simple matroids.
* The exact range in which the printed configuration is not optimal, and what is optimal there.
* Uniqueness from an explicit size on.

## Not opened and not searched

* Not read: Alahmadi et al. (2015), as said above. J. G. Oxley, *On the numbers of bases and circuits in simple binary matroids*, *European J. Combin.* 4 (1983), 169–178, [doi:10.1016/S0195-6698(83)80047-X](https://doi.org/10.1016/S0195-6698%2883%2980047-X), is known to us by its title only.
* Read in part: the 1995 paper, the journal version of the 2015 paper by Szalkai and Tuza (the arXiv version was read in full), and the dissertation.
* Not searched: MathSciNet, zbMATH, Google Scholar, OpenAlex, OEIS, MathOverflow and Hugging Face. The lists of works citing the 1998 to 2015 papers come from OpenCitations only.
* GitHub searches, 23 December 2026: a code search for "minimum number of circuits" with matroid, "Laflamme" with "Szalkai", "counting simplexes", "minimal reactions" with simplexes, and 10.18514/MMN.2013.479, and an issue search for "minimum number of circuits". They found no work on this conjecture. GitHub's search covers only part of its code.
