# Prior work and credit

This is a short version of a search made on 22 December 2026 by AI agents, in two rounds. No human expert has checked it.

## What was already known

**Weber and Weiss**, [The Cafeteria Process—Tandem Queues with 0-1 Dependent Service Times and the Bowl Shape Phenomenon](https://doi.org/10.1287/opre.42.5.895), *Operations Research* 42 (1994), 895–912 ([author's scan](https://www.statslab.cam.ac.uk/~rrw1/publications/Weber%20-%20Weiss%201994%20The%20cafeteria%20process%2C%20tandem%20queues%20with%20dependent%200-1%20service%20times%20and%20the%20bowl%20shape%20phenomenon.pdf)), are the source of both questions and of much of what is used here:

* the model, and the fact that the best and worst schedules matter (§1.3),
* the throughput $`2`$ or $`2M/(M+1)`$ of the repeated ascending order, and the throughput $`rM/(rM-M+1)`$ of the longer schedule in which each station is requested $`r\ge M-1`$ times in a row (p. 897),
* the exact throughput of three and four stations with random requests (Propositions 2 and 4, p. 900), and the best loads there (Propositions 3 and 5),
* the description by stops and particles, which our proof restates (§§4 and 6).

**The formula that refutes the concavity conjecture is their own Proposition 2.** We only evaluate it at three points. Their longer schedule has a known rate. What is added here is that no other order with the same counts is slower.

**Zixuan He**, *Certified limiting throughput for buffet lines with finite station capacity* (15 December 2026, [doi:10.5281/zenodo.25215449](https://doi.org/10.5281/zenodo.25215449), [copy on GitHub](https://github.com/eli3360593302-hue/published-preprints/tree/main/papers/d15-n261214-g02-b40086/v1.0), §§1.1 and 2), uses the same change of coordinates, customer number plus station number, a week before this page. That paper answers a different question, raised by [Isaac Grosof](https://isaacg1.github.io/project-ideas/#buffet-queueing): the limiting rate of a long buffet line in which each customer wants each station with some probability. When we looked, the Zenodo page itself was not available.

**James Martin**, [Large Tandem Queueing Networks with Blocking](https://doi.org/10.1023/A:1015729701521), *Queueing Systems* 41 (2002), 45–72, had already described blocking networks by paths of maximum weight.

**The suggestions.** The three loads in the counterexample and the idea of using shifted increasing subsequences came from an earlier AI literature search for this project.

## Related work on other questions

* Frank Kelly's [1984 paper](https://ideas.repec.org/a/eee/spapps/v17y1984i2p327-336.html), cited by Weber and Weiss, asks how the order of jobs affects a line without storage. There each job takes the same time at every station. We saw only the abstract.
* [Concavity of throughput in the buffer sizes](https://www.cambridge.org/core/journals/advances-in-applied-probability/article/concavity-of-the-throughput-of-tandem-queueing-systems-with-finite-buffer-storage-space/4B7F2B4F6FC4ABB17847EDE607F470F3) is a known theorem about a different variable. Weber and Weiss discuss it on p. 910.
* [Ding and Greenberg](https://www.cambridge.org/core/journals/probability-in-the-engineering-and-informational-sciences/article/abs/bowl-shapes-are-better-with-bufferssometimes/586C00A94ABF6D62F70962193DE361FB) order fast and slow stations, and [arXiv:1211.6406](https://arxiv.org/abs/1211.6406) studies the bowl phenomenon in assembly lines with unequal workers. Neither treats concavity in the request probabilities.
* The order of stations is studied by [Cheng and Righter](https://doi.org/10.1007/BF01158578) and by [Winch](https://doi.org/10.1017/S0269964800004952). [Wu and Zhao](https://doi.org/10.1016/j.ejor.2015.05.028) study dependence between stations, and [Weber (1992)](https://doi.org/10.2307/1427486) exchanging stations when the buffers are infinite.
* A recent paper on [Niu's conjecture](https://arxiv.org/abs/2610.22837) concerns waiting times at a second station.

## Limits of the search

* The nine papers that OpenAlex lists as citing Weber and Weiss were all identified, and none settles either question. Several were seen only as abstracts or reference lists.
* Searches of arXiv, Crossref, DataCite, OEIS and several trackers of solved problems found no earlier answer. Full-text search on GitHub was incomplete, and one tracker (MathDB) refused access.
* Very recent work, unindexed work and work in other vocabularies can have been missed. **We do not claim to be first.**
* For the results in [changing-orders-and-loads.md](changing-orders-and-loads.md) there was only the short search described there.
