# Exploratory sources

These optional records of discovery are excluded from the proof and all verification commands. No absence of output is used as evidence of impossibility.

* **supp.cpp** searches support sets for nine letters, then assigns words using those supports. The first parameter counts ordinary blocks, the second counts triples of distinct letters. For example, run with `1 2` or `2 3` after compilation with GNU C++17 and optimization.
* **g10.cpp** adapts this idea for the odd-order partial ingredient. Its five inputs are ordinary count, triple count, number of words, loop count and graph index. The relevant graph is index 1, with seven missing edges. The initial search varied the triple count from zero through three with the other four parameters 0, 10, 10 and 1 respectively.
* **eorbit.py** pairs orbits of five words. It indexes each orbit by pairs of residue classes and the difference of the translation coordinates. It found the partial collection on 20 symbols.
* **d7.cpp** and **diff.cpp** search for the cyclic lists on 35 and 45 letters by covering forward differences. They take no input.

Other discovery runs used direct branching on masks, partial replacements and small permutation orbits. All actual witnesses are preserved in plain text. Independent checkers regenerate the pairs directly from the letters.
