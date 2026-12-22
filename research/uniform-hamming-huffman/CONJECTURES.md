# Open questions

None of this is used in the [proof](proof.md). We state no new conjecture. "Two lengths suffice" for a size means that some optimal code has at most two lengths.

## 1. Are three lengths always enough?

This is the conjecture of Lin, Oliveira, Pinto, Sampaio Jr. and Szwarcfiter ([2022, §7, p. 1838](https://www.numdam.org/item/10.1051/ro/2022066.pdf#page=16)). **It is still open.** Our examples agree with it: by [refinements.md](refinements.md), their optimum is reached with three lengths. That says nothing about other sizes. The authors proved that the shortest and longest words of some optimal code differ in length by at most three, so at most four lengths are needed.

## 2. For which sizes above 71 do two lengths fail?

* **Proved:** they fail for $`2^{h-1}+h`$ symbols with $`h\ge7`$, that is for 71, 136, 265, 522 and so on. They suffice for $`2^{h-1}+q`$ with $`1\le q\le h-1`$ and $`h\ge7`$ (refinements, weaker status).
* **Not known:** already 72 symbols. The best code with two lengths has total 534, and our lower bound is only 531.

We did not search for other examples. We do not know whether they are rare.

## 3. How much can two lengths lose?

In our family the loss is exactly one bit in total. Is there a size where it is two or more? Can the total loss grow without bound?

## Tempting statements that are false

* *As with ordinary Huffman codes, two lengths always suffice for equally likely symbols.* They fail at 71.
* *The example works for every $`h`$.* For $`h=6`$ and 38 symbols the best total with two lengths is 250, below $`hN+4h=252`$. The code with three lengths has 251.
* *Every optimal code up to 70 symbols has at most two lengths.* At 37 symbols there is an optimal code with 26 words of length 6, two of length 7 and nine of length 8, total 242: the 26 words of length 6 with three or five 1s, `1000000` and `0100000`, `00000010`, and `v00` and `v11` for each of the other four words `v` of length 6 with a single 1. Only *some* optimal code has at most two.
