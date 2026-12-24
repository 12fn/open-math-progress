# The Lean proof

[ShortestUniqueSubstrings.lean](ShortestUniqueSubstrings.lean) proves in Lean 4 with Mathlib that the conjecture is false **for every alphabet size σ ≥ 2 and all n ≥ 2σ + 14**. For every σ ≥ 3 it also proves that the largest number of SUSs is at least (1 + 1/1000) n for all large n, and that no factor below 16/15 is enough.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The definitions

Whoever wants to know what is proved has to read these definitions (Section 1 of the file) and the statements below. Words are lists, and positions are numbered from 0.

| In Lean | Meaning |
|---|---|
| `piece w i ℓ` | The part of `w` with ℓ letters that starts at position i |
| `IsUnique w i ℓ` | ℓ ≥ 1, the interval lies in `w`, and its word occurs at no other place |
| `IsSUS w p i ℓ` | The interval is unique and covers the position p, and no shorter unique interval covers p |
| `SUSs w` | The finite set of all pairs (i, ℓ) that are a SUS for some position. Each interval is counted once |
| `w : List (Fin σ)`, `∀ a, a ∈ w` | A word in which exactly σ different letters occur |

## The theorems

| Theorem | Statement |
|---|---|
| `card_abbbc` | abbbc has exactly 7 SUSs. The conjecture allows 6 |
| `card_aabaaaabb` | aabaaaabb has exactly 10 SUSs. The conjecture allows 9 |
| `conjecture_false` | For σ ≥ 2 and n ≥ 2σ + 14 there is a word of length n with exactly σ letters and more than n + σ − 2 SUSs |
| `conjecture_false_binary` | For σ = 2 this holds for all n ≥ 12 |
| `linear_excess` | For σ ≥ 3 there is an n₀ such that for all n ≥ n₀ there is a word of length n with exactly σ letters and at least (1 + 1/1000) n SUSs |
| `factor_sixteen_fifteenths` | For σ ≥ 3, c < 16/15 and every n₀ there is a word of a length n ≥ n₀ with exactly σ letters and more than c n SUSs |

The first two are checked by the kernel of Lean by computation (`decide +kernel`).

## How the proof goes

* **Counting** (`card_SUSs_ge`). This is the direction "≥" of Lemma 1 of the page: the SUSs that contain no unique piece with one letter less, together with the changes of the height, are at most as many as all SUSs.
* **All n ≥ 2σ + 14.** The binary words are 1100010010100000 1…1. They have at least one SUS more than letters. For three letters, put a 2 in front. For each further letter, put this letter and a 1 in front. This gives three more SUSs (`card_SUSs_cons`). For two letters and 12 ≤ n ≤ 18 there are seven single words.
* **Linear excess.** The word lists the numbers 0, 1, …, N − 1 with N = 2^(6m+1) in binary, as in Section 3 of the page, but with three letters. Block K is: a marker 0222220, a *tag* of 5m + 3 letters, a marker 0222221, the last 3m − 1 bits of K and the first 3m − 1 bits of K + 1. These bits have a letter 0 between them at two of three places. After the last tag there are only letters 2, as many as needed for the length n.

## Where the proof differs from the page

* **Three letters without a closed walk in a graph.** Section 4 of the page uses groups of three letters and an order of the tags from an Eulerian walk. Here the order is the usual order of the numbers. Five letters of a tag show six bits a₁a₂a₃b₁b₂b₃, three from the first half and three from the second half of K. If the b are known, the first, third and fifth letter show the a one by one from the right. If the a are known, they show the b one by one from the left. The letters are

  a₁ + b₁, y(a₂, a₃, b₁), z(a₂, a₃, b₁, b₂), w(a₃, b₁, b₂), a₃ + b₃

  with three small tables y, z, w (`cy`, `cz`, `cw`), which a computer search found. That they work is checked by `decide`.
* **The price is a smaller factor:** 16/15 for infinitely many n, where the page has 10/9 for three letters, and 1 + 1/1000 for all large n, where the page has 1 + 1/150.
* **The run at the end costs nothing.** No marker reaches into the last run of letters 2. So the pieces that are counted stay unique, and no lost stretches have to be estimated.

## Not in the file

The factors 10/9 for three letters, 4/3 for six letters and nearly 3/2 for many letters, the growing difference for two letters (n + c n/(log n)⁴), and all upper bounds. For two letters the file proves only that the number of SUSs is at least n + 1.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes less than a minute and ends with `LEAN CHECK PASSED`.
