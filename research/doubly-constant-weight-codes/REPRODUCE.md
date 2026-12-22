# Reproduction and data guide

The proof needs the static data and the verifier. The search is optional. Work in this folder unless noted.

## Verification

Run `bash verify`. The two standalone Python checkers are **check.py** for plain supports and **audit.py** for the compact data. The latter imports only the support checker and the Python standard library. It expands pair orbits by iterating permutations, independently of the searcher's table of orbit IDs and the expander's modular arithmetic. The negative tests run on copies in memory. The exercise driver feeds the recursive implementation to the plain checker. The **lean** subdirectory is self-contained apart from the compact bases needed by its proof generator and the existing Lean and Mathlib installation. Use `bash build` there. The included proof sources can also be read without running the generator.

* **bases** contains one file per parameter named by the two lengths separated by a hyphen. The header and recursion are in §2 of the proof. These compact certificates are the primary data.
* **frames** uses block size and number of heavy labels for its two filename components. These files and **five-seven.txt** have no headers.
* **expand.py** produces the 638 support lists in **certs**. With arguments `alternate --frames` it uses the alternative frame construction for the three largest first lengths. **family.py** implements the proof for arbitrary positive odd first lengths, generating the finite fields by polynomial arithmetic. **row167.py** uses it to build and check the 84 codes with first length 167.
* **verification.log** and the Lean **replay.log** record the checks. Expanded data and compiled objects can be regenerated, so `verify` deletes them at the end.

## Optional regeneration of search data

The following is a recipe for a fresh, separate working copy. Keep the published data for comparison. For the optional searches compile with a C++17 compiler and use one process at a time. The heuristic depends on the implementation of C++ shuffle and floating point. The fixed data, rather than success on another compiler, constitute the certificates.

```sh
export TMPDIR="$PWD"
g++ -std=c++17 -O3 -march=native search.cpp -o search
g++ -std=c++17 -O3 findframe.cpp -o findframe
mkdir -p bases frames prior
python3 generate.py 23 27 31 35 39 45 47 53 55 57 59 61 63 65 67
python3 generate.py 5 15 33
./search 23 37 2 7 9 1234 1000000 4 > temp && { echo 2 7 9; cat temp; } > bases/23-37
./search 191 381 47 3 5 58 12000000 2 > trial && { echo 47 3 5; cat trial; } > bases/191-381
python3 big.py
python3 generate.py 17
python3 generate.py $(seq 3 2 79)
```

The generators skip existing files and recursively request needed fillings. The special 23 by 37 invocation upgrades an initially unstructured solution. The original extra run tried (5,7) against the general bound and failed. The driver now skips that known exception. The rejected early large-endpoint trials mentioned in CONJECTURES.md can be repeated with `./search 165 329 41 1 1 22 2000000 1` and `./search 191 381 47 3 5 22 2000000 1`. Trial scores describe a heuristic, never a proof of nonexistence.

For each parameter the program takes v, s, g, w, t, seed, step budget and restart budget. It builds a table identifying all unordered pairs equivalent by a common shift. It penalizes repeated orbit IDs, loops, short orbits and pairs inside the hole. It fixes second-side degree slots and swaps endpoints, changes phases or reassigns first endpoints, often targeting a collision. It works on base words and pair orbits. **options.py** chooses candidate shapes. Its pruning need not be complete. **findframe.cpp** changes the forbidden pairs to same-label pairs.

To re-extract the older frame inputs, use the [arXiv v1 PDF](https://arxiv.org/pdf/1512.08220v1), SHA-256 `02279354787239717383d54bf1400e537187c45ca1aa8c3f30637631e0e18bdc` for the PDF used here. Save it as **source.pdf**. Poppler's layout extraction was used.

```sh
pdftotext -layout source.pdf source.txt
python3 extract.py
./findframe 18 34 1 0 0 4242 3000000 20 > frames/9-8
python3 frame10.py
bash verify
```

The extraction script writes the paper's mislabelled $`a=8`$ list to a separate folder named **prior** and leaves it out of the frame files. The six words for (5,7) come from Table I, as explained in the proof.
