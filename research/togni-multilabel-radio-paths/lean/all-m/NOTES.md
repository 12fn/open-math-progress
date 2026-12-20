# Radio labellings of paths

Run `FC=/path/to/formal-conjectures ./build.sh >build.log 2>&1` for a clean build. The script uses Lean 4.33.1 directly with the prebuilt Mathlib packages. It scans the sources, removes local build products, and checks one file at a time.

## Proof map

- **Togni.lean** defines the labelling and interval predicates, identifies Mathlib path distance with index difference, and turns a bounded labelling into separated columns. It proves both lower bounds and verifies the two periodic constructions, then proves `togni4` and `togni6` at the requested thresholds.
- **Certificate.lean** proves every restricted column for k = 4 occurs in the enumeration. The kernel checks the potential inequality on every compatible five-column window. Starting with four empty columns gives the bound 4Σwt ≤ 33n + 127.
- **Packing.lean** proves the counting inequality of Theorem B for arbitrary radius, cut, displacement set and boundary estimate. Each covered middle cell has a unique centre and displacement. Reflection handles the second boundary. The radius-two instance gives the obstruction for k = 4.
- **TableSix.lean** checks the compressed potential in batches. Histories with identical forbidden future cells share a profile. A profile may be replaced by one forbidding fewer cells with at least as high a potential. This reduces 224,509 states to 58,639 profiles and then 6,386 representatives with 28,578 transitions.
- **Six.lean** proves every actual column can follow a checked transition by taking its rows in decreasing order. Every retained forbidden bit is justified, so all future points stay available. Telescoping gives 8Σwt ≤ 131n + 511. The radius-three instance finishes the packing argument.
- **Single.lean** and **SearchSix.lean** adapt the supplied single-label search and its correctness proof. Reflection halves the first-label cases for k = 6.

The optional `python3 encode.py` reconstructs and compares the packed data from both reference certificates. Lean checks the inequalities and coverage independently. I found no mathematical errors in Sections 0–2 of PROOFS.md. Padding with empty columns avoids a separate initial-weight estimate.

## Measurements

The k = 4 clean build took 6.92 s and peaked at 2,196,632 KiB. For k = 6, a 200-state sample took 1.46 s and 699,304 KiB. One single-label branch took 10.37 s and 2,956,688 KiB.

The complete clean build took **251.98 s** with peak RSS **4,338,404 KiB**. All six printed dependency lists contain only `propext`, `Classical.choice` and `Quot.sound`.
