# Optional search code

The mathematical result uses the saved vectors and small lists of integers. The programs in this directory are outside the verification path. All commands below run at the project root with `TMPDIR="$PWD"` exported.

* `find.cpp` uses a seeded annealing search. Its objective adds three per improper edge and one per occurrence of an own-colour and neighbour-set pair beyond the first. It changes individual colours or exchanges two same-side colours, updating only affected neighbourhoods. The parameters are q, palette size, seed, restart limit and steps per restart. A success writes a vector to stdout. Search failure has no mathematical meaning. Use the supplied field orders, with fewer than 64 colours.
* For example the order-7 vector came from the following run. The other successful commands are recorded in `replay.txt` as numerical arguments. Reducing the restart limit after the first successful round has no effect on the witness. Platform-dependent floating-point choices could affect reproduction.
* `dual.cpp` was exploratory code for selecting weights. It uses a floating-point dynamic program over decreasing sizes and tries to improve a candidate using a worst-case profile. For example, compile with `g++ -O3 -std=c++17 search/dual.cpp -o search/dual` and run `search/dual 27 10 500`. The rounded, rescaled certificates are checked by an independent integer calculation in the other direction. For replication of this heuristic use only this example or comparably small dimensions.

```bash
export TMPDIR="$PWD"
g++ -O3 -std=c++17 search/find.cpp -o search/find
search/find 7 7 42 1500 300000 > search/replay7.txt
python3 check.py search/replay7.txt
```

For verification alone use `./verify.sh`, which does not invoke any search.
