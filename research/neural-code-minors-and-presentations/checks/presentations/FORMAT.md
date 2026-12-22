# Certificate format

Each row of `lifts.json` is an array `[n, a, b, f, h]`. The integers encode subsets with neuron 1 in the low bit. The source consists of all subsets of the first n neurons. The next two integers represent the nonempty nested test sets A and B. Array entries indexed by the integer encoding of X give f(X) and h(X). The codomain of f has labels 0, 1 and 3. The competing lift is the identity.

Run `python3 check.py`, or pass a different JSON file as the argument. The checker imports no producer code. It enumerates subsets by size and nested pairs by comparison. It tests the semantic requirements of a competing lift, so a different valid witness may also pass. The generator instead uses three-way assignments and a bit deletion rule. The mutation program calls the verifier on a fresh copy per corruption and requires each specific error message. `verify.sh` also checks that `generate.py` reproduces the file byte for byte.
