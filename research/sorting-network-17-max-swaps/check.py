"""Independent, exhaustive check of the two certificates. Only needs Python 3."""
import ast
import hashlib
import json
from pathlib import Path
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def network():
    data = Path("sources/Sort_LS_17_71_12.json").read_bytes()
    require(hashlib.sha256(data).hexdigest() ==
            "c4e768f51a1dbef8abd0d323f894ff1839713abce65df62d073ee5e1cbc2b59e",
            "wrong witness file from Table 4")
    spec = json.loads(data)
    require((spec["N"], spec["L"], spec["D"]) == (17, 71, 12), "wrong parameters")
    page = Path("sources/row.html").read_text()
    require(hashlib.sha256(page.encode()).hexdigest() ==
            "94b412c1ad30d0798b4dcaed3d0c30896c7c09a0aff046238d247441ec65c6ed",
            "wrong table excerpt")
    row = page.split('<tr id="N17L71D12">')[1].split('</tr>')[0]
    layer_text = row.split('<p class="mono">')[1].split('</p>')[0]
    layers = [ast.literal_eval(s) for s in layer_text.split("<br>") if s.strip()]
    pairs = []
    for layer in layers:
        wires = set()
        for a, b in layer:
            require(0 <= a < b < 17 and a not in wires and b not in wires, "invalid layer")
            wires.update((a, b))
            pairs.append([a, b])
    require(len(layers) == 12 and len(pairs) == 71 and pairs == spec["nw"], "table mismatch")
    return pairs, layers


def check(directory):
    pairs, layers = network()
    perm = list(map(int, (directory / "witness.txt").read_text().split()))
    require(sorted(perm) == list(range(17)), "bad permutation")
    events = []
    for layer in layers:
        flags = ""
        for i, j in layer:
            flags += "1" if perm[i] > perm[j] else "0"
            perm[i], perm[j] = sorted((perm[i], perm[j]))
        events.append(flags)
    require("".join(events).count("1") == 53, "witness fails")
    require(events == ("11111111 111111 011101 11110 11111110 11011 "
                       "100000 1111 1101111 011101 11100 01010").split(), "wrong trace")
    require(perm == list(range(17)), "unexpected witness output")

    # Run each binary input once. Set bit h in the trace if comparator h
    # sees (1,0) in the conventional 0 < 1 order. Zeros mean small keys.
    labels = (directory / "potential.bin").read_bytes()
    require(len(labels) == 2**17 and labels[0] == 0 and labels[-1] == 53, "bad labels")
    trace = []
    edges = 0
    for s, label in enumerate(labels):
        x = [1 - ((s >> j) & 1) for j in range(17)]
        flags = 0
        for h, (a, b) in enumerate(pairs):
            if x[a] and not x[b]:
                x[a], x[b] = 0, 1
                flags |= 1 << h
        require(x == sorted(x), "binary sorting failure")
        trace.append(flags)
        for i in range(17):
            if (s >> i) & 1:
                t = s - (1 << i)
                w = (flags & ~trace[t]).bit_count()
                require(labels[t] + w <= label, f"edge fails from {t} to {s}")
                edges += 1
    require(edges == 17 * 2**16, "edge coverage failure")
    print(f"OK: 53 swaps witnessed, {len(trace)} binary tests, {edges} inequalities, upper bound 53")


if __name__ == "__main__":
    check(Path(sys.argv[1]) if len(sys.argv) > 1 else Path("cert"))
