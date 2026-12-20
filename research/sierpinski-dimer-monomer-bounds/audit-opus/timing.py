import time, json
from recur import step, clique_row
cert = json.load(open("../certificate.json"))
for d in range(2, 12):
    N = d + 1; t = time.time()
    v, _ = step(clique_row(N), N)
    assert v == cert[str(d)], d
    print(d, "ok", round(time.time() - t, 2), flush=True)
