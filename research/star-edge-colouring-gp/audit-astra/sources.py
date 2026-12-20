"""Compare published literals to the JSON. This is not a Lean proof checker."""
import ast
import re
from referee import CERT, HERE, first, parse, require

root = HERE.parent


def literals():
    total = 0
    for k in range(1, 13):
        cert = parse((CERT / f"cert_k{k}.json").read_bytes(), k)
        text = (root / "lean" / f"CertK{k}.lean").read_text()
        seen = set()
        for key, value in re.findall(rf"^def W{k}_(\d+) : List T := (.*)$", text, re.M):
            n = int(key)
            data = ast.literal_eval(value)
            require(n not in seen and len(data) == n, "Lean index", (k, n))
            require(all(type(t) is tuple and len(t) == 3 for t in data), "Lean letters", (k, n))
            require(bytes(x for t in data for x in t) == cert.words[n], "Lean word", (k, n))
            seen.add(n)
        require(seen == set(cert.words), "Lean range", k)
        head = f"theorem star_GP_{k} (n : ℕ) (hn : {first(k)} ≤ n) : StarEdgeColorable5 (GP n {k})"
        require(head in text, "Lean conclusion", k)
        total += len(seen)
    print("PASS k=1..12 Lean literals and theorem headers, words", total)


def example():
    report = (root / "REPORT.md").read_text()
    c = parse((CERT / "cert_k2.json").read_bytes(), 2)
    base = re.search(r"A = W_5 = `([0-4 ]+)`", report).group(1)
    def decode(s):
        return bytes(map(int, s.replace(" ", "")))
    require(decode(base) == c.A, "example A", 2)
    tails = re.findall(r"^W_(2[0-4]): … ([0-4 ]+)$", report, re.M)
    require(len(tails) == 5 and {int(n) for n, _ in tails} == set(c.bases), "example range", 2)
    for key, suffix in tails:
        require(c.A*3 + bytes((0, 3, 0)) + decode(suffix) == c.words[int(key)], "example", key)
    print("PASS REPORT k=2 W5 and W20..W24")


if __name__ == "__main__":
    literals()
    example()
