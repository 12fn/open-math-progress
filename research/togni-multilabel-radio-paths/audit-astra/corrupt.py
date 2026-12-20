#!/usr/bin/env python3
"""Round-trip mutations through the very same byte parser and verifier."""
from boundary import path, verify, Rejection, CLAIM


def cases(k, blob):
    c, p, q, _, _ = CLAIM[k]
    R = c + k//2
    h, count, first, rest = blob.split(b'\n', 3)
    n = int(count.split()[1])
    zero = b"0 " * k
    if first != zero + b"0":
        raise RuntimeError("these tests expect phi(empty)=0 as first record")

    def dec(i):
        return str(i).encode()

    def change(a, b):
        if a not in blob:
            raise RuntimeError("test did not match")
        return blob.replace(a, b, 1)

    def extra(masks):
        return (change(count, b"states " + dec(n+1)).rstrip(b"\n") + b"\n" +
                b" ".join(map(dec, masks+[0])) + b"\n")

    yield "wrong k", change(b"k "+dec(k), b"k "+dec(k+1)), "wrong dimensions"
    yield "wrong R", change(b"rows "+dec(R), b"rows "+dec(R-1)), "wrong dimensions"
    yield "q=0", change(b"q "+dec(q), b"q 0"), "denominator"
    yield "negative q", change(b"q "+dec(q), b"q -"+dec(q)), "denominator"
    yield "weaken p", change(b"p "+dec(p), b"p "+dec(p+1)), "different p,q"
    yield "alter last weight", change(b" 1\nstates", b" 2\nstates"), "weights disagree"
    yield "trailing junk", blob + b"unexpected\n", "record count"
    yield "bad integer", change(b"\n"+first+b"\n", b"\n"+zero+b"0x0\n"), "non-decimal"
    yield "extra field", change(b"\n"+first+b"\n", b"\n"+first+b" 1\n"), "state arity"
    yield "out-of-range mask", change(b"\n"+first+b"\n", b"\n"+dec(1<<R)+b" "+zero+b"\n"), "mask out"
    yield "duplicate with adjusted count", extra([0]*k), "duplicate"
    yield "delete first with adjusted count", h+b"\nstates "+dec(n-1)+b"\n"+rest, "missing valid"
    yield "same-column distance k", extra([1+(1<<k)]+[0]*(k-1)), "extraneous"
    yield "adjacent columns L1=k", extra([1, 1<<(k-1)]+[0]*(k-2)), "extraneous"
    # Only the inequality detects the next three edits. Keep dimensions/counts.
    yield "strengthen p", change(b"p "+dec(p), b"p "+dec(p-1)), "negative slack"
    yield "empty potential +1", change(b"\n"+first+b"\n", b"\n"+zero+b"1\n"), "negative slack"
    value = q*(((k+1)**2+1)//2)-p
    key = b"\n"+b"0 "*(k-1)+b"1 "
    yield "tight successor -1", change(key+dec(value)+b"\n",key+dec(value-1)+b"\n"), "negative slack"
    prefix, _, end = blob.rstrip(b"\n").rpartition(b" ")
    yield "last record high", prefix+b" "+dec(int(end)+1000)+b"\n", "negative slack"
    # A global shift and any ordering must be accepted, including negative phi.
    def shift(row):
        key, val = row.rsplit(b" ",1)
        return key+b" "+dec(int(val)-123456789012345678901234567890)
    yield "reverse and translate", b"\n".join([h,count]+[shift(row) for row in
          reversed(blob.splitlines()[2:])])+b"\n", None


if __name__ == "__main__":
    for k in (4,6):
        passed = 0
        for name, data, reason in cases(k, path(k).read_bytes()):
            try:
                result = verify(k, data)
            except Rejection as exc:
                if reason is None or not str(exc).startswith(reason):
                    raise
                print(k, name, "REJECT", exc, flush=True)
            else:
                if reason is not None:
                    raise RuntimeError("accepted " + name)
                print(k, name, "ACCEPT", result["windows"], flush=True)
            passed += 1
        print(f"k={k} passed {passed} tests", flush=True)
