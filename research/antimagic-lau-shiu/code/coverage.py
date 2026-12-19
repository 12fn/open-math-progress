#!/usr/bin/env python3
"""Which (a,b,m) (a even, b odd) are excluded by the human theorems of REPORT.md?
Thm B: m == b.   Thm C: m < b and 2(b-m)(4bm+1) + m(2bm+1) > 2ab(2m+1) - 2b + 1."""
def human(a, b, m):
    if m == b: return "B"
    if m < b and 2*(b-m)*(4*b*m+1) + m*(2*b*m+1) > 2*a*b*(2*m+1) - 2*b + 1: return "C"
    return None
if __name__ == "__main__":
    for a in (2, 4, 6, 8):
        for b in (3, 5, 7, 9):
            print(f"a={a} b={b}:", " ".join(f"m={m}:{human(a,b,m) or '-'}" for m in range(1, b+2)))
    # sanity: Thm C covers every 1 <= m < b when a = 2
    assert all(human(2, b, m) for b in range(3, 400, 2) for m in range(1, b+1))
    print("a=2: all 1<=m<=b covered for odd b<400 (general proof in REPORT.md)")
