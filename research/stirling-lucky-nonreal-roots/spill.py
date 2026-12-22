"""All rows in one pass. Bit zero represents the first arrival."""
from math import prod
from sys import argv


def rows(N):
    width = prod(range(1, 2*N, 2)).bit_length()
    digit = (1 << width) - 1
    states = {0: 1}
    for s in range(1, N+1):
        keep = N-s
        gaps = 2*s-1
        next_row = {}
        add = next_row.get
        for w, count in states.items():
            first = (w & -w).bit_length() or 1
            shift = count << width
            if keep == 0:
                next_row[0] = add(0, 0) + first*shift + (gaps-first)*count
                continue
            # With a full input list of keep+1 entries, after removal
            # at most keep old entries remain. Cap by dropping high bits.
            excess = max(0, min(s-1, keep+1)+1-keep)
            last = w.bit_length() if excess == 2 else gaps
            if last < gaps:
                dest = w & (w-1)
                next_row[dest] = add(dest, 0) + (gaps-last)*count
            for j in range(last):
                low = w & ((1 << j)-1)
                merged = low | (3 << j) | ((w-low) << 2)
                dest = merged & (merged-1)
                if excess:
                    dest ^= 1 << (dest.bit_length()-1)
                    if excess == 2:
                        dest ^= 1 << (dest.bit_length()-1)
                next_row[dest] = add(dest, 0) + (count if low else shift)
        states = next_row
        total = sum(states.values())
        yield [(total >> (width*i)) & digit for i in range(1, s+1)]


if __name__ == '__main__':
    for a in rows(int(argv[1]) if len(argv)>1 else 15):
        print(len(a), *a, flush=True)
