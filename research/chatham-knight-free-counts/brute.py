"""Independent small-board test by occupancy. No structural lemmas as filters."""
from count import counts, one_colour


def attacks(m, n):
    masks = []
    for i in range(m*n):
        row, col = divmod(i, n)
        pieces = [0]*6
        for j in range(m*n):
            if j == i:
                continue
            y, x = divmod(j, n)
            dy, dx = y-row, abs(x-col)
            diag = abs(dy) == dx
            straight = not dy or not dx
            hits = (dy == -1 and dx == 1, dy == 1 and dx == 1,
                    diag, straight, diag or straight, max(abs(dy), dx) == 1)
            for k, hit in enumerate(hits):
                if hit:
                    pieces[k] |= 1 << j
        masks.append(pieces)
    return masks


def brute(m, n, minimum, white_only=False):
    masks = attacks(m, n)
    if white_only:
        masks = [row[:1]+row[2:] for row in masks]
    best = total = pawns = 0
    # Add whole lines, shorter dimension first. Use original coordinates throughout.
    h, w = max(m, n), min(m, n)
    lines = []
    for r in range(h):
        line = []
        for pattern in range(1 << w):
            bits = sum(1 << (r*n+c if m >= n else c*n+r)
                       for c in range(w) if pattern >> c & 1)
            line.append((bits.bit_count(), bits))
        lines.append(sorted(line, reverse=True))

    def search(r, occ, size):
        nonlocal best, total, pawns
        for extra, line in lines[r]:
            used = size+extra
            if used + (h-r-1)*w < max(minimum, best):
                break
            new = occ | line
            rest = new
            ways = plain = 1
            # If a piece has no legal type it never regains one by adding squares.
            while rest:
                bit = rest & -rest
                rest -= bit
                options = masks[bit.bit_length()-1]
                if r+1 < h:
                    for mask in options:
                        if not mask & new:
                            break
                    else:
                        ways = 0
                        break
                else:
                    legal = [not (mask & new) for mask in options]
                    ways *= sum(legal)
                    plain *= sum(legal[:1 if white_only else 2])
                    if not ways:
                        break
            if not ways:
                continue
            if r+1 < h:
                search(r+1, new, used)
            else:
                if used > best:
                    best, total, pawns = used, 0, 0
                total += ways
                pawns += plain

    search(0, 0, 0)
    return best, total, total-pawns


if __name__ == '__main__':
    for m in range(1, 6):
        for n in range(1, 6):
            cap = one_colour(m, n)
            actual = brute(m, n, cap, True)
            assert actual[0] == cap, (m, n, actual, cap)
    print('One colour: all 25 sizes through 5 by 5 passed.', flush=True)
    sizes = {(m, n) for m in range(1, 8) for n in range(1, 9) if m*n <= 24}
    sizes.update([(7, 4), (7, 5), (8, 3), (9, 3), (10, 3), (6, 5)])
    for m, n in sorted(sizes):
        expected = counts(m, n)
        got = brute(m, n, expected[0])
        print(m, n, *got, flush=True)
        assert got == expected, (m, n, got, expected)
    print(len(sizes), 'two-colour sizes passed.')
