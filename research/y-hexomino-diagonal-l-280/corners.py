"""Exact cover on short notches. Use one integer bit per possible copy."""
def test(w,W):
    board = [(x,y) for x in reversed(range(W)) for y in reversed(range(W)) if min(x,y)<w]
    board.sort(key=lambda c: -sum(c))
    options = dict.fromkeys(board,0)
    pieces = []
    for x,y in board:
        for u,v in ((1,0),(-1,0),(0,1),(0,-1)):
            bar = [(x+i*u,y+i*v) for i in range(5)]
            for e in (-1,1):
                tile = bar+[(x+u+e*v,y+v-e*u)]
                if all(c in options for c in tile):
                    for c in tile: options[c] |= 1<<len(pieces)
                    pieces.append(tile)
    # Keep any cell whose cover is forced, otherwise branch on fewest choices
    splits=0
    def cover(free,allowed):
        nonlocal splits
        if not free: return True
        splits+=1
        b=1000
        for c in free:
            a=options[c]&allowed
            n=a.bit_count()
            if n<b: b=n; choice=a
            if n<=1: break
        while choice:
            bit=choice & -choice
            choice ^= bit
            tile=pieces[bit.bit_length()-1]
            next_allowed=allowed
            for t in tile: next_allowed &= ~options[t]
            if cover([p for p in free if p not in tile], next_allowed):
                return True
        return False
    answer=cover(board,(1<<len(pieces))-1)
    return f"{splits} {'YES' if answer else 'NO'}"
