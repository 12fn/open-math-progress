"""Generate candidate data by playing the game on unordered heaps."""
from functools import cache

@cache
def losing(heaps):
    if not heaps:
        return False
    for i,h in enumerate(heaps):
        rest = heaps[:i] + heaps[i+1:]
        if h <= 2 and losing(rest):
            return False
        for sub in (1,3,4):
            if sub < h and losing(tuple(sorted(rest + (h-sub,)))):
                return False
    return True

def outcome(a,b,x,y):
    return losing(tuple(sorted(h for h in (a,b,x,y) if h)))

def main():
    # m = 0..19, d = 0..12, with d varying fastest.
    for a in range(3):
        for b in range(3):
            n = sum(1 << (13*m + d)
                    for m in range(20) for d in range(13)
                    if outcome(a,b,m,m+d))
            print(f"{n:065x}")
    # One representative per ordered type. The seven signed offsets
    # -3..3, or the seven positive offsets 5..11, cover all residues.
    for start in (-3,5):
        for x in range(7,14):
            row = ['?'] * 7
            for y in range(x+start,x+start+7):
                row[y%7] = 'P' if outcome(2,2,x,y) else 'N'
            print(''.join(row))

if __name__ == '__main__':
    main()
