"""Order 18 from the public tables of Tufte and Davarashvili (see PRIOR_WORK.md)."""
tables = [
    ([6,8,10,2,9,14,17,7,1,5,4,12,16,15,0,13,11,3], 14, 15),
    ([17,11,1,3,5,8,4,13,16,14,0,15,6,10,9,7,12,2], 2, 8),
]
def shift(x, t):
    return 17 if x == 17 else (x+t) % 17

want = {(x,y) for x in range(18) for y in range(18) if x != y}
for row, border, c in tables:
    def T(x, y):
        if x == 17:
            return shift(y, border)
        return shift(row[shift(y, -x)], x)
    raw = [0, 0]
    for _ in range(306):
        raw.append(T(raw[-2], raw[-1]))
    assert raw[-2:] == [0, 0]
    h = raw[18]
    assert all(raw[(i+18)%306] == shift(raw[i], h) for i in range(306))
    assert (h-18*c) % 17 != 0
    s = [shift(x, -c*i) for i,x in enumerate(raw[:306])]
    for d in (1,2,3):
        before = {(raw[i], raw[(i+d)%306]) for i in range(306)}
        assert want - before == {(x, shift(x, d*c)) for x in range(17)}
        assert set(zip(s, s[d:]+s[:d])) == want
print("both tables give balanced circles of order 18")
