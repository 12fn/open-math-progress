"""A path on ten fours, one short arm and 21 forks with two short arms each."""
next_vertex = 10


def child(v):
    global next_vertex
    next_vertex += 1
    print(v, next_vertex)
    return next_vertex


def arm(v):
    child(child(v))


for v in range(1, 10):
    print(v, v+1)
arm(1)
for v in range(1, 11):
    for _ in range(3 if v == 10 else 2):
        a = child(v)
        arm(a)
        arm(a)
