"""Independent certificate validation. No pattern or case information is used."""


def structural(N, n, points):
    problems = set()
    labels, centers = set(), set()
    for radius, y, x in points:
        if any(type(z) is not int for z in (radius, y, x)):
            raise ValueError("noninteger data")
        if not 1 <= radius <= N+n-2:
            problems.add("label range")
        if not (0 <= y < n and 0 <= x < N):
            problems.add("center range")
        if radius in labels:
            problems.add("duplicate label")
        if (y, x) in centers:
            problems.add("duplicate center")
        labels.add(radius)
        centers.add((y, x))
    return problems


def direct(N, n, points):
    """Take every target in turn. Count all exact hits even on labelled targets."""
    errors = structural(N, n, points)
    holes = []
    minimum = len(points)
    for row in range(n):
        for col in range(N):
            count = 0
            for r, y, x in points:
                if abs(row-y) + abs(col-x) == r:
                    count += 1
            minimum = min(minimum, count)
            if not count:
                holes.append((row, col))
    if holes:
        errors.add("uncovered")
    return errors, holes, minimum


def by_row(N, n, points):
    """Large certificates. Mark both column solutions on each row. No sampling."""
    errors = structural(N, n, points)
    if errors:
        raise ValueError((N, n, errors))
    for row in range(n):
        marked = bytearray(N)
        for radius, y, x in points:
            delta = radius - abs(y-row)
            if delta >= 0:
                if x >= delta:
                    marked[x-delta] = 1
                if x + delta < N:
                    marked[x+delta] = 1
        if 0 in marked:
            raise ValueError((N, n, "uncovered", row, marked.index(0)))
