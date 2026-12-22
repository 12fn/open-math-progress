"""Every single integer entry is increased by one in a fresh copy."""
from copy import deepcopy
from check import check, load
from parallel import check_parallel


def numbers(node, path=()):
    if type(node) is int:
        yield path
    if isinstance(node, (list, dict)):
        for key in (node if type(node) is dict else range(len(node))):
            yield from numbers(node[key], path + (key,))


def reject(c, tag, verify=check):
    try:
        verify(c)
    except ValueError:
        return
    raise RuntimeError(f"accepted mutation at {tag}")


def exercise(source, verify):
    original = load(source)
    verify(original)
    paths = list(numbers(original))
    if not paths:
        raise RuntimeError("no mutations")
    for path in paths:
        c = deepcopy(original)
        parent = c
        for key in path[:-1]:
            parent = parent[key]
        parent[path[-1]] += 1
        reject(c, path, verify)
    print(f"PASS: {source} rejected all {len(paths)} integer changes")


if __name__ == "__main__":
    exercise("certificate.json", check)
    exercise("parallel.json", check_parallel)
    original = load("certificate.json")
    c = deepcopy(original)
    c["edges"][1][1] = "V"
    reject(c, "redirected capture")
    print("PASS: rejected redirected binding edge")
