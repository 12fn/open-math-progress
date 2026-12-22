from xml.etree import ElementTree as ET
import bz2, glob


def extract(v, q):
    for item in ET.fromstring(bz2.open(glob.glob(f"source/v{v}-q{q}-x*")[0]).read())[1]:
        A = [[0] * v for _ in range(v)]
        for i, j in item[0]:
            i, j = int(i.text), int(j.text)
            A[i][j] += 1
            A[j][i] += 1
        if sum(A[0]) != q:
            A = [
                [
                    ((q + sum(A[0])) // (v - 1) if i != j else 0) - x
                    for j, x in enumerate(r)
                ]
                for i, r in enumerate(A)
            ]
        yield A


if __name__ == "__main__":
    for v, q in [(10, 6), (12, 2), (13, 4), (14, 3), (14, 5)]:
        for g, A in enumerate(extract(v, q), 1):
            if g == 1 or g in [*range(38, 45), 52, 63]:
                print(v, q, g)
                for r in A:
                    print("".join("x.12"[x + 1] for x in r))
