"""Table 2 of the paper: the eleven corrected shapes for gravity, to 8 digits. Newton's method with 40 digits; ordinary multiprecision numbers, not
interval arithmetic. The proof that there is exactly one critical point near each of these points is in polar.cpp and plane.cpp."""
import mpmath as mp

mp.mp.dps = 40
phi = (1 + mp.sqrt(5)) / 2


def group(generators):
    G = [mp.eye(3)]
    for g in G:
        for a in generators:
            r = a * g
            if not any(mp.norm(r - b) < 1e-9 for b in G):
                G.append(r)
    return G[1:]


cycle, half, central = mp.matrix([[0, 1, 0], [0, 0, 1], [1, 0, 0]]), mp.diag([1, -1, -1]), -mp.eye(3)
quarter = mp.matrix([[0, -1, 0], [1, 0, 0], [0, 0, 1]])
fifth = mp.matrix([[phi - 1, phi, -1], [-phi, 1, phi - 1], [1, phi - 1, phi]]) / 2
T, O, Oh = group([cycle, half]), group([cycle, quarter]), group([cycle, quarter, central])
I, Ih = group([cycle, half, fifth]), group([cycle, half, fifth, central])
assert [len(g) for g in (T, O, Oh, I, Ih)] == [11, 23, 47, 59, 119]


def sideways(G, p):
    s = mp.matrix(3, 1)
    for g in G:
        d = g * p - p
        s += d / mp.norm(d)**3
    return s - p * (s.T * p)[0]


def unit(a, b):
    p = mp.matrix([a, b, 1])
    return p / mp.norm(p)


# type, rotation group or full group whose orbit has trivial stabiliser, edges at a vertex, start, digits printed in the paper
SHAPES = [
    ("truncated tetrahedron", T, 3, (.2757, .2757, .9208), "0.27575204 0.27575204 0.92082660"),
    ("truncated cube", O, 3, (.2530, .6841, .6841), "0.25304968 0.68409278 0.68409278"),
    ("truncated octahedron", O, 3, (0, .4692, .8831), "0.00000000 0.46917059 0.88310755"),
    ("rhombicuboctahedron", O, 4, (.3506, .3506, .8684), "0.35064131 0.35064131 0.86839009"),
    ("snub cube", O, 5, (.2503, .4416, .8616), "0.25027191 0.44156799 0.86161574"),
    ("truncated cuboctahedron", Oh, 3, (.2123, .4894, .8458), "0.21232759 0.48937026 0.84583316"),
    ("rhombicosidodecahedron", I, 4, (.2145, .2384, .9472), "0.21445948 0.23839488 0.94719323"),
    ("truncated icosahedron", I, 3, (0, .1937, .9811), "0.00000000 0.19365865 0.98106897"),
    ("truncated dodecahedron", I, 3, (.1503, 0, .9886), "0.15029948 0.00000000 0.98864051"),
    ("snub dodecahedron", I, 5, (.1544, .2033, .9669), "0.15438373 0.20327641 0.96687350"),
    ("truncated icosidodecahedron", Ih, 3, (.1244, .1680, .9779), "0.12438851 0.16804082 0.97790070"),
]
for name, G, edges, (a, b, c), printed in SHAPES:
    a, b = mp.findroot(lambda a, b: tuple(sideways(G, unit(a, b)))[:2], (mp.mpf(a) / c, mp.mpf(b) / c), tol=1e-50)
    p = unit(a, b)
    assert mp.norm(sideways(G, p)) < 1e-25
    text = " ".join(f"{int(mp.nint(abs(x) * 10**8)) / 10**8:.8f}" for x in p)
    assert text == printed, text
    d = sorted(mp.norm(g * p - p) for g in G)
    assert d[edges] > 1.05 * d[edges - 1]                    # the edges are the nearest neighbours, clearly separated from the rest
    print(f"{name:28s}{len(G) + 1:4d}  {text}  edges at a vertex, shortest = 1: " + " ".join(mp.nstr(x / d[0], 5) for x in d[:edges]))
    if edges == 3 and name == "truncated tetrahedron":
        rho = d[0] / d[1]
        assert mp.nstr(rho, 8) == "0.85494624"
        print("    edge between two hexagons / edge of a triangle =", mp.nstr(rho, 8))
print("digits.py: all digits agree with the paper")
