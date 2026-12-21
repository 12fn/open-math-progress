"""p, q pairs and fixed (a1, a2, b1, b2, m1, m2) for two independent algorithms."""
PRIME = 32003
ORDINARY = (1, 3, 2, 5, 2, 7)
SINGULAR = (-72, -80, -18, -14, 512, -1152)
CASES = [
    (0, 3, 2, 4, 3, SINGULAR),
    (0, 3, 2, 5, 4, ORDINARY),
] + [(PRIME, *exponents, ORDINARY) for exponents in [
    (2,1,2,1), (3,2,2,1), (4,3,2,1), (3,2,5,2), (4,3,3,2),
    (5,3,7,4), (7,5,8,3), (6,5,8,7), (9,8,10,9),
    (3,2,5,4), (4,3,7,6), (5,4,7,6), (7,6,10,9), (5,4,9,8)
]]
