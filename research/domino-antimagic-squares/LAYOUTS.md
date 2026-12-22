# Eight layouts

Each occupied cell gives a case-sensitive domino letter and a pip count. The two cells with the same letter belong to one tile. A dot pair marks a hole. Row totals are on the right and column totals underneath. Diagonal totals start at upper left and upper right, respectively.

The layouts through order 12 were found by one run of the AI solver, order 13 by a later run. Run `python3 check.py` to check the displayed cells and totals. The same boards as pictures are in [boards/](boards/).

## Order 5 · sums 9 through 20

```
A2 A3 B5 B6 C3  | 19
D0 D5 E3 E5 C3  | 16
F4 F6 .. G0 G0  | 10
H1 H5 I2 I5 J2  | 15
K4 K1 L4 L2 J1  | 12
--------------
11 20 14 18  9
Diagonals 13 17
```

## Order 7 · sums 12 through 27

```
A5 A1 B1 B0 C5 C4 D6  | 22
E0 E0 F5 F0 G6 G6 D2  | 19
H4 H1 I0 I4 J0 J6 K1  | 16
L6 L1 M5 .. N2 N3 K3  | 20
O5 O6 M5 P2 P5 Q0 Q3  | 26
R3 R3 S2 S4 T5 T3 U1  | 21
V4 V3 W0 W2 X2 X1 U1  | 13
--------------------
27 15 18 12 25 23 17
Diagonals 14 24
```

## Order 8 · sums 12 through 29

```
.. A4 A0 B3 B3 C1 C2 ..  | 13
D4 D5 E0 E2 F0 F5 G5 G1  | 22
H2 H5 I3 I0 J1 J6 K5 K5  | 27
L5 L3 M4 .. .. N3 N1 O0  | 16
P6 P2 M3 .. .. Q2 Q2 O6  | 21
R4 R4 S6 S4 T4 T2 U1 U1  | 26
V4 V1 W1 W0 X6 X6 Y5 Y6  | 29
.. Z0 Z0 a3 a6 b3 b2 ..  | 14
-----------------------
25 24 17 12 20 28 23 19
Diagonals 15 18
```

## Order 9 · sums 9 through 28

```
.. H3 P4 W2 W6 .. R4 .. ..  | 19
.. H1 P5 .. a1 a5 R4 E6 E6  | 28
Q1 Q1 .. .. L4 B3 .. M6 M1  | 16
.. Z5 A5 A3 L2 B6 .. .. X6  | 27
V4 Z5 K5 K0 .. I3 I0 b0 X0  | 17
V3 .. .. D5 J2 C4 C1 b0 ..  | 15
O0 O4 .. D2 J2 .. .. S1 S0  |  9
G2 G3 T3 Y6 Y5 .. N1 F6 ..  | 26
.. .. T3 .. U2 U0 N2 F4 ..  | 11
--------------------------
10 22 25 18 24 21 12 23 13
Diagonals 14 20
```

## Order 10 · sums 6 through 27

```
.. .. .. F4 .. J4 .. .. V6 ..  | 14
U1 U1 .. F4 .. J1 B3 T0 V0 ..  | 10
.. S0 S5 .. .. N4 B1 T1 .. ..  | 11
.. A6 A4 .. b3 N5 .. .. G1 G6  | 25
I1 I5 M6 M6 b3 Y0 Y0 .. .. ..  | 21
.. .. .. a4 a0 Z5 O5 O6 K4 K2  | 26
E5 E2 .. .. P2 Z5 .. C6 C2 ..  | 22
.. .. R5 D3 P2 .. .. Q2 Q1 ..  | 13
.. X3 R3 D6 L3 .. H3 .. W2 W0  | 20
.. X2 .. .. L4 .. H0 .. .. ..  |  6
-----------------------------
 7 19 23 27 17 24 12 15 16  8
Diagonals 18 9
```

## Order 11 · sums 4 through 27

```
.. R3 .. D1 .. .. H2 .. .. .. ..  |  6
.. R5 .. D3 J3 .. H4 .. .. S6 S6  | 27
.. .. .. .. J4 .. a0 a6 .. .. ..  | 10
.. .. Z2 .. X0 N3 .. .. .. A6 A5  | 16
G5 G2 Z2 .. X5 N0 U4 U0 K3 K3 ..  | 24
.. .. .. M3 M2 .. O1 O1 .. .. ..  |  7
.. I2 I0 W1 W4 P6 V2 .. b4 E1 E0  | 20
C4 C4 .. .. .. P3 V1 .. b6 .. ..  | 18
.. .. .. Y0 Y0 .. L5 .. .. .. ..  |  5
Q5 Q5 .. .. F1 .. L4 B6 .. T5 ..  | 26
.. .. .. .. F6 .. .. B2 .. T1 ..  |  9
--------------------------------
14 21  4  8 25 12 23 15 13 22 11
Diagonals 17 19
```

## Order 12 · sums 2 through 27

```
.. .. .. .. .. a0 a4 .. .. .. D1 ..  |  5
C0 C2 .. K5 K0 .. .. .. .. .. D6 ..  | 13
.. .. .. .. S1 S3 .. .. .. .. .. ..  |  4
.. .. .. O1 O0 W2 W6 .. P0 .. L0 ..  |  9
.. .. .. .. G1 G2 .. H4 P6 T3 L0 ..  | 16
Z1 .. .. V6 .. .. .. H2 X6 T3 .. b2  | 20
Z1 .. R0 V5 F1 .. .. .. X6 .. .. b5  | 18
.. J4 R3 N6 F4 .. E3 E6 .. .. .. ..  | 26
.. J4 .. N4 .. U2 U2 M5 M4 .. .. ..  | 21
.. .. .. .. .. .. Q5 Q5 .. .. .. ..  | 10
.. B4 .. .. .. .. .. I3 I2 .. A5 A1  | 15
.. B3 .. .. .. Y5 Y3 .. .. .. .. ..  | 11
-----------------------------------
 2 17  3 27  7 14 23 25 24  6 12  8
Diagonals 19 22
```

## Order 13 · sums 0 through 27

```
b6 .. .. .. F3 .. .. .. .. .. .. Y3 Y6  | 18
b5 .. .. .. F3 .. .. A0 A0 .. .. .. ..  |  8
.. .. .. V0 .. .. P0 .. .. .. .. .. ..  |  0
.. .. .. V3 Q5 Q5 P1 .. L6 W3 W2 .. ..  | 25
.. D2 .. K2 K2 .. .. .. L4 R4 .. G4 G3  | 21
.. D4 .. .. .. .. .. .. .. R5 .. .. ..  |  9
.. .. O0 O6 .. .. .. .. .. M3 M1 .. ..  | 10
.. .. .. T5 .. .. .. .. .. .. .. B0 ..  |  5
E2 E0 .. T2 J3 .. .. .. I0 I4 .. B5 ..  | 16
.. .. U1 U6 J5 .. N4 S4 S4 X2 .. .. ..  | 26
.. .. .. .. .. .. N1 .. .. X1 .. .. ..  |  2
.. .. .. .. C6 C6 .. .. H1 .. .. .. Z2  | 15
a1 a1 .. .. .. .. .. .. H5 .. .. .. Z6  | 13
--------------------------------------
14  7  1 24 27 11  6  4 20 22  3 12 17
Diagonals 19 23
```
