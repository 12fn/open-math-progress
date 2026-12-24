"""Prints the tours of tour.py for all even sides up to the given one, one per line: side, k, x, y, x, y, ..."""
import os
import sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from tour import tour

for n in range(1, int(sys.argv[1]) // 2 + 1):
    for k in range(1, 2 * n, 2):
        print(2 * n, k, *(z for cell in tour(n, k) for z in cell))
