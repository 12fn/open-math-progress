"""Examples certify comparisons within each candidate list only."""
from candidates import run

for args in [(2, 512, 192), (3, 1000, 192), (4, 10**9, 192),
             (5, 10**18, 256), (6, 10**64, 640)]:
    run(*args)

