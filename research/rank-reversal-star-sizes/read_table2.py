"""Read Table 2 of the source paper from the text of its PDF and compare it with the
fingerprint used in check_stars.py. The table itself is not copied into this folder.

  curl -sL https://arxiv.org/pdf/2207.06218v1 | pdftotext -layout - - | python3 read_table2.py
"""
import re
import sys
from check_stars import TABLE2_SHA256, fingerprint

pairs = []
for line in sys.stdin:
    if re.fullmatch(r'[\s\d]+', line):
        numbers = [int(n) for n in line.split()]
        if len(numbers) == 12:
            pairs += zip(numbers[::2], numbers[1::2])
if len(pairs) != 48:
    sys.exit('Table 2 was not found in the input')
print('48 pairs, SHA-256', fingerprint(pairs))
if fingerprint(pairs) != TABLE2_SHA256:
    sys.exit('This differs from the fingerprint in check_stars.py')
print('Same as the fingerprint in check_stars.py')
