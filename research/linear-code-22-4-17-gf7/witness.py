"""Write the length-23 generator to stdout. Coefficients are low to high.
https://www.codetables.de/BKLC/BKLC.php?q=7&n=23&k=4
"""
blocks = ["05200", "05144", "25322", "05621", "11453"]
for shift in range(4):
    print("".join(b[-shift:] + b[:-shift] for b in blocks)[:23])
