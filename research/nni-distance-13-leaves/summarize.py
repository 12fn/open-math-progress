"""Extract a replayable compact certificate from one search log."""
import sys

with open(sys.argv[1]) as log:
    src = next(log).split()[0]
    layers = [line.split() for line in log if line.startswith('d ')]
print(src)
print(layers[-1][-1])
print(len(layers)-1)
print(*(row[2] for row in layers))
