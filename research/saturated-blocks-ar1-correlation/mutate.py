"""Corrupt certificates in memory. Require the expected checker failures."""
import json
from check import verify

with open('grid.jsonl') as f:
    lines = f.readlines()

def reject(rows, expected):
    try:
        verify(rows)
    except ValueError as e:
        if expected not in str(e):
            raise
        print("Rejected:", e)
    else:
        raise RuntimeError("checker accepted a mutation")

def corrupt(change, reason):
    row = json.loads(lines[0])
    change(row)
    reject([json.dumps(row), *lines[1:]], reason)

def bad_sum(row):
    row[2][0] += 1

def weak_lower(row):
    row[3][0] = [0,1,-1,0,0]

def weak_upper(row):
    z = row[2]
    z[2] += z[0]-1
    z[0] = 1

corrupt(bad_sum, "nonzero block sum")
corrupt(weak_lower, "strict comparison failed")
corrupt(weak_upper, "strict comparison failed")
reject(lines[1:], "wrong grid point")
reject(lines[:-1], "incomplete grid")
