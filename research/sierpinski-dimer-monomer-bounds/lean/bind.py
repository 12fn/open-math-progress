"""Bind the JSON certificate to explicit equalities checked by the kernel."""
import json
import sys
with open(sys.argv[1] if len(sys.argv)>1 else 'certificate.json') as f:
    data = json.load(f)
print("""-- Printed by lean/bind.py. Each row is checked against the enumeration.
import Packed
open Packed

set_option maxHeartbeats 10000000""")
for n in range(3,13):
    xs = ',\n      '.join(str(x) for x in data[str(n-1)])
    print(f'''
theorem checked{n} :
    validate {n} (result {n}) = true ∧ small {n} (result {n}) = true ∧
    (List.range {n+1}).map (entry {n} (result {n})) =
     [{xs}] := by decide +kernel''')
