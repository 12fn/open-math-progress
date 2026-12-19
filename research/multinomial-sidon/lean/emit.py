from math import factorial
from pathlib import Path

def partitions(n, cap):
    if not n:
        yield [],1
    for i in range(1, min(cap,n)+1):
        for t,d in partitions(n-i,i):
            yield [i]+t,d*factorial(i)

for n in range(17,21):
    parts = {factorial(n)//d: p for p,d in partitions(n,n)}
    xs = sorted(map(int,Path(f'certs/{n}.txt').read_text().split()))
    data = ',\n  '.join(f'({x}, {parts[x]})' for x in xs)
    Path(f'lean/Order{n}.lean').write_text(f"""import Sidon

namespace Huber

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

def witness{n} : List (ℕ × List ℕ) := [
  {data}]

theorem lower{n} : lower {n} {len(xs)} := by
  apply certify witness{n}
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms lower{n}

end Huber
""")
