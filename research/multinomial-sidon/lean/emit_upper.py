"""Build the concrete table and conditional upper theorem for each certificate."""
from pathlib import Path
from math import comb
from textwrap import fill


def table(name, xs):
    data = fill(str(xs),95,subsequent_indent="  ")
    return f"def {name} : List ℕ :=\n  {data}\n\n"


def emit(n, values, ub):
    assert len(ub) == len(values)
    out = f"""import Exact
import Order{n}

namespace Huber

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

"""
    tests = []
    cuts = [0]+[i for i in range(1,len(ub)) if ub[i] < ub[i-1]]+[len(ub)]
    total = 0
    proof = ""
    for i,(a,b) in enumerate(zip(cuts,cuts[1:])):
        sub = ub[a:b]
        assert all(y in (x,x+1) for x,y in zip([0]+sub,sub))
        k = sub[-1]
        total += k
        thresholds = [0]+[j+1 for j in range(len(sub)) if sub[j]>(sub[j-1] if j else 0)]+[len(sub)+1]
        suffix = str(n) if len(cuts)==2 else f"{n}_{i}"
        v,t = "values"+suffix,"thresholds"+suffix
        out += table(v,values[a:b])+table(t,thresholds)
        tests.append(f"    (finiteCheck{i} : test (atPos {v}) (atPos {t}) {k} = true)")
        p = f"(block (by decide +kernel) (by decide +kernel) (by decide +kernel) finiteCheck{i})"
        proof = p if not proof else f"(combine_bounds {proof}\n      {p})"
    out += f"theorem upper{n}_of_test\n" + "\n".join(tests)
    out += f""" :
    ∀ A : Finset ℕ, (∀ x ∈ A, coefficient {n} x) → sidon A → A.card ≤ {total} := by
  refine from_blocks ?_
    {proof}
  decide +kernel

"""
    args = " ".join(f"finiteCheck{i}" for i in range(len(tests)))
    out += f"theorem exact{n}_of_test\n" + "\n".join(tests)
    out += f""" :
    maximumSize {n} {total} :=
  maximum_of_bounds lower{n} (upper{n}_of_test {args})

#print axioms upper{n}_of_test
#print axioms exact{n}_of_test
end Huber
"""
    Path(f'lean/Test{n}.lean').write_text(out)


rows = [{1}]
for n in range(1,21):
    rows.append({comb(n,i)*v for i in range(1,n+1) for v in rows[n-i]})
    p = Path(f'certs/{n}.ub')
    if p.is_file():
        emit(n,sorted(rows[n]),list(map(int,p.read_text().split())))
