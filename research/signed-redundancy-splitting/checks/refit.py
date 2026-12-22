"""Use the referee's numerical routines for a short cross-check."""
from pathlib import Path
import sys
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'audit-opus'))
from referee_check import ipf, split

p = np.array([1, 2, 4, 2, 3, 4, 3, 1]).reshape(2, 2, 2) / 20
q = ipf(p)
np.testing.assert_allclose(p, q, atol=1e-12, rtol=0)
for main in (True, False):
    r = split(ipf(p, main), p)
    expected = [0.03395556, 0.03371875] if main else [0.00143, 0]
    np.testing.assert_allclose([r[1]['R'], r[-1]['R']], expected, atol=5e-6, rtol=0)
    np.testing.assert_allclose(r[-1]['A'], 0.17963, atol=5e-6, rtol=0)
print("Numerical refits for (31) and (32) passed")
