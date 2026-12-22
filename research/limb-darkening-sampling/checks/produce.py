"""Regenerate example data. Rounded decimal claims are inputs to check.py."""
import json
import math
from certified import direction
from sing import transform

cases = []
for i, u in enumerate((2**-30, .01, .05, .095, .09563257737921206,
                       .09563257737921208, .1, .25, .5, .875, .99,
                       math.nextafter(1., 0.))):
    w = (.875, .5, .0625, .95)[i % 4]
    h = (.25, .9375, .5, .015625, .875)[i % 5]
    name, lo, hi = direction(u, 52)
    cases.append(dict(inputs=[a.hex() for a in (u,w,h)], branch=name,
                      angle=[str(lo),str(hi)], coefficients=[a.hex() for a in transform(u,w,h)]))
print(json.dumps(dict(D="125.480252952049730667", A="118.981586238961516998",
                      full="13.942250328005525630", cut="13.220176248773501889",
                      percent="94.820964605824013529", endpoint="0.095632577379212073",
                      cases=cases),indent=2))
