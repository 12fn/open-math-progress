# writes constants.json as plain hexadecimal floats (exact), python3 tables.py constants.json constants.txt
import json,sys
c=json.load(open(sys.argv[1]))
h=float.hex
with open(sys.argv[2],'w') as f:
    print(len(c['t']),len(c['kappa']),h(float(c['gamma'])),file=f)
    for t,C in zip(c['t'],c['C']): print(h(float(t)),*[h(float(x)) for x in C],file=f)
