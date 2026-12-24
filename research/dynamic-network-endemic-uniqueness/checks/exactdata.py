# Reads the certificate files in ../data (JSON). A polynomial is a list of terms [exponents ..., "integer"]; a multiplier list has
# terms [name, exponents ..., "fraction"] or [exponents ..., "fraction"]. All numbers are exact; nothing is read as a float.
import json,os
from fractions import Fraction as Fr
where=os.environ.get('DATA_DIR') or os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','data')
def load(name):
    with open(os.path.join(where,name)) as f: return json.load(f,parse_float=lambda x:(_ for _ in ()).throw(ValueError('float in '+name)))
def poly(rows):
    o={}
    for t in rows:
        e=tuple(t[:-1]);assert all(type(i) is int and i>=0 for i in e) and type(t[-1]) is str and e not in o,('bad term',t);o[e]=int(t[-1])
    assert o,'empty polynomial'
    return o
def mult(rows,named):
    o={}
    for t in rows:
        e=tuple(t[int(named):-1]);k=(t[0],e) if named else e
        assert all(type(i) is int and i>=0 for i in e) and type(t[-1]) is str and k not in o,('bad multiplier',t);o[k]=Fr(t[-1])
    assert o,'no multipliers'
    return o
