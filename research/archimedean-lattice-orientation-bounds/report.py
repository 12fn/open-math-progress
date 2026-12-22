"""Check transcription of every interval in the main comparison table."""
from geometry import words
from pathlib import Path
import json
def interval(v):
    a,b=v
    return f'({a//10**6}.{a%10**6:06d}, {b//10**6}.{b%10**6:06d})'
def verify(text):
    b=json.load(open('bounds.json'));special=json.load(open('local.json'))['decorated']
    t=text.split('## Certified results')[1].split('## Which')[0]
    def endpoints(k):return special if k=='dtdT' else [b[k]['L'],b[k]['U']]
    rows=[x.split('|') for x in t.splitlines() if x.startswith('| $')]
    assert len(rows)==11
    for s,row in zip(words,rows):
        d=dict(S='S',T='dT',dT='T').get(s,'d'+s)
        assert list(map(str.strip,row[2:6]))==[s,interval(endpoints(s)),d,interval(endpoints(d))]
    assert interval([b['dtdT']['L'],b['dtdT']['U']]) in t
if __name__=='__main__':
    t=Path('README.md').read_text()
    verify(t)
    try:verify(t.replace('2.052955','2.052954'))
    except AssertionError: print('report checked, rejected altered interval')
    else:raise ValueError('mutation passed')
