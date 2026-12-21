"""Corrupt each certificate in memory, require diagnostics from the real verifier."""
from pathlib import Path
from check import verify


def run():
    c=Path('cases.txt').read_text()
    r=Path('rates.txt').read_text()
    verify(c,r)
    first,rest=c.split('\n',1)
    target=next(x for x in c.splitlines() if x.endswith('2ABA'))
    for desc,cc,rr,expected in [
        ('missing subset',rest,r,'missing networks'),
        ('duplicate subset',first+'\n'+c,r,'duplicate'),
        ('rank',c.replace(' 2 ',' 1 ',1),r,'rank'),
        ('source geometry',c.replace(' R ',' P ',1),r,'support'),
        ('false inclusion',c.replace(' -\n',' 2ABA\n',1),r,'exclusion'),
        ('false exclusion',c.replace(target,target[:-4]+'-'),r,'exclusion'),
        ('wrong class',c.replace(target,target[:-4]+'3XM0'),r,'equivalence'),
        ('altered rate',c,r.replace(' 2 ',' 3 ',1),'not an equilibrium'),
        ('missing witness',c,r.split('\n',1)[1],'orange coverage'),
        ('unstable positive equilibrium',c,r.replace('2AB0 A0YAMBB0 2 12 20 4',
                                                   '2AB0 A0YAMBB0 3 8 10 1'),'unstable witness')]:
        try:
            verify(cc,rr)
        except ValueError as err:
            if str(err).startswith(expected):
                print('rejected',desc,'-',err)
                continue
            raise
        raise RuntimeError('mutation accepted: '+desc)


if __name__=='__main__': run()
