"""Every mutant must fail with the specific expected diagnosis."""
from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from check import verify

source=Path(__file__).with_name('cert')
raw=(source/'graphs').read_text()
report=(source/'results.json').read_text()
mass=(source/'mass.txt').read_text()
with TemporaryDirectory() as folder:
    root=Path(folder)
    def trial(error,graphs=raw,results=report,counts=mass):
        (root/'graphs').write_text(graphs)
        (root/'results.json').write_text(results)
        (root/'mass.txt').write_text(counts)
        try:
            with redirect_stdout(StringIO()):
                verify(root,root/'mass.txt')
        except ValueError as exc:
            if str(exc)!=error:raise
            print('rejected:',error)
        else:raise RuntimeError('accepted corruption: '+error)
    trial('invalid edge',graphs=raw.replace('34 0 1','34 0 0',1))
    trial('duplicate profile',graphs=raw.splitlines(True)[0]+raw)
    trial('labelled mass mismatch',graphs=raw.split('\n',1)[1])
    trial('labelled mass mismatch',counts=mass.replace('1277952','1277953',1))
    for n,key,j,error in [('36','graph',None,'winner'),('34','Q',7,'Q or factors'),
                          ('34','even',15,'even traces'),('34','first',39,'equation 3'),
                          ('36','second',17,'equation 8')]:
        d=json.loads(report)
        if j is None:d[n][key]+=1
        else:d[n][key][j]+=1
        trial(error,results=json.dumps(d))
print('mutation tests PASS')
