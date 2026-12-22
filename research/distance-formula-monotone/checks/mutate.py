"""Adversarial checks through the same entry point as the certificate."""
import json
from copy import deepcopy
from pathlib import Path
from verify import verify

good=json.loads(Path(__file__).with_name('cert.json').read_text())
verify(good)
for path,bad in [
    (['signs','E'],'000000+++-'),
    (['density','P',1],'+++++++++++'),
    (['examples',0],'.0078901'),
    (['origin','E',1],'.0099999'),
    (['turn','P',0],'.536250079158'),
    (['unitCrossingP'],'1.4089339471'),
    (['min','M',1,0],'.2884376260'),
    (['min','D',0,1],'-.0123911'),
    (['precisions','sig',4],-1),
]:
    c=deepcopy(good)
    obj=c
    for key in path[:-1]:
        obj=obj[key]
    obj[path[-1]]=bad
    try:
        verify(c)
    except ValueError:
        print('Rejected',path)
    else:
        raise RuntimeError(('accepted corruption',path))
