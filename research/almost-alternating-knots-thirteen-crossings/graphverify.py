"""Final stage. Run graphs.sh on all nine vertex counts first for a clean reproduction."""
import json,hashlib,sys,os
from verify import require
from medial import survivors
from force import make

def sha(path):
    with open(path,'rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()

def match(path,digest):
    require(sha(path)==digest,os.path.basename(path)+' differs from recorded certificate')

def bind(manifest):
    for path in ['forced','planes.json']+['b'+str(i) for i in range(3,12)]:
        match(path,manifest[path])

def audit(D):
    goals=make(D)
    cert=json.load(open('graph_manifest.json'))
    bind(cert)
    remaining=survivors(D,['b'+str(i) for i in range(3,12)])
    print('inconclusive marked graph tests',sorted(remaining))
    return set(goals)-remaining

if __name__=='__main__':
    print(len(audit(json.load(open('rows.json')))))
