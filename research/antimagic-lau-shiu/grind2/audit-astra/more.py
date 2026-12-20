"""Fresh positive tests for the other surviving small palettes."""
from make import search
import json
from pathlib import Path
if __name__=='__main__':
    with Path(__file__).with_name('more_generated.jsonl').open('w') as out:
        for a,b,m in [(4,3,m) for m in (5,6,8,9,4,10)]+[(2,5,6),(2,5,7)]:
            rec=search(a,b,m,tries=10)
            if rec:print(json.dumps(rec,separators=(',',':')),file=out,flush=True)
